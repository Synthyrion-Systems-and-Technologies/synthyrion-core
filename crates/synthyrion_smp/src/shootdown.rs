// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **TLB shootdown protocol -- the decisions** (F23 unit 2, 2026-10-24). When one core changes or removes a mapping, every OTHER core that may still cache the old translation must
//! drop it before the change is allowed to be relied on (before the unmap returns, before the frame is reused). On x86 that takes an inter-processor interrupt and an
//! acknowledgement. Everything here is pure (integers and a step list) so a host model can drive EXACTLY the sequence the machine code runs:
//!
//! * [`unmap_steps`] -- the initiator's steps in order, under the big kernel lock. `boot_uefi/src/smp.rs` iterates THIS list (one `match` arm per step) and
//!   `synthyrion_kmath::smptlb` executes THIS list in its model: there is no second copy of the order.
//! * [`handler_steps`] -- what a target core does in the IPI handler, in order.
//! * [`targets`] / [`mask_enter`] / [`mask_leave`] -- which cores are interrupted: the cores that MAY hold a translation of the space (`active`), never the initiator.
//! * [`ack`] / [`complete`] -- the pending-acknowledgement bitmap.
//! * [`spin_services_ipis`] -- a core waiting for the big lock keeps interrupts ENABLED, so it answers a shootdown the lock holder is waiting for. Without that the holder
//!   waits for an acknowledgement the waiter cannot give until it has the lock, which the holder holds: a deadlock.
//!
//! Plants (cargo features, never shipped): each swaps one decision for the broken one and must turn a named test RED.

/// One step of the initiator (the core that changes the mapping).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnmapStep {
    /// Take the big kernel lock (the core may spin here, interrupts enabled per [`spin_services_ipis`]).
    Acquire,
    /// Clear / change the page-table entry.
    ChangePt,
    /// Drop the initiator's own cached translation (`invlpg`).
    FlushLocal,
    /// Compute [`targets`], set the pending bitmap, send the IPIs.
    Post,
    /// Spin (interrupts off, lock held) until [`complete`].
    WaitAcks,
    /// Release the big kernel lock: the unmap RETURNS here.
    Release,
    /// Hand the frame back to the allocator (it may be reused from now on).
    FreeFrame,
}

/// The initiator's sequence.
pub const fn unmap_steps() -> &'static [UnmapStep] {
    use UnmapStep::*;
    // PLANT (`plant_shoot_no_post`): no IPI is ever sent (the other cores keep their stale translation).
    #[cfg(feature = "plant_shoot_no_post")]
    return &[Acquire, ChangePt, FlushLocal, WaitAcks, Release, FreeFrame];
    // PLANT (`plant_shoot_no_local_flush`): the initiator forgets its own `invlpg`.
    #[cfg(feature = "plant_shoot_no_local_flush")]
    return &[Acquire, ChangePt, Post, WaitAcks, Release, FreeFrame];
    // PLANT (`plant_shoot_release_before_acks`): the unmap returns before the acknowledgements are in.
    #[cfg(feature = "plant_shoot_release_before_acks")]
    return &[Acquire, ChangePt, FlushLocal, Post, Release, WaitAcks, FreeFrame];
    // PLANT (`plant_shoot_free_before_acks`): the frame is freed (reusable) before the acknowledgements are in.
    #[cfg(feature = "plant_shoot_free_before_acks")]
    return &[Acquire, ChangePt, FlushLocal, Post, FreeFrame, WaitAcks, Release];
    #[cfg(not(any(
        feature = "plant_shoot_no_post",
        feature = "plant_shoot_no_local_flush",
        feature = "plant_shoot_release_before_acks",
        feature = "plant_shoot_free_before_acks"
    )))]
    return &[Acquire, ChangePt, FlushLocal, Post, WaitAcks, Release, FreeFrame];
}

/// One step of a target core's IPI handler.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandlerStep {
    /// Drop the cached translation (`invlpg`).
    Flush,
    /// Clear this core's bit in the pending bitmap.
    Ack,
}

/// The handler's sequence: flush FIRST, acknowledge after (the acknowledgement is the promise that the flush happened).
pub const fn handler_steps() -> &'static [HandlerStep] {
    // PLANT (`plant_shoot_ack_before_flush`): acknowledge, then flush (the initiator can return in the window between the two).
    #[cfg(feature = "plant_shoot_ack_before_flush")]
    return &[HandlerStep::Ack, HandlerStep::Flush];
    #[cfg(not(feature = "plant_shoot_ack_before_flush"))]
    return &[HandlerStep::Flush, HandlerStep::Ack];
}

/// The cores to interrupt: every core in `active` but the initiator.
pub const fn targets(active: u32, me: usize) -> u32 {
    // PLANT (`plant_shoot_targets_empty`): nobody is a target.
    if cfg!(feature = "plant_shoot_targets_empty") {
        return 0;
    }
    active & !(1u32 << me)
}

/// A core starts running in the space: it may cache translations from now on.
pub const fn mask_enter(active: u32, core: usize) -> u32 {
    // PLANT (`plant_shoot_mask_enter_forgotten`): the core is not recorded (it will never be interrupted).
    if cfg!(feature = "plant_shoot_mask_enter_forgotten") {
        return active;
    }
    active | (1u32 << core)
}

/// A core stops running in the space. With `flushed` its cached translations are gone and it leaves the mask; WITHOUT a flush (a tagged TLB, PCID: the entries stay valid and
/// come back on the next switch-in) it must STAY in the mask, because its entries are still live.
pub const fn mask_leave(active: u32, core: usize, flushed: bool) -> u32 {
    // PLANT (`plant_shoot_mask_leave_unflushed`): the core leaves the mask whether or not its entries were flushed.
    if flushed || cfg!(feature = "plant_shoot_mask_leave_unflushed") {
        active & !(1u32 << core)
    } else {
        active
    }
}

/// The pending bitmap after `core` acknowledges.
pub const fn ack(pending: u32, core: usize) -> u32 {
    pending & !(1u32 << core)
}

/// Every target has acknowledged.
pub const fn complete(pending: u32) -> bool {
    // PLANT (`plant_shoot_complete_early`): the wait ends as soon as ONE acknowledgement is in (or none were needed).
    if cfg!(feature = "plant_shoot_complete_early") {
        return pending.count_ones() <= 1;
    }
    pending == 0
}

/// May a core that is spinning for the big kernel lock take interrupts? It MUST: the holder may be waiting for this core's acknowledgement.
pub const fn spin_services_ipis() -> bool {
    // PLANT (`plant_shoot_spin_irq_off`): the lock waiter spins with interrupts disabled.
    !cfg!(feature = "plant_shoot_spin_irq_off")
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The ticket lock under the big kernel lock. Two counters: `next` hands out tickets, `serving` says whose turn it is.
//!
//! **F23 unit 1 (2026-10-24): the lock is MODEL-CHECKED, not only tested.** Every decision the lock makes is a pure function ([`ticket_take`], [`ticket_is_served`],
//! [`ticket_release`], [`ticket_try`]) and every method below is one atomic access plus one of those functions, so a model can drive the REAL methods one
//! atomic access at a time ([`TicketLock::take`], [`TicketLock::ready`], [`TicketLock::try_read`], [`TicketLock::try_cas`], [`TicketLock::unlock`]) and
//! compare their effect with an independent oracle. `synthyrion_kmath::smplock` does that over every interleaving at stated bounds (cores x rounds), including
//! counters that start next to `u32::MAX` so the wraparound is exercised. NOT covered by that model: memory ordering (the model is sequentially consistent;
//! the Acquire / Release pairs are tested here and on the QEMU and silicon runs).

use core::sync::atomic::{AtomicU32, Ordering};

/// Take a ticket: the ticket handed out, and the new value of `next`.
pub const fn ticket_take(next: u32) -> (u32, u32) {
    // PLANT (`plant_ticket_take_dup`): `next` is not advanced, so two cores hold the same ticket.
    if cfg!(feature = "plant_ticket_take_dup") {
        return (next, next);
    }
    (next, next.wrapping_add(1))
}

/// Is it this ticket's turn?
pub const fn ticket_is_served(serving: u32, ticket: u32) -> bool {
    // PLANT (`plant_ticket_ready_always`): every ticket is "served" (the model-level twin of `plant_lock_noop`).
    if cfg!(feature = "plant_ticket_ready_always") {
        return true;
    }
    serving == ticket
}

/// The value of `serving` after the holder releases.
pub const fn ticket_release(serving: u32) -> u32 {
    // PLANT (`plant_ticket_release_stall`): the turn is never passed on (every waiter waits forever: a deadlock).
    if cfg!(feature = "plant_ticket_release_stall") {
        return serving;
    }
    // PLANT (`plant_ticket_release_skip`): the turn skips the next ticket (its holder waits forever; the one after it is admitted early).
    if cfg!(feature = "plant_ticket_release_skip") {
        return serving.wrapping_add(2);
    }
    serving.wrapping_add(1)
}

/// `try_lock`'s decision: with `serving` read earlier and `next` read now, the new `next` if the compare-and-set succeeds (nobody holds or waits).
pub const fn ticket_try(next: u32, seen_serving: u32) -> Option<u32> {
    if next == seen_serving {
        Some(next.wrapping_add(1))
    } else {
        None
    }
}

/// **F23 item 4 (2026-11-04): the waiter's yield hint.** A fair ticket lock collapses behind a waiter whose CPU is taken away by a hypervisor (equivalence doc 1c, KNOWN DESIGN ITEM). The lock itself
/// is NOT changed (owner ruling 2026-11-04: SYNTHYRION targets bare metal, where it is the right lock; option 2 of the choice note): a waiter that has polled [`YIELD_AFTER_POLLS`] times OFFERS its CPU to
/// the platform, once per that many polls, and keeps polling. The offer is a call the CALLER supplies (this crate knows no hypervisor); with no hypervisor it does nothing and the loop is the plain
/// spin it always was. The hint touches no lock state: [`TicketLock::wait_poll`] answers exactly what [`TicketLock::ready`] answers and leaves `next` and `serving` as they were (checked as L7 by
/// `synthyrion_kmath::smplock` on every waiting state). Limit: it helps only where a hypervisor honours the offer (SYNTHYRION's own, or a paravirtual KVM); it does NOT help QEMU TCG.
pub const YIELD_AFTER_POLLS: u32 = 4096;

/// What a waiter does after a poll that said "not yet".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WaitAction {
    /// One PAUSE and poll again.
    Pause,
    /// Offer the CPU to the platform (then poll again).
    Yield,
}

/// The decision, pure: the poll count (1 for the first poll that said no) names the action. A yield every [`YIELD_AFTER_POLLS`] polls, never on the first.
pub const fn wait_action(polls: u32) -> WaitAction {
    // PLANT (`plant_wait_yield_always`): every poll offers the CPU (a flood of hypercalls under a cooperating hypervisor).
    if cfg!(feature = "plant_wait_yield_always") {
        return WaitAction::Yield;
    }
    // PLANT (`plant_wait_yield_never`): the offer is never made (the hint is dead code).
    if cfg!(feature = "plant_wait_yield_never") {
        return WaitAction::Pause;
    }
    if polls != 0 && polls % YIELD_AFTER_POLLS == 0 {
        WaitAction::Yield
    } else {
        WaitAction::Pause
    }
}

/// A fair spin lock. `lock()` returns the ticket it was served on, `unlock()` passes the turn on.
pub struct TicketLock {
    next: AtomicU32,
    serving: AtomicU32,
}

impl TicketLock {
    pub const fn new() -> Self {
        TicketLock { next: AtomicU32::new(0), serving: AtomicU32::new(0) }
    }

    /// A lock in a given state (`next`, `serving`): the model checker starts it next to `u32::MAX` to cross the wraparound. Not used by the kernel.
    pub const fn from_parts(next: u32, serving: u32) -> Self {
        TicketLock { next: AtomicU32::new(next), serving: AtomicU32::new(serving) }
    }

    /// `(next, serving)` right now (two loads: exact only while nobody else runs).
    pub fn snapshot(&self) -> (u32, u32) {
        (self.next.load(Ordering::Relaxed), self.serving.load(Ordering::Relaxed))
    }

    /// First half of `lock()`: one atomic fetch-add on `next`; returns the ticket.
    pub fn take(&self) -> u32 {
        if cfg!(feature = "plant_ticket_take_dup") {
            return ticket_take(self.next.load(Ordering::Relaxed)).0;
        }
        self.next.fetch_add(1, Ordering::Relaxed)
    }

    /// One poll of the spin loop of `lock()`: one acquire load of `serving`.
    pub fn ready(&self, ticket: u32) -> bool {
        // PLANT (`plant_lock_noop`): every caller is "served" at once (lives HERE, not in `lock()`, so the model that drives `take` + `ready` convicts it too).
        cfg!(feature = "plant_lock_noop") || ticket_is_served(self.serving.load(Ordering::Acquire), ticket)
    }

    /// Spin until it is this caller's turn. Returns the ticket (also the order cores were admitted in, which the tests and the QEMU proof read).
    pub fn lock(&self) -> u32 {
        self.lock_offering(&mut || {})
    }

    /// One poll of a waiting loop WITH the yield hint: `true` = it is this ticket's turn (nothing else happened). On "not yet" it counts the poll in `polls` and does what [`wait_action`] says: one
    /// PAUSE, or `offer()` (the platform's yield). The lock's counters are never written here, and `offer` is called with no lock state held.
    pub fn wait_poll(&self, ticket: u32, polls: &mut u32, offer: &mut dyn FnMut()) -> bool {
        if self.ready(ticket) {
            return true;
        }
        *polls = polls.wrapping_add(1);
        match wait_action(*polls) {
            WaitAction::Pause => core::hint::spin_loop(),
            WaitAction::Yield => {
                offer();
                // PLANT (`plant_wait_hint_bumps_serving`): the offer path passes the turn on (it writes `serving`), so a waiter that yields lets its successor in early.
                if cfg!(feature = "plant_wait_hint_bumps_serving") {
                    self.serving.fetch_add(1, Ordering::Relaxed);
                }
            }
        }
        false
    }

    /// `lock()` with the platform's yield offer (see [`YIELD_AFTER_POLLS`]).
    pub fn lock_offering(&self, offer: &mut dyn FnMut()) -> u32 {
        let t = self.take();
        let mut polls = 0u32;
        while !self.wait_poll(t, &mut polls, offer) {}
        t
    }

    /// First half of `try_lock()`: read `serving` (the ticket that would be served now).
    pub fn try_read(&self) -> u32 {
        self.serving.load(Ordering::Relaxed)
    }

    /// Second half of `try_lock()`: take ticket `seen` only if `next` is still `seen` (nobody took a ticket since).
    pub fn try_cas(&self, seen: u32) -> Option<u32> {
        match self.next.compare_exchange(seen, seen.wrapping_add(1), Ordering::Acquire, Ordering::Relaxed) {
            Ok(_) => Some(seen),
            Err(_) => None,
        }
    }

    /// One attempt: take the lock only if nobody holds or waits for it.
    pub fn try_lock(&self) -> Option<u32> {
        self.try_cas(self.try_read())
    }

    /// Release. Only the holder may call this.
    pub fn unlock(&self) {
        let s = self.serving.load(Ordering::Relaxed);
        // PLANT (`plant_ticket_unlock_wrapper_stall`): the METHOD forgets to store (the pure function is right), so only a model that drives the real method sees it.
        if !cfg!(feature = "plant_ticket_unlock_wrapper_stall") {
            self.serving.store(ticket_release(s), Ordering::Release);
        }
    }

    /// Tickets handed out so far (a count of acquisitions attempted, wrapping).
    pub fn tickets_issued(&self) -> u32 {
        self.next.load(Ordering::Relaxed)
    }

    /// True while someone holds the lock.
    pub fn is_held(&self) -> bool {
        self.serving.load(Ordering::Relaxed) != self.next.load(Ordering::Relaxed)
    }
}

impl Default for TicketLock {
    fn default() -> Self {
        Self::new()
    }
}

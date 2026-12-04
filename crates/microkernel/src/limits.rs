// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE KERNEL'S FIXED CAPACITIES** (F29 / WCET). Every kernel table that a worst-case-execution-time bound depends on has a NAMED capacity here, enforced at the place a row is made as a
//! NAMED refusal (never silent growth, never a panic). A lookup in a table that can grow without limit has no worst case; a table with a capacity does, and
//! `docs/kernel/wcet/wcet_constants.tsv` names each constant below so `synthyrion_wcetan check` convicts a table that disagrees with the code.
//!
//! A refusal is also COUNTED per table ([`LimitStats`], read with `Kernel::limit_refusals`), so an exhausted table is visible as an event rather than inferred from a failed spawn.

/// The most tasks the kernel holds at once (live rows of the task table). A spawn past it is refused: the legacy path answers `NO_TASK`, the authorised path `Err(WouldBlock)`
/// (a task that exits frees a row). **The retype path (`objects.rs`, `RetypeKind::Task`) is NOT guarded yet**: it waits for the SEL4-EQUIV lane's cascade unit to land (coordinated 2026-10-20), so the task bound is not yet true for retyped tasks.
pub const MAX_TASKS: usize = 4096;

/// The most windows a partition schedule may hold. `set_partition_schedule` answers `false` (nothing installed, the old schedule stays) for a longer one. The schedule's own
/// per-partition virtual-time table (`pvtime`) is built from the schedule, so it is bounded by the same number.
pub const MAX_PARTITION_WINDOWS: usize = 256;

/// The most published-but-not-yet-attached shares the kernel holds. `MapMemory` share-publish answers `WouldBlock` past it (an attach or a box disposal frees a row).
pub const MAX_SHARES: usize = 1024;

/// The most capability-node records (occupied capability slots over every CNode) the kernel holds: `MAX_TASKS` tasks times a 256-slot CNode (the largest retypable, `bits` 8). Install, derive, retype-into-slots and
/// `cs_install_child` refuse a record past it (`Invalid`, counted). Every derivation child list is a subset of the records, so it is bounded by the same number.
pub const MAX_CAP_NODES: usize = 1_048_576;

/// The most CNode objects the kernel holds. A CNode is retyped out of an untyped region and charged for its slots (`cnode_frames`), which already bounds the count by memory; this is the ENFORCED ceiling
/// the WCET analyser needs (F29-LIMITS-1: no structural size exists for a count, so a named constant): four CNodes per task at `MAX_TASKS`. A retype that would make one past it is refused
/// (`ObjError::Exhausted`, counted `Limit::CNodes`) and nothing is created.
pub const MAX_CNODES: usize = 16_384;

/// The most notification objects the kernel holds: one per task at `MAX_TASKS`, the same number the revocation-epoch table already provides slots for (`EPOCH_KIND_BOUNDS`, "notification ids"). A
/// notification keeps four words of state in object memory (`objmem.rs`), so this is also what bounds that memory's emulation. A creation past it is refused (`ObjError::Exhausted` for a retype, 0
/// for the legacy path) and COUNTED (`Limit::Notifications`); nothing is created.
pub const MAX_NOTIFICATIONS: usize = 4096;

/// The most legacy interrupt-line bindings (`bind_irq`: line -> signal capability) the kernel holds at once (F29). The table is a fixed-capacity `synthyrion_btab::BTab`, so a bind
/// and an unbind allocate nothing and have a stated worst case. A bind of a NEW line past it is refused (`WouldBlock`, counted as `Limit::IrqBindings`) and changes nothing; a
/// bind of a line that is already bound is `Invalid` as before. 16 is far above what the legacy path serves (the IOAPIC's 24 pins are claimed through the F18 IRQHandler path,
/// which has its own table) and is at most `BTAB_REF_N` (64), the capacity the generated WCET table costs the generic table at, so the cost stands for this instance too.
pub const MAX_IRQ_BINDINGS: usize = 16;

/// The object kinds a capability can name, each with the most objects of that kind that may hold a revocation-epoch slot at once. `MAX_TASKS` is the kernel's sizing unit: every kind is bounded by it
/// (a kernel with more live objects of a kind than tasks is refused at MINT, counted, never failing open: `epochs.rs`).
///
/// **HONEST ACCOUNTING (EPOCH-BOUND-UNDERCOUNT-1, found by CAP-REUSE-1; fails closed).** The first row counts IDS, not slots, and it is a SHARED POOL: a task id can hold a `Task` slot (reserved at the task's birth)
/// AND an `Endpoint` slot (at the first mint of a send capability over it), so its worst case is TWO slots per id (2 x `MAX_TASKS`), not `MAX_TASKS`. That worst case was always possible (mint reserved both
/// kinds lazily); reserving the `Task` slot at birth only makes the `Task` half unconditional. The extra slots are covered ONLY by the headroom of the whole table: the other rows are not all full at once. When
/// the table (or its floor) is exhausted, creation of a task is refused by name (`Limit::EpochSlots`) and a mint returns a capability that can never verify (`epoch_refused_mints`): nothing fails open. Raising the row
/// to 2 x `MAX_TASKS` was measured at +65,536 B of node memory (16 more `EPOCH_TABLE_FRAMES`) and refused for that cost. The last entry is the fixed set that has no task behind it: the eight special
/// objects (`SCHEDULE`, `SPAWN`, `SANDBOX`, `EXEC_MAP`, `IOMMU`, `HV`, `IOPORT_CONTROL`, `IRQ_CONTROL`), and up to 256 device and interrupt-line ids (IRQ handlers take no epoch slot: their generation is their validity, F18).
pub const EPOCH_KIND_BOUNDS: [(&str, usize); 7] = [
    ("task and endpoint ids", MAX_TASKS),
    ("notification ids", MAX_TASKS),
    ("reply ids (one per outstanding call)", MAX_TASKS),
    ("kernel objects: memory, cnode, frame, scheduling context, thread control block", MAX_TASKS),
    ("badged endpoint and signal objects, vcpu and ept ids", MAX_TASKS),
    ("scheduling contexts (kind Task, ids `SCHED_CONTEXT_BASE|n`; released when the context is destroyed)", crate::objects::MAX_SCHED_CONTEXTS),
    ("fixed special objects and device or interrupt-line ids", EPOCH_FIXED_OBJECTS),
];

/// Special objects (8: the six authorities, the I/O-port control and the IRQ control) plus the device and interrupt-line ids a kernel hands capabilities over (256).
pub const EPOCH_FIXED_OBJECTS: usize = 8 + 256;

/// The capacity of the revocation-epoch table: the SUM of [`EPOCH_KIND_BOUNDS`]. Adding an object kind means adding a row AND raising this: a compile-time assertion below stops the build if they disagree, and the test
/// `epoch_cap_is_the_sum_of_its_declared_kinds` pins the equality.
pub const EPOCH_CAP: usize = 20808;

/// The sum of [`EPOCH_KIND_BOUNDS`], computed at compile time.
const fn epoch_kind_sum() -> usize {
    let mut sum = 0usize;
    let mut i = 0usize;
    while i < EPOCH_KIND_BOUNDS.len() {
        sum += EPOCH_KIND_BOUNDS[i].1;
        i += 1;
    }
    sum
}

// The capacity is written as a literal because `synthyrion_wcetan check` matches `const EPOCH_CAP: _ = <n>;` in this file against `wcet_constants.tsv`; THIS assertion is what keeps the literal honest:
// an object kind added to [`EPOCH_KIND_BOUNDS`] without raising the capacity (or the reverse) stops the BUILD.
const _: () = assert!(EPOCH_CAP == epoch_kind_sum(), "EPOCH_CAP must equal the sum of EPOCH_KIND_BOUNDS");

/// Which table refused a row.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Limit {
    /// The task table ([`MAX_TASKS`]).
    Tasks,
    /// A partition schedule longer than [`MAX_PARTITION_WINDOWS`].
    PartitionWindows,
    /// A share published past [`MAX_SHARES`].
    Shares,
    /// A delivery refused because the receiver's inbox was full (incoming deliveries past [`crate::INBOX_CAP`], or any push past the [`crate::INBOX_SLOTS`] the queue was built with).
    Inbox,
    /// A word message refused because its sender already had [`crate::MAX_OUTSTANDING_SENDS`] outstanding.
    OutstandingSends,
    /// A run-queue push past [`MAX_TASKS`] entries (each task is queued at most once).
    RunQueue,
    /// A badged-endpoint object refused because the table already held [`MAX_BADGED_ENDPOINTS`].
    BadgedEndpoints,
    /// A capability record refused because the node table already held [`MAX_CAP_NODES`].
    CapNodes,
    /// A CNode retype refused because the kernel already held [`MAX_CNODES`].
    CNodes,
    /// A notification creation refused because the kernel already held [`MAX_NOTIFICATIONS`].
    Notifications,
    /// A task-to-scheduling-context binding refused because the fixed table was full.
    ScBindings,
    /// A legacy interrupt-line binding refused because the table already held [`MAX_IRQ_BINDINGS`].
    IrqBindings,
    /// A page-table reservation refused because it needed more than [`crate::timeprot::MAX_TABLE_RESERVE`] frames.
    TableReserve,
    /// CAP-REUSE-1: a TASK refused at birth because the revocation-epoch table (or its floor) could not give it its slots: a task that could not be revoked is never made.
    EpochSlots,
}

/// How many times each table has refused a row. The counters are `u32` and SATURATE (4.29 billion refusals of one kind): the stats live inside the `Kernel`, which is built on the boot stack, so each word counts.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct LimitStats {
    tasks: u32,
    partition_windows: u32,
    shares: u32,
    inbox: u32,
    outstanding_sends: u32,
    run_queue: u32,
    badged: u32,
    cap_nodes: u32,
    cnodes: u32,
    notifications: u32,
    sc_bindings: u32,
    irq_bindings: u32,
    table_reserve: u32,
    epoch_slots: u32,
}

impl LimitStats {
    pub(crate) fn refused(&mut self, l: Limit) {
        if cfg!(feature = "plant_f29_inbox_uncounted") && l == Limit::Inbox {
            return;
        }
        if cfg!(feature = "plant_f29_scbind_uncounted") && l == Limit::ScBindings {
            return;
        }
        if cfg!(feature = "plant_f29_irqbind_uncounted") && l == Limit::IrqBindings {
            return;
        }
        if cfg!(feature = "plant_f29_capnodes_uncounted") && l == Limit::CapNodes {
            return;
        }
        if cfg!(feature = "plant_f29_notifs_uncounted") && l == Limit::Notifications {
            return;
        }
        if cfg!(feature = "plant_f29_cnodes_uncounted") && l == Limit::CNodes {
            return;
        }
        if cfg!(feature = "plant_f29_badged_uncounted") && l == Limit::BadgedEndpoints {
            return;
        }
        if cfg!(feature = "plant_f29_runq_uncounted") && l == Limit::RunQueue {
            return;
        }
        if cfg!(feature = "plant_f29_sends_uncounted") && l == Limit::OutstandingSends {
            return;
        }
        if cfg!(feature = "plant_f29_table_reserve_uncounted") && l == Limit::TableReserve {
            return;
        }
        match l {
            Limit::Tasks => self.tasks = self.tasks.saturating_add(1),
            Limit::PartitionWindows => self.partition_windows = self.partition_windows.saturating_add(1),
            Limit::Shares => self.shares = self.shares.saturating_add(1),
            Limit::Inbox => self.inbox = self.inbox.saturating_add(1),
            Limit::OutstandingSends => self.outstanding_sends = self.outstanding_sends.saturating_add(1),
            Limit::RunQueue => self.run_queue = self.run_queue.saturating_add(1),
            Limit::BadgedEndpoints => self.badged = self.badged.saturating_add(1),
            Limit::CapNodes => self.cap_nodes = self.cap_nodes.saturating_add(1),
            Limit::CNodes => self.cnodes = self.cnodes.saturating_add(1),
            Limit::Notifications => self.notifications = self.notifications.saturating_add(1),
            Limit::ScBindings => self.sc_bindings = self.sc_bindings.saturating_add(1),
            Limit::IrqBindings => self.irq_bindings = self.irq_bindings.saturating_add(1),
            Limit::TableReserve => self.table_reserve = self.table_reserve.saturating_add(1),
            Limit::EpochSlots => self.epoch_slots = self.epoch_slots.saturating_add(1),
        }
    }
    pub fn count(&self, l: Limit) -> u64 {
        match l {
            Limit::Tasks => u64::from(self.tasks),
            Limit::PartitionWindows => u64::from(self.partition_windows),
            Limit::Shares => u64::from(self.shares),
            Limit::Inbox => u64::from(self.inbox),
            Limit::OutstandingSends => u64::from(self.outstanding_sends),
            Limit::RunQueue => u64::from(self.run_queue),
            Limit::BadgedEndpoints => u64::from(self.badged),
            Limit::CapNodes => u64::from(self.cap_nodes),
            Limit::CNodes => u64::from(self.cnodes),
            Limit::Notifications => u64::from(self.notifications),
            Limit::ScBindings => u64::from(self.sc_bindings),
            Limit::IrqBindings => u64::from(self.irq_bindings),
            Limit::TableReserve => u64::from(self.table_reserve),
            Limit::EpochSlots => u64::from(self.epoch_slots),
        }
    }
}

/// One more incoming delivery counted: `None` when the count cannot grow (overflow). A range check never wraps or saturates -- a saturated count would read as "full" and hide that an
/// overflow happened -- so the caller REFUSES (treats the inbox as full, and the refusal is counted as `Limit::Inbox`).
#[cfg(test)] // HEAPROW-INBOX unit 6: its one production caller was the heap row's inbox count; it keeps its tests and its plant
pub(crate) fn tally_incoming(count: usize) -> Option<usize> {
    if cfg!(feature = "plant_f29_saturating_count") {
        return Some(count.saturating_add(1));
    }
    count.checked_add(1)
}

#[cfg(test)]
#[allow(deprecated)] // the legacy `spawn` is the unauthorised path under test; the authorised path is exercised beside it
mod tests {
    use super::*;
    use crate::{Kernel, RetypeKind, NO_TASK};
    use synthyrion_abi::SysResult;

    fn kernel() -> Kernel {
        Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001")
    }

    /// Fill the task table to `MAX_TASKS` with frame rows retyped out of one region (what a booted kernel does), leaving the refusal counter at zero.
    fn fill_by_retype(k: &mut Kernel) {
        let ut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * (MAX_TASKS + 2), MAX_TASKS + 2).expect("a region for a full table");
        let mut made = 0usize;
        while made < MAX_TASKS {
            let n = crate::MAX_RETYPE.min(MAX_TASKS - made);
            assert!(k.retype(&ut, RetypeKind::Task, n).is_ok(), "below the bound a retype must succeed ({made} tasks so far)");
            made += n;
        }
    }

    /// **THE TASK TABLE IS FIXED-CAPACITY, AND FULL IS A NAMED, COUNTED REFUSAL.** Fill it, see the next legacy spawn answer NO_TASK and the counter move, see the table NOT grow, then
    /// free a row (Exit) and see a spawn succeed again: capacity is not a one-way door.
    #[test]
    fn task_table_refuses_at_capacity_counts_it_and_recovers() {
        let mut k = kernel();
        // HEAPROW-INBOX-1c: a boot task has a reserve slot, not a heap row, so the table is filled THROUGH RETYPE from one region (the 11-10 decision, scope 1b-2); the legacy spawn is then refused by the SAME gate
        fill_by_retype(&mut k);
        let last = k.tasks.iter().map(|(id, _)| *id).last().expect("a task");
        assert_eq!(k.tasks.len(), MAX_TASKS);
        assert_eq!(k.limit_refusals(Limit::Tasks), 0, "filling to capacity is not a refusal");
        assert_eq!(k.spawn(), NO_TASK, "the table is full");
        assert_eq!(k.tasks.len(), MAX_TASKS, "a refused spawn must not grow the table");
        assert_eq!(k.limit_refusals(Limit::Tasks), 1, "the refusal is counted");
        // free a row, and a spawn works again
        let r = k.syscall(last, synthyrion_abi::Request { call: synthyrion_abi::Syscall::Exit, cap: Kernel::endpoint_cap(last, synthyrion_caps::Rights::EMPTY), args: [0; 4] });
        assert_eq!(r, SysResult::Ok(0));
        assert_ne!(k.spawn(), NO_TASK, "an exited task frees its row");
        assert_eq!(k.limit_refusals(Limit::Tasks), 1);
    }

    /// The AUTHORISED spawn path asks the same gate: a full table answers `Err(WouldBlock)`, counts it, and does not grow.
    #[test]
    fn authorised_spawn_is_refused_by_the_same_gate() {
        let mut k = kernel();
        let auth = k.sealed_spawn_cap(synthyrion_caps::Rights::WRITE);
        // filled through RETYPE (HEAPROW-INBOX-1c: the boot reserve holds a handful of tasks, never a full table)
        fill_by_retype(&mut k);
        assert_eq!(k.spawn_authorized(&auth, false, 1), Err(SysResult::WouldBlock));
        assert_eq!(k.tasks.len(), MAX_TASKS);
        assert_eq!(k.limit_refusals(Limit::Tasks), 1);
    }

    /// **THE RETYPE PATH IS BOUNDED BY THE SAME TABLE** (TASK-RETYPE-BOUND-1; `authorised_spawn_is_refused_by_the_same_gate` above fills the same bound through the heap path and stays). Fill the
    /// table to `MAX_TASKS` by RETYPE (frame rows) out of one region; one more is `Exhausted` and counted; the table does not grow. This closes the written gap "limits.rs:237 fills via the
    /// pre-seal heap path". Planted fault `plant_retype_task_unbounded`: no guard -> the extra retype succeeds -> RED.
    #[test]
    fn retype_fills_the_task_table_to_the_bound_and_one_more_is_refused() {
        let mut k = kernel();
        let ut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * (MAX_TASKS + 2), MAX_TASKS + 2).expect("a region for a full table");
        let mut made = 0usize;
        while made < MAX_TASKS {
            let n = crate::MAX_RETYPE.min(MAX_TASKS - made);
            assert!(k.retype(&ut, RetypeKind::Task, n).is_ok(), "below the bound a retype must succeed ({made} tasks so far)");
            made += n;
        }
        assert_eq!(k.tasks.len(), MAX_TASKS);
        assert_eq!(k.task_rows_by_home(), (0, MAX_TASKS), "every one of them a frame row");
        assert_eq!(k.limit_refusals(Limit::Tasks), 0, "filling to capacity is not a refusal");
        assert_eq!(k.retype(&ut, RetypeKind::Task, 1).err(), Some(crate::ObjError::Exhausted), "the table is full");
        assert_eq!(k.tasks.len(), MAX_TASKS, "a refused retype must not grow the table");
        assert_eq!(k.limit_refusals(Limit::Tasks), 1, "and the refusal is counted");
    }

    /// **A RETYPE COUNT PAST THE BOUND IS ALL OR NOTHING**: with one row of room, retyping two is refused whole (no row made, no id consumed, the region's watermark unmoved), and a retype of one
    /// then still succeeds out of the same region. Planted fault `plant_retype_task_unbounded` -> the two are made -> RED.
    #[test]
    fn a_retype_count_past_the_task_bound_is_refused_whole() {
        let mut k = kernel();
        let ut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * (MAX_TASKS + 3), MAX_TASKS + 3).expect("a region");
        let mut made = 0usize;
        while made < MAX_TASKS - 1 {
            let n = crate::MAX_RETYPE.min(MAX_TASKS - 1 - made);
            assert!(k.retype(&ut, RetypeKind::Task, n).is_ok());
            made += n;
        }
        let (len, next) = (k.tasks.len(), k.next_id);
        assert_eq!(k.retype(&ut, RetypeKind::Task, 2).err(), Some(crate::ObjError::Exhausted));
        assert_eq!((k.tasks.len(), k.next_id), (len, next), "nothing made and no id consumed");
        assert_eq!(k.limit_refusals(Limit::Tasks), 1);
        assert!(k.retype(&ut, RetypeKind::Task, 1).is_ok(), "the region was not touched by the refused count: one more fits");
        assert_eq!(k.tasks.len(), MAX_TASKS);
    }

    /// **A PARTITION SCHEDULE LONGER THAN THE CAPACITY IS REFUSED, NAMED AND COUNTED, AND THE OLD SCHEDULE STAYS.**
    #[test]
    fn partition_schedule_past_capacity_is_refused_and_keeps_the_old_one() {
        use crate::Window;
        let mut k = kernel();
        let w = |p: u64| Window { partition: p, ticks: 1 };
        let ok: Vec<Window> = (1..=MAX_PARTITION_WINDOWS as u64).map(w).collect();
        assert!(k.set_partition_schedule(ok.clone()), "exactly the capacity is accepted");
        assert_eq!(k.limit_refusals(Limit::PartitionWindows), 0);
        let too_long: Vec<Window> = (1..=MAX_PARTITION_WINDOWS as u64 + 1).map(w).collect();
        assert!(!k.set_partition_schedule(too_long), "one window more is refused");
        assert_eq!(k.limit_refusals(Limit::PartitionWindows), 1, "the refusal is counted");
        assert_eq!(k.partition_schedule.len(), MAX_PARTITION_WINDOWS, "the previously installed schedule is untouched");
    }

    /// **PUBLISHING A SHARE PAST THE CAPACITY IS REFUSED (WouldBlock), COUNTED, AND THE TABLE DOES NOT GROW.**
    #[test]
    fn share_publish_past_capacity_is_refused_and_does_not_grow() {
        use crate::bindings::Share;
        let mut k = kernel();
        let owner = k.spawn();
        let peer = k.spawn();
        // a mapping to publish
        let r = k.syscall(owner, synthyrion_abi::Request { call: synthyrion_abi::Syscall::MapMemory, cap: Kernel::endpoint_cap(owner, synthyrion_caps::Rights::MAP), args: [0x4000_0000, 4096, crate::MAP_MODE_ANON, 0] });
        assert!(matches!(r, SysResult::Ok(_)), "the owner maps a page: {r:?}");
        for i in 0..MAX_SHARES as u64 {
            let _ = k.shares.insert(&mut k.spaces.obj_ram, 1_000_000 + i, Share { owner_root: 1, owner_virt: 0, len: 4096, peer: core::num::NonZeroU64::new(peer).expect("peer is a live task id, never 0") });
        }
        let r = k.syscall(owner, synthyrion_abi::Request { call: synthyrion_abi::Syscall::MapMemory, cap: Kernel::endpoint_cap(owner, synthyrion_caps::Rights::MAP), args: [0x4000_0000, 4096, crate::MAP_MODE_SHARE_PUBLISH, peer] });
        assert_eq!(r, SysResult::WouldBlock, "the table is full");
        assert_eq!(k.shares.len(), MAX_SHARES, "a refused publish must not grow the table");
        assert_eq!(k.limit_refusals(Limit::Shares), 1);
    }

    /// **THE INBOX COUNT NEVER SATURATES: AT ITS MAXIMUM THE COUNT IS REFUSED** (range-path arithmetic is `checked_*`). Planted fault (feature `plant_f29_saturating_count`): `saturating_add` is used -> RED.
    #[test]
    fn the_incoming_count_refuses_at_its_maximum_instead_of_saturating() {
        assert_eq!(tally_incoming(0), Some(1));
        assert_eq!(tally_incoming(31), Some(32));
        assert_eq!(tally_incoming(usize::MAX - 1), Some(usize::MAX));
        assert_eq!(tally_incoming(usize::MAX), None, "the count cannot grow past its maximum: refused, not saturated");
    }

    /// **THE RUN QUEUE IS BOUNDED BY MAX_TASKS; A PUSH PAST IT IS REFUSED, COUNTED, AND THE QUEUE DOES NOT GROW** (F29-LIMITS-1). Filling to the cap is not a refusal.
    /// Planted fault (feature `plant_f29_runq_uncounted`): the refusal is not counted -> this goes RED.
    #[test]
    fn run_queue_past_capacity_is_refused_and_counted() {
        let mut k = kernel();
        for i in 0..MAX_TASKS as u64 {
            k.run_queue_enqueue(10_000_000 + i);
        }
        assert_eq!(k.limit_refusals(Limit::RunQueue), 0, "filling to capacity is not a refusal");
        let before = k.run_queue_len();
        k.run_queue_enqueue(1);
        assert_eq!(k.limit_refusals(Limit::RunQueue), 1, "the refusal is counted");
        assert_eq!(k.run_queue_len(), before, "a refused push does not grow the queue");
    }

    /// **THE BADGED-ENDPOINT TABLE IS FIXED-CAPACITY (MAX_BADGED_ENDPOINTS); A NEW ONE PAST IT IS REFUSED, COUNTED, AND THE TABLE DOES NOT GROW** (F29-LIMITS-1; `endpoint_target` is a lookup in it).
    /// Planted fault (feature `plant_f29_badged_uncounted`): the refusal is not counted -> this goes RED.
    #[test]
    fn badged_endpoint_table_past_capacity_is_refused_and_counted() {
        let mut k = kernel();
        let t = k.spawn();
        let r = synthyrion_caps::Rights::READ.union(synthyrion_caps::Rights::WRITE);
        for b in 1..=crate::MAX_BADGED_ENDPOINTS as u64 {
            assert!(k.mint_badged_endpoint(t, b, r).is_some(), "below capacity an insert succeeds");
        }
        assert_eq!(k.limit_refusals(Limit::BadgedEndpoints), 0, "filling to capacity is not a refusal");
        assert!(k.mint_badged_endpoint(t, 100_000, r).is_none(), "the table is full");
        assert_eq!(k.limit_refusals(Limit::BadgedEndpoints), 1, "the refusal is counted");
        assert!(k.mint_badged_endpoint(t, 100_001, r).is_none());
        assert_eq!(k.limit_refusals(Limit::BadgedEndpoints), 2);
    }

    /// **THE CAPABILITY-NODE TABLE HAS AN ENFORCED MAXIMUM; A RECORD PAST IT IS REFUSED, COUNTED, AND CHANGES NOTHING** (F29-LIMITS-1; the derivation child lists are bounded by it). A request that would overflow
    /// the counter arithmetic is refused too (never wrapped). Planted fault (feature `plant_f29_capnodes_uncounted`): the refusal is not counted -> this goes RED.
    #[test]
    fn cap_node_table_past_capacity_is_refused_and_counted() {
        use crate::CsError;
        let mut k = kernel();
        assert_eq!(k.node_room(1), Ok(()));
        assert_eq!(k.node_room(MAX_CAP_NODES), Ok(()), "exactly the capacity is allowed");
        assert_eq!(k.limit_refusals(Limit::CapNodes), 0, "room is not a refusal");
        assert_eq!(k.node_room(MAX_CAP_NODES + 1), Err(CsError::Invalid));
        assert_eq!(k.limit_refusals(Limit::CapNodes), 1, "the refusal is counted");
        assert_eq!(k.node_room(usize::MAX), Err(CsError::Invalid), "an overflowing request is refused, not wrapped");
        assert_eq!(k.limit_refusals(Limit::CapNodes), 2);
    }

    /// **THE CNODE COUNT HAS AN ENFORCED MAXIMUM; A RETYPE PAST IT IS REFUSED, COUNTED, AND CREATES NOTHING** (F29-LIMITS-1; the CNode map the capability calls look up is bounded by it).
    /// Exactly the capacity is allowed, one more is `Exhausted`, an overflowing request is refused rather than wrapped.
    /// Planted faults: feature `plant_f29_cnodes_uncounted` (the refusal is not counted) and feature `plant_f29_cnodes_nocap` (the cap is removed) each turn this RED.
    #[test]
    fn cnode_count_past_capacity_is_refused_and_counted() {
        use crate::ObjError;
        assert_eq!(crate::MAX_CNODES, 4 * MAX_TASKS, "four CNodes per task");
        let mut k = kernel();
        assert_eq!(k.cnode_room(1), Ok(()));
        assert_eq!(k.cnode_room(crate::MAX_CNODES), Ok(()), "exactly the capacity is allowed");
        assert_eq!(k.limit_refusals(Limit::CNodes), 0, "room is not a refusal");
        assert_eq!(k.cnode_room(crate::MAX_CNODES + 1), Err(ObjError::Exhausted), "one past the maximum is refused");
        assert_eq!(k.limit_refusals(Limit::CNodes), 1, "the refusal is counted");
        assert_eq!(k.cnode_room(usize::MAX), Err(ObjError::Exhausted), "an overflowing request is refused, not wrapped");
        assert_eq!(k.limit_refusals(Limit::CNodes), 2);
    }

    /// **THE NOTIFICATION COUNT HAS AN ENFORCED MAXIMUM** (F29; it bounds the object-memory emulation). Exactly the capacity is allowed, one more is refused and counted, an overflowing request is
    /// refused rather than wrapped. Planted faults: `plant_f29_notifs_uncounted` (not counted) and `plant_f29_notifs_nocap` (the cap removed) each turn this RED.
    #[test]
    fn notification_count_past_capacity_is_refused_and_counted() {
        assert_eq!(crate::MAX_NOTIFICATIONS, MAX_TASKS, "one notification per task");
        let mut k = kernel();
        assert!(k.notif_room(1));
        assert!(k.notif_room(crate::MAX_NOTIFICATIONS), "exactly the capacity is allowed");
        assert_eq!(k.limit_refusals(Limit::Notifications), 0, "room is not a refusal");
        assert!(!k.notif_room(crate::MAX_NOTIFICATIONS + 1), "one past the maximum is refused");
        assert_eq!(k.limit_refusals(Limit::Notifications), 1, "the refusal is counted");
        assert!(!k.notif_room(usize::MAX), "an overflowing request is refused, not wrapped");
        assert_eq!(k.limit_refusals(Limit::Notifications), 2);
    }

    /// **THE REAL-MEMORY REGION LIST HAS AN ENFORCED LENGTH** (F29: the physical-address translation walks it on every object-memory access). `MAX_MEM_REGIONS` regions are accepted, one more is
    /// refused (`TooManyRegions`) and no kernel is built. Planted fault (feature `plant_f29_regions_nocap`): the cap is removed -> this goes RED.
    #[test]
    fn a_memory_layout_with_too_many_regions_is_refused() {
        use crate::{MemError, MAX_MEM_REGIONS};
        let layout = |n: usize| -> alloc::vec::Vec<(u64, u64)> { (0..n as u64).map(|i| (0x10_0000 + i * 0x40_0000, if i == 0 { 1024 } else { 16 })).collect() };
        assert_eq!(crate::Kernel::check_memory(&layout(MAX_MEM_REGIONS), &[]), Ok(()), "exactly the maximum is allowed");
        assert_eq!(crate::Kernel::check_memory(&layout(MAX_MEM_REGIONS + 1), &[]), Err(MemError::TooManyRegions), "one more is refused");
    }

    /// **THE TASK-TO-CONTEXT TABLE IS FIXED-CAPACITY (MAX_SCHED_CONTEXTS); A BINDING PAST IT IS REFUSED, COUNTED, AND THE TABLE DOES NOT GROW** (F29-LIMITS-1; it replaced a heap-grown BTreeMap).
    /// Planted fault (feature `plant_f29_scbind_uncounted`): the refusal is not counted -> this goes RED.
    #[test]
    fn task_to_context_table_past_capacity_is_refused_and_counted() {
        let mut k = kernel();
        for t in 0..crate::MAX_SCHED_CONTEXTS as u64 {
            assert!(k.sc_of_insert(1_000_000 + t, 7), "below capacity a binding succeeds");
        }
        assert_eq!(k.limit_refusals(Limit::ScBindings), 0, "filling to capacity is not a refusal");
        assert!(!k.sc_of_insert(2_000_000, 7), "the table is full");
        assert_eq!(k.limit_refusals(Limit::ScBindings), 1, "the refusal is counted");
        assert!(k.sc_of_insert(1_000_000, 8), "re-binding an existing task replaces its entry and needs no new slot");
        assert_eq!(k.limit_refusals(Limit::ScBindings), 1);
    }
}

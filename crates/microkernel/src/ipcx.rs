// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-IPC (owner ruling SEL4-FEATURES-1, 2026-10-19): the kernel features the seL4 comparison named as missing, built from the
//! FACTS of what each must do (nothing here is seL4 code). `impl Kernel` is split across files by the question each answers; this file
//! answers "who may reconfigure the kernel's own scheduling, and how do tasks wait for, answer and notify one another".
//!
//! Every operation takes a [`SealedCap`] the kernel itself minted and VERIFIES it (authentic, unrevoked, right kind/object/rights)
//! before it acts -- the same order `Kernel::syscall_sealed` uses. They are `Kernel` methods rather than new `synthyrion_abi::Syscall`
//! selectors on purpose: the selector enum is matched exhaustively by other crates, so growing it is a separate, coordinated change
//! (see `docs/kernel/SYNTHYRION_KERNEL_INTERFACE.md` section 2.3, which reserves the numbers).
use super::*;
use crate::chainstore::ChainStore;
use crate::framemap::IdList;
use crate::pairrec::{BadgedRec, SignalRec, PAIR_BLOCK_WORDS, PAIR_D};
use synthyrion_capauth::SealedCap;
use self::taskxgate::TaskXGate;
use self::taskxgrants::TaskXGrants;

/// **Update a task's gate state in place** (IPC-GATE-STATE-1): runs `$f` on the gate piece of task `$who` of kernel `$k` and answers `Some(its result)`, or `None` when the task does not exist (nothing is
/// kept for it). A macro, so each use is a plain monomorphic call of `Task::update_gate`. PLANT (feature `plant_gate_state_heap`): every update leaks a 64 B heap block, as a heap map keyed by
/// task id would hold one.
macro_rules! gate_upd {
    ($k:expr, $who:expr, $f:expr) => {{
        #[cfg(feature = "plant_gate_state_heap")]
        core::hint::black_box(Box::leak(Box::new([0u8; 64])));
        let who = $who;
        match $k.tasks.get_mut(&who) {
            Some(t) => Some(t.update_gate(&mut $k.spaces.obj_ram, $f)),
            None => None,
        }
    }};
}
use alloc::boxed::Box;

/// The object a scheduling-authority capability names: kind [`ObjKind::Task`], object `0`. Task ids start at 1, so `0` is never a task;
/// it stands for "the scheduler itself".
pub const SCHEDULE_OBJECT: u64 = 0;

impl Kernel {
    /// **Mint the partition-schedule authority** (kind Task, object [`SCHEDULE_OBJECT`]). Holding it with WRITE is what lets a caller
    /// install a time-partition schedule ([`Kernel::set_partition_schedule_sealed`]) and, with the very same check, return the
    /// kernel to unscheduled ([`Kernel::reset_partition_schedule_sealed`]). Withdrawn like any capability:
    /// `revoke_object_caps(SCHEDULE_OBJECT)`.
    pub fn sealed_schedule_cap(&self, rights: Rights) -> SealedCap {
        self.cap_authority.mint(ObjKind::Task, SCHEDULE_OBJECT, rights)
    }

    /// The ONE authority test for reconfiguring the partition schedule. Install and reset both call exactly this, so they cannot
    /// drift apart: whatever can install can reset, and nothing else can do either.
    pub(super) fn schedule_authority(&self, cap: &SealedCap) -> bool {
        self.cap_verify(cap) && cap.kind() == ObjKind::Task && cap.object() == SCHEDULE_OBJECT && cap.allows(Rights::WRITE)
    }

    /// **Install a time-partition schedule under a capability.** `Denied` without the schedule authority (nothing changes);
    /// `Invalid` for a schedule [`Kernel::set_partition_schedule`] refuses; `Ok(windows)` otherwise.
    pub fn set_partition_schedule_sealed(&mut self, cap: &SealedCap, schedule: Vec<Window>) -> SysResult {
        self.install_partition_schedule_sealed(cap, &schedule)
    }

    /// **The gate entry (selector 32), on a slice** (F29 A2): the same answers as [`Kernel::set_partition_schedule_sealed`], with nothing allocated or freed.
    pub fn install_partition_schedule_sealed(&mut self, cap: &SealedCap, schedule: &[Window]) -> SysResult {
        if !self.schedule_authority(cap) {
            return SysResult::Denied;
        }
        let n = schedule.len() as u64;
        if self.install_partition_schedule(schedule) {
            SysResult::Ok(n)
        } else {
            SysResult::Invalid
        }
    }

    /// **PARTITION-RESET-1 (owner 2026-10-19): return the kernel to unscheduled.** Needs the SAME capability as installing a schedule,
    /// so it stays a privileged, audited act. `Denied` without it (the schedule keeps running); `Invalid` when no schedule is installed
    /// (nothing to reset, nothing changed); otherwise `Ok(windows removed)` and [`Kernel::schedule_partitioned`] is again exactly
    /// [`Kernel::schedule_2tier`]. The tick counter and every partition's own virtual time are dropped with the schedule, so a later
    /// install starts from window 0 with each partition at the system's virtual time (the same state a first install produces).
    pub fn reset_partition_schedule_sealed(&mut self, cap: &SealedCap) -> SysResult {
        if !self.schedule_authority(cap) {
            return SysResult::Denied;
        }
        if self.partition_schedule.is_empty() {
            return SysResult::Invalid;
        }
        // SCHED-DOMAIN-1: with isolation armed, dropping the schedule while tasks of several partitions exist would make the kernel Unprotected.
        if self.o.isolation_armed && self.more_than_one_home_partition() {
            return SysResult::Denied;
        }
        let n = self.partition_schedule.len() as u64;
        self.partition_schedule.clear();
        self.ptick = 0;
        self.pvtime.clear();
        self.prune_sched_partitions();
        SysResult::Ok(n)
    }

    /// Forget every scheduling-partition move that no longer names a window owner (the schedule changed or was reset): such a task
    /// would otherwise never be dispatched. It returns to its home partition.
    pub(super) fn prune_sched_partitions(&mut self) {
        // F29 U1: a counted owner check over the schedule slice (at most MAX_PARTITION_WINDOWS windows), no Vec and no collect.
        // IPC-INFRAME3: the window scan is its own function (`window_owned`), so the analyser prices the per-task read and update once per task, not once per window.
        let sched = self.partition_schedule.as_slice();
        for t in self.tasks.values_mut() {
            if let Some(p) = t.x(&self.spaces.obj_ram).sched_partition {
                if !window_owned(sched, p) {
                    t.update_x(&mut self.spaces.obj_ram, |p| p.sched_partition = None);
                }
            }
        }
    }

    /// **MOVE A TASK BETWEEN TIME PARTITIONS (SEL4-FEATURES-1 #4).** Under the schedule authority (the capability that installs and
    /// resets the schedule), the scheduler dispatches `task` in `partition`'s windows from now on. `partition` must own a window of the
    /// installed schedule, otherwise the task could never run: `Invalid` (an empty schedule is `Invalid` too). `Denied` without the
    /// authority; `Invalid` for an unknown task. `Ok(previous scheduling partition)` on success, and the task joins the new partition's
    /// virtual time (never ahead of its peers, never behind: the same join rule as a wake-up). Moving a task to its home partition
    /// clears the move. Only SCHEDULING moves: the task's address space, and so every memory-isolation fact, is unchanged.
    pub fn move_task_partition_sealed(&mut self, cap: &SealedCap, task: u64, partition: u64) -> SysResult {
        if !self.schedule_authority(cap) {
            return SysResult::Denied;
        }
        // R15-H3: the owner scan is `schedule_owns` (one counted loop, its own row), where it was `iter().any(closure)`
        if !self.tasks.contains_key(&task) || !schedule_owns(self.partition_schedule.as_slice(), partition) {
            return SysResult::Invalid;
        }
        let prev = self.sched_partition_of(task).unwrap_or(0);
        let vt = self.join_vtime(partition);
        if let Some(t) = self.tasks.get_mut(&task) {
            let home = if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root };
            t.update_x(&mut self.spaces.obj_ram, |p| p.sched_partition = if partition == home { None } else { Some(partition) });
            t.update_core(&mut self.spaces.obj_ram, |p| p.pass = stride_join(p.pass, vt));
        }
        SysResult::Ok(prev)
    }
}

/// R15-H3: does any window of the installed schedule belong to `partition`? ONE counted `for` over at most MAX_PARTITION_WINDOWS windows (the schedule is refused above it), returning at the first. The
/// answer `move_task_partition_sealed` asks (it was `iter().any(closure)`); `window_owned` keeps its own plant, so the two stay separate.
fn schedule_owns(sched: &[Window], partition: u64) -> bool {
    for i in 0..crate::MAX_PARTITION_WINDOWS {
        let Some(w) = sched.get(i) else { break };
        if w.partition == partition {
            return true;
        }
    }
    false
}

/// Does any window of the installed schedule belong to `partition`? One counted scan over the schedule slice (which `set_partition_schedule` keeps
/// at or below MAX_PARTITION_WINDOWS). Behaviour of the former inline scan in `prune_sched_partitions`, moved so the loop row is its own row.
fn window_owned(sched: &[Window], partition: u64) -> bool {
    let mut owned = false;
    let mut i = 0usize;
    while i < sched.len() {
        if sched.get(i).is_some_and(|w| w.partition == partition) {
            owned = true;
        }
        i = i.saturating_add(1);
    }
    // PLANT (`plant_prune_owned_inverted`): the answer inverted, so the prune keeps the tasks nobody owns and sends the owned ones home.
    if cfg!(feature = "plant_prune_owned_inverted") {
        return !owned;
    }
    owned
}

// ════════════════════════════════════════════ #1 call/reply and #8 capabilities in messages ════════════════════════════════════════════
//
// FACTS the design follows (what a synchronous call must do, not how any other kernel does it):
//   * a CALL queues a message at the callee and BLOCKS the caller until the callee answers;
//   * the answer travels on a ONE-SHOT REPLY capability the kernel mints when the callee receives the call: using it consumes it, a copy of
//     it is dead after the first use, and only the task it was issued to may use it;
//   * the reply capability is REVOKED when the caller dies (the answer has nobody to go to), and when the callee dies unanswered the caller is
//     WOKEN with `Aborted` (never left blocked forever -- the BOUNCE ruling's "never drop" applied to a call);
//   * a capability TRAVELS in a message (call, send or reply) only if the endpoint capability the sender used holds GRANT; the capability
//     carried must itself verify (not forged, not revoked) when sent AND when received, so authority cannot be minted by passing a value;
//   * a refused call/send/reply changes nothing: nothing queued, nobody blocked, no slot consumed.

/// Most capabilities one message may carry.
pub const MAX_XFER_CAPS: usize = 3;

/// Reply-capability objects live above this bit (kind Endpoint, right WRITE [+ GRANT]); task ids never reach it, so a reply capability
/// can never be mistaken for an endpoint capability over a task.
const REPLY_BASE: u64 = 1 << 63;

/// Badged-endpoint objects (kind Endpoint) carry this tag in their top three bits (`0b001`) AND bit 56 (the IPC discriminator: the plain `0b001`, `0b010`, `0b011` tags are the frame, untyped and CNode id ranges): distinct from task ids (`0b000`), signal
/// objects (`0b011`, [`SIGNAL_TAG`]) and reply objects (bit 63). SEL4-EQUIV B10.
const BADGED_TAG: u64 = 0x2100_0000_0000_0000; // 0b001 << 61 | 1 << 56: bit 56 keeps it disjoint from FRAME_OBJ_BASE (1 << 61), tests/object_ranges.rs
/// Most distinct (task, badge) pairs the kernel will mint endpoint capabilities for.
pub const MAX_BADGED_ENDPOINTS: usize = 256;
/// Signal slots (signal-capability objects) that may exist at once: the table is bounded, a full table is a named refusal.
pub const MAX_SIGNAL_SLOTS: usize = 256;

/// How a blocked call ended -- what the caller's resumed call "returns".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallResult {
    /// The callee replied: the answer word and any capabilities it carried (only when the call's endpoint capability held GRANT).
    Replied { msg: u64, caps: CapList },
    /// The callee exited (or its box was disposed) before answering: the call is over and no answer is coming.
    Aborted,
}

/// What a [`Kernel::receive`] hands the receiver.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Received {
    /// Nothing queued.
    Empty,
    /// A one-way message (word + any capabilities that travelled with it).
    Msg { from: u64, msg: u64, caps: CapList },
    /// A CALL: answer it by `reply` with the one-shot capability here. `caps` travelled with the call.
    Call { from: u64, msg: u64, reply: SealedCap, caps: CapList },
    /// One of this task's OWN messages came back undelivered (its receiver exited).
    Bounced(u64),
    /// The badge word of the notification this task is BOUND to: every badge signalled since the last receive, OR-merged. Clears it.
    Signal(u64),
    /// A one-way message that arrived over a BADGED endpoint capability: the badge was fixed by whoever minted that capability
    /// ([`Kernel::mint_badged_endpoint`]), never by the sender, so the receiver learns WHICH capability was used.
    BadgedMsg { badge: u64, from: u64, msg: u64, caps: CapList },
    /// A CALL over a badged endpoint capability (see [`Received::BadgedMsg`]); answer it by `reply` as for [`Received::Call`].
    BadgedCall { badge: u64, from: u64, msg: u64, reply: SealedCap, caps: CapList },
    /// A FAULT report for a task this task is the handler of: answer it with `reply` (the task resumes) or end the suspension with
    /// `restart_task`. The faulting task stays suspended until one of them.
    Fault { task: u64, fault: Fault, reply: SealedCap },
}

/// What one [`Kernel::receive_taken`] took, enough to put it back ([`Kernel::unreceive`]): FIXED size, nothing allocated. `prev` is the transfer list the task held before the receive.
pub(crate) enum Taken {
    /// Nothing was queued: only `prev` was reset.
    Nothing { prev: XferList },
    /// A notification word was taken (and cleared) from `n`.
    Signal { prev: XferList, n: u64, word: u64 },
    /// The fault report with reply id `id` was marked as read.
    Fault { prev: XferList, id: u64 },
    /// The delivery that was at the head of the inbox, whole (its lists as they were queued).
    Inbox { prev: XferList, d: Delivery },
}

/// A queued message richer than one word.
/// **A capability a message carries over the GATE (DISPATCH-1 cap transfer, seL4 `extraCaps`).** The sender named it by a pointer in ITS OWN CSpace; the kernel resolved the pointer AT SEND TIME and
/// keeps what it found: `src` is the sender's capability slot node (the derivation-tree parent of the copy the receiver will get), and `rights` is what that node held
/// then. The receiver's copy is made when the message is RECEIVED (into a slot the receiver names), as a CHILD of `src`: revoking the sender's capability revokes the copy. Only the node id and
/// the rights are kept (node ids are never reused, so `src` names exactly the capability the sender named; its kind, object and badge are read from the node when the copy is made): sixteen bytes,
/// which is what the task object's inbox budget is charged per carried capability.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct XferCap {
    // The node id is kept as two 32-bit halves so the record is 12 bytes of alignment 4, not 16 of alignment 8: a delivery carries up to `MAX_XFER_CAPS` of them in each of the 64 inbox
    // slots of every task object, so every byte here is 64 x 3 bytes of the task object's charge (F29).
    src_lo: u32,
    src_hi: u32,
    rights: Rights,
}

impl XferCap {
    pub(crate) const fn new(src: u64, rights: Rights) -> Self {
        XferCap { src_lo: src as u32, src_hi: (src >> 32) as u32, rights }
    }

    pub(crate) fn src(&self) -> u64 {
        (u64::from(self.src_hi) << 32) | u64::from(self.src_lo)
    }

    pub(crate) fn rights(&self) -> Rights {
        self.rights
    }
}

/// The capabilities one message carries over the gate: at most [`MAX_XFER_CAPS`], held INLINE and `Copy` (no heap, so nothing in the transfer paths is built and dropped: the census measures a
/// function that drops a `Vec` as one whose destructor may panic).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct XferList {
    n: u8,
    /// The purge epoch the node ids in `v` were taken in (`cspace/nodeid.rs`): the list is dead once the kernel's epoch has moved. A `u16` in the padding after `n`, so the list stays 40 bytes.
    epoch: u16,
    v: [XferCap; MAX_XFER_CAPS],
}

impl XferList {
    pub(crate) const EMPTY: XferList = XferList { n: 0, epoch: 0, v: [XferCap::new(0, Rights::EMPTY); MAX_XFER_CAPS] };

    pub(crate) fn len(&self) -> usize {
        usize::from(self.n)
    }

    pub(crate) fn epoch(&self) -> u16 {
        self.epoch
    }

    pub(crate) fn set_epoch(&mut self, epoch: u16) {
        self.epoch = epoch;
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.n == 0
    }

    pub(crate) fn as_slice(&self) -> &[XferCap] {
        self.v.get(..usize::from(self.n)).unwrap_or(&[])
    }

    /// Append one; `false` (nothing changed) when the list is full.
    pub(crate) fn push(&mut self, c: XferCap) -> bool {
        match self.v.get_mut(usize::from(self.n)) {
            Some(slot) => {
                *slot = c;
                self.n = self.n.saturating_add(1); // at most MAX_XFER_CAPS (3): the slot lookup above has already refused a full list
                true
            }
            None => false,
        }
    }
}

impl Default for XferList {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// **The capabilities one message carries: a FIXED list of at most [`MAX_XFER_CAPS`]** (F29: the queued message, the received message and the call result each held a `Vec<SealedCap>`, which
/// allocates, and the WCET analyser never costs an allocation). The capacity is the existing per-message limit `MAX_XFER_CAPS`, which `check_xfer` already enforces before any copy; a list
/// longer than it is a typed error ([`CapListFull`]), never a truncation. The unused places hold the INERT filler ([`SealedCap::FILLER`]: it never verifies, under any key), and the list ends
/// at the first filler, so no length word is needed (a length word cost 8 bytes in each of the 64 inbox slots of every task object). It dereferences to the capabilities it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapList {
    a: [SealedCap; MAX_XFER_CAPS],
}

/// A capability pushed onto a full [`CapList`], or the inert filler pushed onto any list (it is not a capability): refused, nothing changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapListFull;

impl CapList {
    /// No capabilities.
    pub const EMPTY: CapList = CapList { a: [SealedCap::FILLER; MAX_XFER_CAPS] };

    /// How many capabilities the list holds: the places before the first filler (a counted loop of at most `MAX_XFER_CAPS`).
    pub fn len(&self) -> usize {
        let mut n = 0;
        while n < MAX_XFER_CAPS {
            match self.a.get(n) {
                Some(c) if !c.is_filler() => n += 1,
                _ => break,
            }
        }
        n
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The capability in place `i`, or `None` past the end of the list.
    pub fn nth(&self, i: usize) -> Option<&SealedCap> {
        match self.a.get(i) {
            Some(c) if !c.is_filler() => Some(c),
            _ => None,
        }
    }

    /// The capabilities, in order.
    pub fn as_slice(&self) -> &[SealedCap] {
        // PLANT (feature `plant_f29_caplist_exposes_filler`): the whole array is exposed, the unused places included
        #[cfg(feature = "plant_f29_caplist_exposes_filler")]
        return &self.a;
        #[cfg(not(feature = "plant_f29_caplist_exposes_filler"))]
        self.a.get(..self.len()).unwrap_or(&[])
    }

    /// Add one capability at the end. `CapListFull` when the list already holds `MAX_XFER_CAPS`, or when `c` is the inert filler.
    pub fn push(&mut self, c: SealedCap) -> Result<(), CapListFull> {
        if c.is_filler() {
            return Err(CapListFull);
        }
        let n = self.len();
        match self.a.get_mut(n) {
            Some(slot) => {
                *slot = c;
                Ok(())
            }
            None => Err(CapListFull),
        }
    }

    /// Copy `caps` into a fixed list: a counted loop of at most `MAX_XFER_CAPS` steps. `CapListFull` when the list is longer than `MAX_XFER_CAPS` (never the case after `check_xfer`).
    pub fn from_slice(caps: &[SealedCap]) -> Result<CapList, CapListFull> {
        #[cfg(not(feature = "plant_f29_caplist_truncates"))]
        if caps.len() > MAX_XFER_CAPS {
            return Err(CapListFull);
        }
        let mut l = CapList::EMPTY;
        let mut i = 0;
        while i < MAX_XFER_CAPS {
            let Some(c) = caps.get(i) else { break };
            l.push(*c)?;
            i += 1;
        }
        Ok(l)
    }
}

impl Default for CapList {
    fn default() -> Self {
        Self::EMPTY
    }
}

impl core::ops::Deref for CapList {
    type Target = [SealedCap];
    fn deref(&self) -> &[SealedCap] {
        self.as_slice()
    }
}

impl PartialEq<alloc::vec::Vec<SealedCap>> for CapList {
    fn eq(&self, other: &alloc::vec::Vec<SealedCap>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<const N: usize> PartialEq<[SealedCap; N]> for CapList {
    fn eq(&self, other: &[SealedCap; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

/// The compile-time check behind `From<[SealedCap; N]>`: an array longer than the per-message limit does not compile.
struct FitsCapList<const N: usize>;
impl<const N: usize> FitsCapList<N> {
    const OK: () = assert!(N <= MAX_XFER_CAPS, "a capability list holds at most MAX_XFER_CAPS");
}

impl<const N: usize> From<[SealedCap; N]> for CapList {
    fn from(caps: [SealedCap; N]) -> CapList {
        let () = FitsCapList::<N>::OK;
        let mut l = CapList::EMPTY;
        // by reference: consuming the array would put a drop of its iterator in the object, and the census reads that as a destructor that may panic
        for c in caps.iter() {
            let _ = l.push(*c);
        }
        l
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Rich {
    Msg { from: u64, msg: u64, caps: CapList, xfer: XferList, badge: u64 },
    Call { from: u64, msg: u64, reply: u64, caps: CapList, xfer: XferList, badge: u64 },
}

impl Rich {
    pub(crate) fn word(&self) -> u64 {
        match self {
            Rich::Msg { msg, .. } | Rich::Call { msg, .. } => *msg,
        }
    }
    pub(crate) fn origin(&self) -> u64 {
        match self {
            Rich::Msg { from, .. } | Rich::Call { from, .. } => *from,
        }
    }
    pub(crate) fn reply_id(&self) -> Option<u64> {
        match self {
            Rich::Call { reply, .. } => Some(*reply),
            Rich::Msg { .. } => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum CallState {
    #[default]
    Idle,
    /// Blocked until the reply slot with this id is answered or dies.
    Waiting(u64),
    /// Answered (or aborted); the result waits for the caller to collect it.
    Done(CallResult),
}

/// Per-task IPC-extension state.
#[derive(Clone, Debug, Default)]
pub(crate) struct TaskX {
    call: CallState,
    /// The notification this task is BOUND to (at most one; a notification is bound to at most one task).
    bound: Option<u64>,
    /// The notification this task is blocked waiting on. Exactly when this is set, the task is linked into that notification's waiter queue (F6/F7-g).
    waiting_notif: Option<u64>,
    /// F6/F7-g: the waiter-queue links of the notification named by `waiting_notif`: the task before / after this one, stored plus one (0 at the head / tail), as in the
    /// notification's frame. Plain words, not `Option`s: the task row is charged to every task object (`TASK_OBJECT_FRAMES`), and two tags would cost it 16 bytes more.
    nq_prev: u64,
    nq_next: u64,
    /// The capability transfer list of the message this task's last `receive` took (F29: it was a global `BTreeMap` keyed by task, whose insert and remove the analyser cannot cost; a
    /// per-task field is bounded by the task table and dies with the task). Cleared by the next receive and by `gate_install_received`.
    last_xfer: XferList,
    /// The task registered to handle this task's faults.
    pub(crate) fault_handler: Option<u64>,
    /// F10: the task that receives this task's TIMEOUT faults (seL4 `TCB_SetTimeoutEndpoint`). `None`: an exhausted budget only throttles the task.
    pub(crate) timeout_handler: Option<u64>,
    /// Maximum controlled priority: the highest priority or MCP this task may confer on a task it holds a capability for. Default 0.
    pub(crate) mcp: u8,
    /// Set by [`Kernel::move_task_partition_sealed`]: the partition the scheduler dispatches this task in, instead of its home one.
    pub(crate) sched_partition: Option<u64>,
    /// The fault this task is suspended by (it is not dispatched while this is set).
    fault: Option<Fault>,
    /// The word a handler's reply resumed this task with, until collected.
    resume: Option<u64>,
    /// How many times a supervisor restarted this task.
    restarts: u64,
    /// TCB suspension (B5): `Some((was_runnable, was_held))` while suspended by [`Kernel::tcb_suspend`]; a suspended task is not dispatched and no wake reaches it.
    pub(crate) suspended: Option<(bool, bool)>,
    /// The saved register context (B5), written and read only while the task is suspended; `None` until first written.
    pub(crate) ctx: Option<[u64; 18]>,
    /// F8: the virtual address of this task's IPC buffer (`0` = none bound), set by `tcb_set_ipc_buffer`. A plain word, not an `Option`: the task row is charged to every task object. It is only ever READ through `ipc_buffer_of`, which re-checks that the page is still mapped.
    pub(crate) ipc_buffer: u64,
    /// Word messages this task sent that are still queued at a receiver, plus bounces of them it has not read: at most [`crate::MAX_OUTSTANDING_SENDS`], so the bounces that
    /// come back always fit in the inbox the task object was charged for.
    pub(crate) outstanding: u32,
    /// **REPLY-SLOT-ON-TASK-1:** the ONE reply slot of this task as a CALLER (an outstanding call or an unanswered fault report). A task has at most one (a call needs an idle caller, a fault a task
    /// that is not held), so the slot is a fixed-size field of the task row, charged with the task object, and the reply table is never longer than the task table BY CONSTRUCTION.
    pub(crate) reply: Option<ReplySlot>,
    /// **REPLIES-LINK-1:** the replies this task OWES as a receiver: head and tail caller ids of its owed list (0 = none) and its length (see `taskxcall.rs`, words 36 and 37).
    pub(crate) owed_head: u32,
    pub(crate) owed_tail: u32,
    pub(crate) owed_count: u32,
    /// **IPC-GATE-STATE-1:** the four per-task facts of the gate that were `KernelX` maps keyed by task id (see `taskxgate.rs`; a framed task keeps them in its own sealed piece, this heap row
    /// serves a boot task made before the seal): the one-shot reply capability the task last received a call with, ...
    pub(crate) gate_reply: Option<SealedCap>,
    /// ... the capabilities a reply carries to this task (a caller blocked in `call`), held until the gate resumes it, ...
    pub(crate) reply_xfer: XferList,
    /// ... where its gate call asked the reply's capabilities to land (CNode pointer, first slot, depth), ...
    pub(crate) call_recv: Option<(u64, usize, u8)>,
    /// ... and the gate wait: `Some(None)` blocked, `Some(Some(w))` a signal handed it the word `w`.
    pub(crate) gate_wait: Option<Option<u64>>,
    /// **FILE-GRANTS-STATE-1:** the file capabilities the trusted bootstrap installed for this task (`FsBinding.grants` was a kernel map keyed by (task, file); see `taskxgrants.rs`).
    #[cfg_attr(not(test), allow(dead_code))] // HEAPROW-INBOX unit 6: the monolithic `TaskX` is the TESTS' reference shape now (no heap row holds one); the pieces are what the kernel keeps
    pub(crate) grants: TaskXGrants,
}

/// **THE ONE DEFINITION of "held by a call, a notification wait or a fault"**, on the three facts it is made of, so the heap row (`TaskX::held_by_other`) and a framed row
/// (`tasktable::Task::held_by_other`, which reads the facts out of the two sealed pieces) cannot drift apart.
pub(crate) fn held_by_other_of(waiting_call: bool, waiting_notif: bool, fault: bool) -> bool {
    waiting_call || waiting_notif || fault
}

/// **THE ONE DEFINITION of "held"** (`held_by_other`, or suspended by a TCB call), shared the same way.
pub(crate) fn is_held_of(by_other: bool, suspended: bool) -> bool {
    #[cfg(feature = "plant_tcb_wakesuspended")]
    {
        let _ = suspended;
        return by_other; // the plant: a wake reaches a suspended task
    }
    #[cfg(not(feature = "plant_tcb_wakesuspended"))]
    {
        by_other || suspended
    }
}

/// What [`Kernel::reply_update`] changes in a reply slot. A plain value, not a closure (census R1: a closure the update does not call is DROPPED, and a closure's drop is a site the
/// kernel-math census cannot prove panic-free; a plain enum has nothing to drop).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ReplyEdit {
    /// The call's scheduling context was donated under this sequence number.
    Donated(u32),
    /// The fault the slot answers has been reported to its handler.
    Reported,
    /// The report was taken back (F27A-NEXT unit A `unreceive`: the receive that marked it read is undone).
    Unreported,
}

/// One outstanding call: who is blocked on it, who may answer it, and whether the answer may carry capabilities.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ReplySlot {
    /// The reply id is `(seq << 32) | caller`: it names its slot's task without a table, and a stale id (an earlier call by the same caller) never matches `seq`. Both halves are `u32` so the slot stays 24 bytes
    /// (the donation record `donated` also lives in that padding: `tests/mcs_donation.rs` measures it).
    caller32: u32,
    seq: u32,
    receiver: u64,
    grant: bool,
    /// A fault report rather than a call: the answer resumes the suspended task instead of completing a call.
    fault: bool,
    /// For a fault: the handler has read the report. An UNREAD fault report lives here, in the faulting task's own slot, NOT in the handler's inbox, so nobody can fill the
    /// handler's inbox to make another task's fault fail (seL4 blocks the faulting thread until the handler receives; here it stays suspended).
    reported: bool,
    /// F10 MCS 2/n: the sequence number (`Kernel::sc_id`) of the scheduling context the caller donated to the receiver for as long as it serves this call, `0` when none. It goes
    /// back to the caller when the call is answered or aborted. A `u32`, not an `Option<u64>`: it fits in the padding the slot already has, so the slot does not grow and a task
    /// object (which is charged `size_of::<ReplySlot>()` among its bytes, rounded up to frames) does not cost another frame.
    donated: u32,
    /// **REPLIES-LINK-1:** the slots of the SAME RECEIVER before and after this one in the receiver's owed list (oldest first = ascending reply id), as caller task ids; 0 = none (task ids start at 1). With
    /// them a reply that completes in any order unlinks in O(1), and a receiver that dies walks only its own slots. They live in the call piece's sealed tail (`taskxcall.rs`, word 35).
    prev: u32,
    next: u32,
    /// **RETIRE-QUEUE-1:** this FAULT report's handler died, so nobody can answer it and its caller is queued for retirement: the slot sits in the kernel's DOOMED list (the same doubly linked
    /// links, the list owner is 0, not a task) until `doomed_retire_step` retires the caller. Never set on a call slot; only on a slot whose caller is held by the fault.
    doomed: bool,
}

impl ReplySlot {
    /// TEST HOOK: a reply slot with the given identity words (the frame-layout tests store one).
    #[cfg(test)]
    pub(crate) fn for_test(caller32: u32, seq: u32, receiver: u64, donated: u32) -> ReplySlot {
        ReplySlot { caller32, seq, receiver, grant: true, fault: false, reported: true, donated, prev: 0, next: 0, doomed: false }
    }

    /// The caller: the task whose row holds this slot.
    pub(crate) fn caller(&self) -> u64 {
        u64::from(self.caller32)
    }
    /// The reply id of this slot.
    pub(crate) fn id(&self) -> u64 {
        (u64::from(self.seq) << 32) | u64::from(self.caller32)
    }
}

/// The base of the PLAIN-DEVICE object ids (a boot device that is not an interrupt line and not an authority object: a port, an MMIO address, a device number). Its own range, disjoint from
/// every other (`tests/object_ranges.rs`): a device capability used to be minted as the interrupt LINE of the same number, so the i8042 data port (0x60) carried WRITE authority over line 96.
pub const DEVICE_ID_BASE: u64 = (1 << 57) | (1 << 53);
/// Plain device ids the range can name: `0..DEVICE_ID_LIMIT`.
pub const DEVICE_ID_LIMIT: u64 = 1 << 32;

/// THE ONE FUNCTION that maps a plain device id to its object id: `None` for an id outside `0..DEVICE_ID_LIMIT`.
pub fn device_object(id: u64) -> Option<u64> {
    if id < DEVICE_ID_LIMIT {
        Some(DEVICE_ID_BASE | id)
    } else {
        None
    }
}

impl Kernel {
    /// A capability for plain device `id` (kind Device, object = [`device_object`]`(id)`): it names a device, never an interrupt line, so `bind_irq` / handler calls refuse it. An id outside the
    /// range gets a capability with no rights.
    pub(crate) fn sealed_device_cap(&self, id: u64, rights: Rights) -> SealedCap {
        match device_object(id) {
            Some(object) => self.cap_authority.mint(ObjKind::Device, object, rights),
            None => self.cap_authority.mint(ObjKind::Device, id, Rights::from_bits_truncate(0)),
        }
    }
}

/// The base of the interrupt-line object ids: a legacy IRQ capability names line `n` as `IRQ_LINE_BASE | n`. Its own range, inside the kernel's (>= `KERNEL_OBJECT_FLOOR`) and
/// disjoint from every other (`tests/object_ranges.rs`).
pub const IRQ_LINE_BASE: u64 = (1 << 57) | (1 << 55);
/// Interrupt lines the legacy path can name: `0..IRQ_LINE_LIMIT` (the line is the low 32 bits of the id).
pub const IRQ_LINE_LIMIT: u64 = 1 << 32;

/// THE ONE FUNCTION that maps an interrupt line to its object id: `None` for a line outside `0..IRQ_LINE_LIMIT`.
pub fn irq_line_object(line: u64) -> Option<u64> {
    if line < IRQ_LINE_LIMIT {
        Some(IRQ_LINE_BASE | line)
    } else {
        None
    }
}

/// THE ONE FUNCTION that maps an object id back to its interrupt line: `None` for an id outside the interrupt-line range.
pub fn irq_object_line(object: u64) -> Option<u64> {
    if object & !(IRQ_LINE_LIMIT - 1) == IRQ_LINE_BASE {
        Some(object & (IRQ_LINE_LIMIT - 1))
    } else {
        None
    }
}

/// The line a capability names, if its object is in the interrupt-line range.
fn irq_cap_line(cap: &SealedCap) -> Option<u64> {
    irq_object_line(cap.object())
}

/// The badged endpoints: `(target task, badge)` per object, each record in the frame the object was charged (HEAP-1 unit 3, `pairrec.rs`); only the index and the guards are in the table.
pub(crate) type BadgedMap = ChainStore<BadgedRec, MAX_BADGED_ENDPOINTS, PAIR_D, PAIR_BLOCK_WORDS>;

/// The signal slots: `(notification, badge)` per object, each record in the frame the object was charged (HEAP-1 unit 3b, `pairrec.rs`).
pub(crate) type SignalMap = ChainStore<SignalRec, MAX_SIGNAL_SLOTS, PAIR_D, PAIR_BLOCK_WORDS>;

/// Kernel-wide IPC-extension tables.
pub(crate) struct KernelX {
    last_reply: u64,
    /// REPLIES-LINK-1 measurement: how many `retire_task` calls are nested right now, and the deepest nesting seen (a stranded fault-report caller is retired from inside the owed step of the task whose death stranded it).
    retire_depth: u32,
    retire_depth_max: u32,
    /// RETIRE-QUEUE-1: the DOOMED list (the owed-list pattern with owner 0): fault-report callers whose handler died, queued for retirement, oldest first. Head, tail, count (caller ids, 0 = none) are
    /// these small scalars; the links are the slots' own `prev`/`next`.
    doomed_head: u32,
    doomed_tail: u32,
    doomed_count: u32,
    /// A drain of the doomed list is running on the stack (a retirement from inside it only queues, never drains again: recursion depth stays 1).
    draining: bool,
    /// How many doomed callers one `retire_task` drain retires before it leaves the rest queued (the step's fuel; `MAX_TASKS` = finish the whole queue).
    drain_fuel: usize,
    /// Notification id -> the MODEL address of the frame its state lives in (F6/F7-g). The state itself is never here.
    notifs: crate::bidx::BoundedIdx<u64>,
    last_notif: u64,
    /// Signal slots: signal-capability object -> (notification, badge). The badge is fixed when the capability is minted. The record is IN THE OBJECT'S OWN FRAME (HEAP-1 unit 3b): a
    /// retyped slot's charged frame, or (before the seal) one allocator frame the entry owns and gives back when it goes.
    signals: SignalMap,
    last_signal: u64,
    /// IRQ line -> the signal capability its interrupt raises. FIXED CAPACITY (F29): at most [`crate::limits::MAX_IRQ_BINDINGS`] lines, an inline-array sorted map that never allocates;
    /// boxed ONCE when the kernel is built (not in a kernel entry) so the 16 x 72 B table does not enlarge the boot-stack frame of `Kernel::build` (the struct comment above).
    pub(crate) irqs: Box<synthyrion_btab::BTab<u64, SealedCap, { crate::limits::MAX_IRQ_BINDINGS }>>,
    /// F18: the IRQControl / IRQHandler tables.
    pub(crate) irqctl: crate::irqctl::IrqCtl,
    /// Badged endpoints: badged-endpoint object -> (target task, badge). Fixed when the capability is minted. The record is IN THE OBJECT'S OWN FRAME (HEAP-1 unit 3): a retyped endpoint's
    /// charged frame, or (before the seal, the heap creator has no region) one allocator frame the entry owns and gives back when it goes.
    badged: BadgedMap,
    last_badged: u64,
    // (retired 2026-11-21, IPC-GATE-STATE-1: `gate_reply`, `reply_xfer`, `call_recv` and `gate_wait`, four task-id maps, are gone. They are fields of the task's own sealed piece `taskxgate.rs` (frame piece 4),
    // or of its `TaskX` for a boot task homed on the heap, and leave with the task.)
    /// F14: how many fast-path calls took the straight-line path, and how many were handed back to the slow path (the MEASUREMENT of how often the fast path applies).
    fast_taken: u64,
    fast_fell_back: u64,
    /// F14 (arch level): when set, the GATE's call and reply take the slow path always (the specification), so a test can run two identical kernels, one per route. Default `false`: the gate takes the fast route.
    gate_force_slow: bool,
    /// F10 timeout faults: the task the LAST dispatch drove out of budget while it has a timeout handler (one dispatch charges one task, so one slot is enough). The next
    /// scheduling decision delivers its timeout fault before it picks.
    timeout_due: Option<u64>,
}

impl KernelX {
    /// The tables of a kernel over `frames` arena frames: the notification index gets its structural capacity now (reserved once, never grown). Out of line, as `default` is.
    #[inline(never)]
    pub(crate) fn sized(frames: usize) -> Self {
        let mut x = KernelX::default();
        // the default index is EMPTY (no allocation behind it), so it is moved out and forgotten: an assignment would run its destructor, a census BLOCKED row (R1: a destructor may panic)
        core::mem::forget(core::mem::replace(&mut x.notifs, crate::bidx::BoundedIdx::with_capacity(crate::bidx::notif_capacity(frames), 0)));
        x
    }
}

impl Default for KernelX {
    /// Out of line on purpose: `Kernel::build` writes the whole kernel in place and its frame is gated (`tests/stack_frames.rs`, `tests/boot_stack_depth.rs`); a derived `Default` is inlined into it
    /// with its temporaries (measured: `Kernel::build` 5,064 B -> 14,536 B when two more tables joined this struct, +9.5 KB on every boot image, the same mechanism F18 hit with `IrqCtl`).
    #[inline(never)]
    fn default() -> Self {
        KernelX {
            last_reply: 0,
            retire_depth: 0,
            retire_depth_max: 0,
            doomed_head: 0,
            doomed_tail: 0,
            doomed_count: 0,
            draining: false,
            drain_fuel: crate::limits::MAX_TASKS,
            notifs: crate::bidx::BoundedIdx::default(),
            last_notif: 0,
            signals: SignalMap::new(),
            last_signal: 0,
            irqs: Box::new(synthyrion_btab::BTab::new()),
            badged: BadgedMap::new(),
            last_badged: 0,
            fast_taken: 0,
            fast_fell_back: 0,
            gate_force_slow: false,
            timeout_due: None,
            irqctl: crate::irqctl::IrqCtl::default(),
        }
    }
}

/// **A notification object's state lives in ITS OWN FRAME** (F6/F7-g, `objmem.rs`), four words as seL4's `notification_t`: the badge word signals OR into, the bound task, and the
/// head and tail of the queue of tasks blocked waiting on it (oldest first). The queue is LINKED THROUGH THE WAITING TASKS (`TaskX::nq_prev` / `nq_next`), as seL4 links its TCBs, so
/// its length costs the notification nothing and the kernel heap holds only the `notifs` index entry (notification id -> its frame). A task id is stored plus one: 0 is "none".
const NW_WORD: u64 = 0;
const NW_BOUND: u64 = 8;
const NW_HEAD: u64 = 16;
const NW_TAIL: u64 = 24;
/// The words a notification occupies at the start of its frame (scrubbed when it is made and when it is destroyed), by their byte offsets.
const NTFN_WORDS: [u64; crate::objmem::NTFN_WORD_COUNT] = [NW_WORD, NW_BOUND, NW_HEAD, NW_TAIL];

/// A task id as stored in a notification word: plus one, so 0 means none. `None` for the one id that cannot be stored (refused by the caller).
fn enc_task(t: u64) -> Option<u64> {
    t.checked_add(1)
}

/// The task a notification word names (0 = none).
fn dec_task(v: u64) -> Option<u64> {
    v.checked_sub(1)
}

impl Kernel {
    /// The gate state of a task as a value (a task that does not exist holds none).
    pub(crate) fn gate_of(&self, who: u64) -> TaskXGate {
        match self.tasks.get(&who) {
            Some(t) => t.ipc_gate(&self.spaces.obj_ram),
            None => TaskXGate::IDLE,
        }
    }

    /// **FILE-GRANTS-STATE-1:** the capability the trusted bootstrap installed for `task` over `file`, if any (a task that does not exist holds none).
    #[cfg(any(test, feature = "file-host"))]
    pub(crate) fn file_grant_of(&self, task: u64, file: u64) -> Option<SealedCap> {
        match self.tasks.get(&task) {
            Some(t) => t.ipc_grants(&self.spaces.obj_ram).find(file),
            None => None,
        }
    }

    /// **FILE-GRANTS-STATE-1:** record `cap` as `task`'s grant over `file`: replaces the grant it holds over that file, else takes a free slot; `false` (nothing changed) for a task that does
    /// not exist and when all [`taskxgrants::MAX_FILE_GRANTS`] slots hold other files. PLANT (feature `plant_file_grants_heap`): every install leaks a 64 B heap block, as a heap map keyed by
    /// (task, file) would hold a node.
    #[cfg(any(test, feature = "file-host"))]
    pub(crate) fn file_grant_put(&mut self, task: u64, file: u64, cap: SealedCap) -> bool {
        #[cfg(feature = "plant_file_grants_heap")]
        core::hint::black_box(Box::leak(Box::new([0u8; 64])));
        match self.tasks.get_mut(&task) {
            Some(t) => t.update_grants(&mut self.spaces.obj_ram, |g| g.insert(file, cap)),
            None => false,
        }
    }

    /// TEST-ONLY generic form of [`gate_upd!`] (the production code expands the macro at each call site: a generic wrapper around the closure-taking `Task::update_gate` is a call the WCET analyser
    /// cannot name, and the sites are monomorphic like every other `update_call` / `update_core` use).
    #[cfg(test)]
    pub(crate) fn gate_update<R>(&mut self, who: u64, f: impl FnOnce(&mut TaskXGate) -> R) -> Option<R> {
        let t = self.tasks.get_mut(&who)?;
        Some(t.update_gate(&mut self.spaces.obj_ram, f))
    }

    /// The reply slot of a task (DISPATCH-1 2b): is a reply capability waiting in it?
    pub(crate) fn gate_reply_pending(&self, who: u64) -> bool {
        self.gate_of(self.gate_reply_key(who)).gate_reply.is_some()
    }

    /// Store `cap` as `who`'s pending reply capability.
    pub(crate) fn gate_reply_put(&mut self, who: u64, cap: SealedCap) {
        let key = self.gate_reply_key(who);
        let _ = gate_upd!(self, key, |g| g.gate_reply = Some(cap));
    }

    /// Take `who`'s pending reply capability, if any.
    pub(crate) fn gate_reply_take(&mut self, who: u64) -> Option<SealedCap> {
        let key = self.gate_reply_key(who);
        gate_upd!(self, key, |g| g.gate_reply.take()).flatten()
    }

    /// The task whose reply slot a task's pending reply capability is kept in. PLANT `plant_gate_reply_shared`: one slot for EVERY task (the oldest one's), so a task that never received can answer
    /// another's call.
    fn gate_reply_key(&self, who: u64) -> u64 {
        if cfg!(feature = "plant_gate_reply_shared") {
            self.tasks.keys().next().copied().unwrap_or(who)
        } else {
            who
        }
    }

    /// The ONE capability check every IPC-extension entry makes first: it verifies under this kernel's authority (authentic, unrevoked)
    /// and has the expected kind and rights. Object matching is the caller's business.
    pub(crate) fn cap_ok(&self, cap: &SealedCap, kind: ObjKind, need: Rights) -> bool {
        self.cap_verify(cap) && cap.kind() == kind && cap.allows(need)
    }

    /// Checks shared by call, send-with-capabilities and reply: the carried capabilities fit, each verifies, and (when there are any)
    /// `grant` -- the sender's GRANT right on the endpoint it used -- is held. `Denied` for authority, `Invalid` for shape.
    fn check_xfer(&self, grant: bool, caps: &[SealedCap]) -> Result<(), SysResult> {
        if caps.is_empty() {
            return Ok(());
        }
        if caps.len() > MAX_XFER_CAPS {
            return Err(SysResult::Invalid);
        }
        if !grant {
            return Err(SysResult::Denied);
        }
        // F29: a COUNTED loop over at most MAX_XFER_CAPS capabilities (the length was refused above), not an iterator adaptor, so the analyser can bound it.
        let mut i = 0usize;
        while i < caps.len() {
            let Some(c) = caps.get(i) else { return Err(SysResult::Invalid) }; // `get`, not `caps[i]`: no bounds-check assert for the census to block on
            if !self.cap_verify(c) {
                return Err(SysResult::Denied);
            }
            i += 1;
        }
        Ok(())
    }

    /// Wake `id` out of a held state (a reply, an abort): the caller has already set the new state; make the task runnable and queue it.
    pub(crate) fn wake_task(&mut self, id: u64) {
        self.set_runnable(id);
        if self.tasks.contains_key(&id) && !self.run_queue.contains(&id) {
            self.run_queue_enqueue(id);
        }
    }

    /// **The call edges priority inheritance follows (F10 PI):** `(caller, receiver)` for every outstanding CALL whose caller is still blocked in it (queued at the receiver
    /// or being served). A fault report is not a call (the faulting task inherits nothing to its handler, as in seL4 MCS); an answered or aborted call has no slot.
    pub(crate) fn call_edges(&self) -> Vec<(u64, u64)> {
        let mut edges: Vec<(u64, u64, u64)> = self
            .replies_iter()
            .filter(|s| !s.fault && self.tasks.get(&s.caller()).is_some_and(|t| t.ipc_call(&self.spaces.obj_ram).call == CallState::Waiting(s.id())))
            .map(|s| (s.id(), s.caller(), s.receiver))
            .collect();
        edges.sort_unstable(); // ascending reply id, as the id-keyed table iterated
        edges.into_iter().map(|(_, c, r)| (c, r)).collect()
    }

    /// **F29 S2: the ONE call edge out of task `id`**, read from its own row with no collection built: the receiver of the call it is blocked in, or `None` when it is blocked in no call.
    /// The same edge `call_edges` lists (a slot that is not a fault report and whose caller's call state is `Waiting` on that very slot id), by construction: a task holds at most one slot,
    /// in its own row (`ipc_invariants`), so the edge OUT of a task is the slot in ITS row; `s.caller() == id` makes a slot misplaced in another row yield no edge here (the plant
    /// `plant_reply_wrong_row` is convicted by `ipc_invariants`, not by this read).
    pub(crate) fn pi_next(&self, id: u64) -> Option<u64> {
        let x = self.tasks.get(&id)?.ipc_call(&self.spaces.obj_ram);
        match x.reply {
            Some(s) if !s.fault && s.caller() == id && matches!(x.call, CallState::Waiting(w) if w == s.id()) => Some(s.receiver),
            _ => None,
        }
    }

    /// **REPLY-SLOT-ON-TASK-1.** The caller a reply id names: its low 32 bits.
    fn reply_caller(id: u64) -> u64 {
        id & 0xFFFF_FFFF
    }

    /// The slot a reply id names, if the caller's row still holds exactly that call (a stale id of an earlier call by the same caller does not match).
    pub(crate) fn reply_get(&self, id: &u64) -> Option<ReplySlot> {
        self.tasks.get(&Self::reply_caller(*id)).and_then(|t| t.ipc_call(&self.spaces.obj_ram).reply).filter(|s| s.id() == *id)
    }

    /// Change the slot a reply id names: one update of its caller's call piece. `false` when the id names no slot.
    pub(crate) fn reply_update(&mut self, id: &u64, e: ReplyEdit) -> bool {
        match self.tasks.get_mut(&Self::reply_caller(*id)) {
            Some(t) => t.update_call(&mut self.spaces.obj_ram, |p| match p.reply.as_mut() {
                Some(s) if s.id() == *id => {
                    match e {
                        ReplyEdit::Donated(seq) => s.donated = seq,
                        ReplyEdit::Reported => s.reported = true,
                        ReplyEdit::Unreported => s.reported = false,
                    }
                    true
                }
                _ => false,
            }),
            None => false,
        }
    }

    /// Record `slot` in its caller's row. `false` (nothing recorded) when the caller is gone or already holds a slot: a task has at most one.
    pub(crate) fn reply_insert(&mut self, id: u64, receiver: u64, grant: bool, fault: bool, reported: bool) -> bool {
        let (Ok(caller32), Ok(seq)) = (u32::try_from(id & 0xFFFF_FFFF), u32::try_from(id >> 32)) else { return false };
        let slot = ReplySlot { caller32, seq, receiver, grant, fault, reported, donated: 0, prev: 0, next: 0, doomed: false };
        // PLANT `plant_reply_wrong_row`: the slot is recorded in the RECEIVER's row -- a task row then holds a slot of another caller and `ipc_invariants` (tests/replies.rs) must convict it
        let row = if cfg!(feature = "plant_reply_wrong_row") { receiver } else { slot.caller() };
        let stored = match self.tasks.get_mut(&row) {
            Some(t) if t.ipc_call(&self.spaces.obj_ram).reply.is_none() => {
                t.update_call(&mut self.spaces.obj_ram, |p| p.reply = Some(slot));
                true
            }
            _ => false,
        };
        if stored && row == slot.caller() {
            self.owed_link(receiver, caller32); // REPLIES-LINK-1: the new slot is the receiver's NEWEST owed reply: the tail of its list (ascending reply id from the head)
        }
        stored
    }

    /// Take the slot a reply id names out of its caller's row.
    pub(crate) fn reply_remove(&mut self, id: &u64) -> Option<ReplySlot> {
        let t = self.tasks.get_mut(&Self::reply_caller(*id))?;
        let taken = if t.ipc_call(&self.spaces.obj_ram).reply.as_ref().is_some_and(|s| s.id() == *id) {
            t.update_call(&mut self.spaces.obj_ram, |p| p.reply.take())
        } else {
            None
        };
        if let Some(s) = &taken {
            #[cfg(not(feature = "plant_reply_unlink_missed"))]
            self.owed_unlink(s); // REPLIES-LINK-1: O(1) whatever order the replies complete in (PLANT `plant_reply_unlink_missed`: the slot leaves its caller's row but stays in the receiver's list)
            #[cfg(feature = "plant_reply_unlink_missed")]
            let _ = s;
        }
        taken
    }

    /// **REPLIES-LINK-1:** the replies `task` OWES as a receiver: `(head, tail, count)` of its doubly linked owed list (caller ids, 0 = none), read from its call piece. `None` for an unknown task.
    pub(crate) fn owed_of(&self, task: u64) -> Option<(u32, u32, u32)> {
        if task == 0 {
            return Some((self.x.doomed_head, self.x.doomed_tail, self.x.doomed_count)); // owner 0 = the doomed list (task ids start at 1)
        }
        let c = self.tasks.get(&task)?.ipc_call(&self.spaces.obj_ram);
        Some((c.owed_head, c.owed_tail, c.owed_count))
    }

    fn owed_set(&mut self, task: u64, head: u32, tail: u32, count: u32) {
        if task == 0 {
            self.x.doomed_head = head;
            self.x.doomed_tail = tail;
            self.x.doomed_count = count;
            return;
        }
        if let Some(t) = self.tasks.get_mut(&task) {
            t.update_call(&mut self.spaces.obj_ram, |p| {
                p.owed_head = head;
                p.owed_tail = tail;
                p.owed_count = count;
            });
        }
    }

    /// RETIRE-QUEUE-1: mark the fault slot of `caller` doomed (its links are reset by the `owed_link` that follows).
    fn slot_mark_doomed(&mut self, caller: u32) {
        if let Some(t) = self.tasks.get_mut(&u64::from(caller)) {
            t.update_call(&mut self.spaces.obj_ram, |p| {
                if let Some(s) = p.reply.as_mut() {
                    s.doomed = true;
                }
            });
        }
    }

    /// Edit the `prev` and / or `next` link of the slot caller `caller` holds (`None` leaves a link as it is). A caller with no slot is left alone.
    fn slot_links(&mut self, caller: u32, prev: Option<u32>, next: Option<u32>) {
        if let Some(t) = self.tasks.get_mut(&u64::from(caller)) {
            t.update_call(&mut self.spaces.obj_ram, |p| {
                if let Some(s) = p.reply.as_mut() {
                    if let Some(v) = prev {
                        s.prev = v;
                    }
                    if let Some(v) = next {
                        s.next = v;
                    }
                }
            });
        }
    }

    /// Link the slot `caller` just stored at the TAIL of `receiver`'s owed list. A receiver that is gone leaves the slot unlinked (its links stay 0).
    fn owed_link(&mut self, receiver: u64, caller: u32) {
        let Some((head, tail, count)) = self.owed_of(receiver) else { return };
        if count == u32::MAX {
            return;
        }
        if tail != 0 {
            self.slot_links(tail, None, Some(caller));
        }
        self.slot_links(caller, Some(tail), Some(0));
        self.owed_set(receiver, if head == 0 { caller } else { head }, caller, count.saturating_add(1));
    }

    /// Unlink the slot `s` (already taken out of its caller's row) from its receiver's owed list in O(1): its neighbours point at each other, the head and tail move if it was one, the count drops. A slot
    /// that was never linked (the receiver was gone when it was made) changes nothing.
    fn owed_unlink(&mut self, s: &ReplySlot) {
        let (me, receiver) = (s.caller32, if s.doomed { 0 } else { s.receiver }); // a doomed slot is on the kernel's doomed list, whatever its receiver word says
        let Some((head, tail, count)) = self.owed_of(receiver) else { return };
        if head != me && tail != me && s.prev == 0 && s.next == 0 {
            return;
        }
        if s.prev != 0 {
            self.slot_links(s.prev, None, Some(s.next));
        }
        #[cfg(not(feature = "plant_reply_dangling_prev"))]
        if s.next != 0 {
            self.slot_links(s.next, Some(s.prev), None);
        }
        let new_head = if head == me { s.next } else { head };
        let new_tail = if tail == me { s.prev } else { tail };
        self.owed_set(receiver, new_head, new_tail, if new_head == 0 { 0 } else { count.saturating_sub(1) });
    }

    /// Every open reply slot (one per task at most), in task order.
    pub(crate) fn replies_iter(&self) -> alloc::vec::IntoIter<ReplySlot> {
        self.tasks.values().filter_map(|t| t.ipc_call(&self.spaces.obj_ram).reply).collect::<Vec<ReplySlot>>().into_iter()
    }

    /// Mint a fresh reply-slot id.
    /// The id packs the caller (low 32 bits) and a sequence number (bits 32..62), so the id names its slot without a table. `None` (nothing minted) when the caller does not fit 32 bits or the sequence is spent.
    fn new_reply_id(&mut self, caller: u64) -> Option<u64> {
        let seq = self.x.last_reply.checked_add(1)?;
        if seq >= (1u64 << 31) || caller > 0xFFFF_FFFF {
            return None;
        }
        self.x.last_reply = seq;
        Some((seq << 32) | caller)
    }

    /// **#8 -- send a message that carries capabilities** (sel4test IPCRIGHTS0003). Same gate as `Send` (a verified endpoint capability with
    /// WRITE), plus: carrying any capability needs GRANT on that endpoint capability, at most [`MAX_XFER_CAPS`], each carried capability
    /// must verify. With no capabilities this IS a plain `Send`. Never blocks.
    pub fn send_caps(&mut self, sender: u64, ep: &SealedCap, msg: u64, caps: &[SealedCap]) -> SysResult {
        if !self.cap_ok(ep, ObjKind::Endpoint, Rights::WRITE) {
            return SysResult::Denied;
        }
        let Some((target, badge)) = self.endpoint_target(ep.object()) else {
            return SysResult::Denied;
        };
        if !self.tasks.contains_key(&sender) || !self.tasks.contains_key(&target) {
            return SysResult::Invalid;
        }
        if let Err(e) = self.check_xfer(ep.allows(Rights::GRANT), caps) {
            return e;
        }
        let d = if caps.is_empty() && badge == 0 {
            Delivery::Msg { from: sender, msg }
        } else {
            let Ok(list) = CapList::from_slice(caps) else { return SysResult::Invalid };
            Delivery::Rich(Rich::Msg { from: sender, msg, caps: list, xfer: XferList::EMPTY, badge })
        };
        self.queue_word(sender, target, d)
    }

    /// **#1 -- CALL** (sel4test IPC0002/0003, IPC1002/1003, IPCRIGHTS0004): queue `msg` at the endpoint's task and BLOCK `caller` until it is
    /// answered. Needs a verified endpoint capability with WRITE; carrying capabilities needs GRANT on it. When the callee receives the
    /// call it is handed a one-shot reply capability, which holds GRANT exactly when `ep` did (so the answer may carry capabilities only
    /// when the call could). Returns `Ok(0)` with the caller blocked; its outcome is read with [`Kernel::take_call_result`]. `Invalid` for
    /// an unknown caller or callee, a call to oneself (it could never be answered), or a caller that is already blocked or holds an
    /// uncollected result. Any refusal leaves nothing queued and nobody blocked.
    pub fn call(&mut self, caller: u64, ep: &SealedCap, msg: u64, caps: &[SealedCap]) -> SysResult {
        if !self.cap_ok(ep, ObjKind::Endpoint, Rights::WRITE) {
            return SysResult::Denied;
        }
        let Some((target, badge)) = self.endpoint_target(ep.object()) else {
            return SysResult::Denied;
        };
        self.call_to(caller, target, badge, ep.allows(Rights::GRANT), msg, caps, XferList::EMPTY, false)
    }

    /// The body of a call, once the endpoint's target, badge and GRANT are known (from a sealed capability or from a slot). `fast` asks for the F14 STRAIGHT-LINE route: a word message (no
    /// capabilities, none carried by pointer) to a receiver whose inbox is EMPTY skips the transfer checks (nothing to check) and the room scan (an empty inbox has room by definition); every other
    /// request, and every refusal, is this same function with `fast` ignored, so the slow path stays the specification and produces every refusal. `fast_taken` / `fast_fell_back` count the
    /// requests that asked.
    #[allow(clippy::too_many_arguments)] // the body of one operation: its endpoint's target, badge and GRANT, the message, what it carries and which route
    fn call_to(&mut self, caller: u64, target: u64, badge: u64, grant: bool, msg: u64, caps: &[SealedCap], xfer: XferList, fast: bool) -> SysResult {
        // A caller must be IDLE and free to run: a task held by a fault, a notification wait or a TCB suspension is not running and cannot call (it would hold a second reply slot).
        let idle = self.tasks.get(&caller).is_some_and(|t| matches!(t.ipc_call(&self.spaces.obj_ram).call, CallState::Idle) && !t.is_held(&self.spaces.obj_ram));
        let straight = fast && idle && target != caller && caps.is_empty() && xfer.is_empty() && self.tasks.get(&target).is_some_and(|t| t.inbox_is_empty(&self.spaces.obj_ram));
        if fast {
            if straight {
                self.x.fast_taken = self.x.fast_taken.saturating_add(1);
            } else {
                self.x.fast_fell_back = self.x.fast_fell_back.saturating_add(1);
            }
        }
        if !idle || target == caller || !self.tasks.contains_key(&target) {
            return SysResult::Invalid;
        }
        if !straight {
            if let Err(e) = self.check_xfer(grant, caps) {
                return e;
            }
            if !xfer.is_empty() && !grant && !cfg!(feature = "plant_xfer_no_grant_check") {
                return SysResult::Denied; // carrying a capability needs GRANT on the endpoint capability used
            }
            // A full inbox refuses the call BEFORE anything is queued or anyone is blocked.
            if !self.inbox_has_room(target) {
                self.lim.refused(crate::Limit::Inbox);
                return SysResult::WouldBlock;
            }
        }
        // REPLY-SLOT-ON-TASK-1: the slot is a field of the caller's row. A caller that is idle holds none and the id fits, so neither step fails; if one ever did, nothing has changed yet.
        // The capability list is copied into its fixed array BEFORE any state changes (`check_xfer` has already refused a longer one, so this cannot fail on the paths that carry capabilities).
        let Ok(list) = CapList::from_slice(caps) else { return SysResult::Invalid };
        let Some(id) = self.new_reply_id(caller) else { return SysResult::Invalid };
        if !self.reply_insert(id, target, grant, false, true) {
            return SysResult::Invalid;
        }
        if let Some(t) = self.tasks.get_mut(&caller) {
            t.update_call(&mut self.spaces.obj_ram, |p| p.call = CallState::Waiting(id));
            t.update_core(&mut self.spaces.obj_ram, |p| p.runnable = false);
        }
        self.deliver(target, Delivery::Rich(Rich::Call { from: caller, msg, reply: id, caps: list, xfer, badge }));
        // a server that runs on no scheduling context borrows the caller's (F10 MCS 2/n)
        self.sc_donate_pending(target);
        SysResult::Ok(0)
    }

    /// **DONATION OVER CALL (F10 MCS 2/n, seL4 MCS).** Give `server`, if it runs on no scheduling context (a passive server, or any receiver that has none), the context of the
    /// first call queued for it whose caller runs on one: the server then runs on, is charged to and is throttled by its client's budget while it serves that call, and
    /// the context returns when the call is answered or aborted. A server that already runs on a context (its own, or one donated for an earlier call) keeps it: the
    /// next queued call is served on its client's context once this one is returned.
    fn sc_donate_pending(&mut self, server: u64) {
        let Some(t) = self.tasks.get(&server) else { return };
        // F29: a counted loop over at most INBOX_SLOTS entries (`wcet_loop_bounds.tsv`), stopping at the first donatable call; not an iterator adaptor, so the analyser can bound it.
        let len = t.inbox_len(&self.spaces.obj_ram);
        let (mut pick, mut i) = (None, 0usize);
        while i < len && pick.is_none() {
            if let Some(Delivery::Rich(Rich::Call { from, reply, .. })) = t.inbox_get(&self.spaces.obj_ram, i) {
                if self.reply_get(&reply).is_some_and(|s| s.donated == 0 && !s.fault) && self.sc_runs_on(from) {
                    pick = Some((reply, from));
                }
            }
            i += 1;
        }
        let Some((r, caller)) = pick else { return };
        if let Some(seq) = self.sc_donate(caller, server) {
            self.reply_update(&r, ReplyEdit::Donated(seq));
        }
    }

    /// **CALL by pointer** (seL4 `Call` on a capability in the caller's CSpace): the capability `(cptr, depth)` names in `caller`'s own CSpace must be an
    /// ENDPOINT capability with WRITE; the call carries ITS badge, and capabilities may be carried only if it has GRANT. A pointer that does not resolve, an empty
    /// slot or a capability of another kind is `Denied`: the caller named nothing it holds.
    pub fn cs_call(&mut self, caller: u64, cptr: u64, depth: u8, msg: u64, caps: &[SealedCap]) -> SysResult {
        match self.cs_cap(caller, cptr, depth) {
            Ok((ObjKind::Endpoint, target, rights, badge)) if rights.contains(Rights::WRITE) => self.call_to(caller, target, badge, rights.contains(Rights::GRANT), msg, caps, XferList::EMPTY, false),
            _ => SysResult::Denied,
        }
    }

    /// **CALL by pointer, carrying capabilities named by pointer** (DISPATCH-1): as [`Kernel::cs_call`], plus `xfer_cptrs` (at the same depth), each a non-empty slot of the caller's own CSpace;
    /// carrying any needs GRANT on the endpoint capability. `Err` is the lookup error of a carried pointer (nothing queued, nobody blocked).
    pub fn cs_call_xfer(&mut self, caller: u64, cptr: u64, depth: u8, msg: u64, xfer_cptrs: &[u64]) -> Result<SysResult, CsError> {
        if xfer_cptrs.is_empty() {
            // F14: a word call is the gate's straight-line case (nothing carried): `cs_call_fast` takes the route when the receiver is waiting and is `cs_call` itself otherwise
            return Ok(self.cs_call_fast(caller, cptr, depth, msg));
        }
        let xfer = self.resolve_xfer(caller, xfer_cptrs, depth)?;
        Ok(match self.cs_cap(caller, cptr, depth) {
            Ok((ObjKind::Endpoint, target, rights, badge)) if rights.contains(Rights::WRITE) => self.call_to(caller, target, badge, rights.contains(Rights::GRANT), msg, &[], xfer, false),
            _ => SysResult::Denied,
        })
    }

    /// **SEND carrying capabilities, all by pointer** (DISPATCH-1, seL4 `Send` with extraCaps): a message to the endpoint `(cptr, depth)` names (WRITE; GRANT to carry anything), carrying the
    /// capabilities in `xfer_cptrs`. With none it is `cs_send`. Never blocks. `Err` is the lookup error of a carried pointer (nothing queued).
    pub fn cs_send_xfer(&mut self, sender: u64, cptr: u64, depth: u8, msg: u64, xfer_cptrs: &[u64]) -> Result<SysResult, CsError> {
        if xfer_cptrs.is_empty() {
            return Ok(self.cs_send(sender, cptr, depth, msg));
        }
        let xfer = self.resolve_xfer(sender, xfer_cptrs, depth)?;
        let (target, rights, badge) = match self.cs_cap(sender, cptr, depth) {
            Ok((ObjKind::Endpoint, target, rights, badge)) if rights.contains(Rights::WRITE) => (target, rights, badge),
            _ => return Ok(SysResult::Denied),
        };
        if !self.tasks.contains_key(&sender) || !self.tasks.contains_key(&target) {
            return Ok(SysResult::Invalid);
        }
        if !rights.contains(Rights::GRANT) && !cfg!(feature = "plant_xfer_no_grant_check") {
            return Ok(SysResult::Denied);
        }
        Ok(self.queue_word(sender, target, Delivery::Rich(Rich::Msg { from: sender, msg, caps: CapList::EMPTY, xfer, badge })))
    }

    /// DISPATCH-1: take the capabilities the message `who`'s last `receive` took carried, and install them (see [`Kernel::install_xfer`]). Returns `(sent, installed)`. `recv_cptr == 0` means the
    /// receiver named no receive CNode: nothing is installed.
    pub fn gate_install_received(&mut self, who: u64, recv_cptr: u64, depth: u8, first: usize) -> (usize, usize) {
        let (sent, installed, _) = self.gate_install_received_journaled(who, recv_cptr, depth, first);
        (sent, installed)
    }

    /// [`Kernel::gate_install_received`] that also returns the install journal (see [`Kernel::uninstall_xfer`]).
    pub(crate) fn gate_install_received_journaled(&mut self, who: u64, recv_cptr: u64, depth: u8, first: usize) -> (usize, usize, crate::cspace::InstallJournal) {
        let x = self.take_last_xfer(who);
        let sent = x.len();
        if sent == 0 || recv_cptr == 0 {
            return (sent, 0, crate::cspace::InstallJournal { cn: 0, first, mask: 0 });
        }
        let (installed, j) = self.install_xfer_journaled(who, recv_cptr, depth, first, &x);
        (sent, installed, j)
    }

    /// **REPLY carrying capabilities named by pointer in the REPLIER's CSpace** (DISPATCH-1, seL4 reply with extraCaps). As [`Kernel::reply`] with no capabilities when `xfer_cptrs` is empty. Otherwise the
    /// reply capability needs GRANT (inherited from the call's endpoint capability) or the reply is `Denied` and NOTHING is consumed (the replier may retry, the caller stays blocked). `Err` is the lookup
    /// error of a carried pointer (also nothing consumed). A reply to a fault carries nothing (the capabilities are dropped, the fault is resumed).
    pub fn cs_reply_xfer(&mut self, replier: u64, cap: &SealedCap, depth: u8, msg: u64, xfer_cptrs: &[u64]) -> Result<SysResult, CsError> {
        if xfer_cptrs.is_empty() {
            // F14: a word reply is the gate's straight-line case (nothing carried): `reply_word_fast` takes the route when the slot is eligible and is `reply` itself otherwise
            return Ok(self.reply_word_fast(replier, cap, msg));
        }
        let xfer = self.resolve_xfer(replier, xfer_cptrs, depth)?;
        let granted = cap.object() & REPLY_BASE != 0 && cap.allows(Rights::GRANT) && self.reply_get(&(cap.object() & !REPLY_BASE)).is_some_and(|s| s.grant);
        if !granted && !cfg!(feature = "plant_xfer_reply_no_grant") {
            // a refusal for want of GRANT consumes nothing; a reply that is invalid anyway keeps `reply`'s own refusal (it consumes nothing either)
            let valid = self.cap_ok(cap, ObjKind::Endpoint, Rights::WRITE) && cap.object() & REPLY_BASE != 0 && self.reply_get(&(cap.object() & !REPLY_BASE)).is_some_and(|s| s.receiver == replier);
            return Ok(if valid { SysResult::Denied } else { self.reply(replier, cap, msg, &[]) });
        }
        let caller = self.reply_get(&(cap.object() & !REPLY_BASE)).filter(|s| !s.fault).map(|s| s.caller());
        let r = self.reply(replier, cap, msg, &[]);
        if matches!(r, SysResult::Ok(_)) {
            if let Some(c) = caller {
                let _ = gate_upd!(self, c, |g| g.reply_xfer = xfer);
            }
        }
        Ok(r)
    }

    /// DISPATCH-1: the call `task` made over the gate named where a reply's capabilities should land.
    pub(crate) fn gate_set_call_recv(&mut self, task: u64, recv_cptr: u64, depth: u8, first: usize) {
        let _ = gate_upd!(self, task, |g| {
            g.call_recv = if recv_cptr == 0 { None } else { Some((recv_cptr, first, depth)) };
            g.reply_xfer = XferList::EMPTY;
        });
    }

    /// DISPATCH-1: `task` is being resumed from its call: install what the reply carried where the call named. Returns how many were installed.
    pub(crate) fn gate_install_reply(&mut self, task: u64) -> usize {
        let (x, spec) = gate_upd!(self, task, |g| (core::mem::replace(&mut g.reply_xfer, XferList::EMPTY), g.call_recv.take())).unwrap_or((XferList::EMPTY, None));
        match spec {
            Some((cptr, first, depth)) if !x.is_empty() => self.install_xfer(task, cptr, depth, first, &x),
            _ => 0,
        }
    }

    /// **SIGNAL by pointer**: the capability must be a NOTIFICATION capability with WRITE and a non-zero badge (mint one with `cs_mint`: an unbadged signal changes
    /// nothing, as for `sealed_signal_cap`); its badge is ORed into the notification. `Denied` for anything else, `Invalid` for an unknown signaller, and nothing
    /// happens to a notification that no longer exists.
    pub fn cs_signal(&mut self, caller: u64, cptr: u64, depth: u8) -> SysResult {
        match self.cs_cap(caller, cptr, depth) {
            Ok((ObjKind::Notification, n, rights, badge)) if rights.contains(Rights::WRITE) => {
                if badge == 0 || !self.x.notifs.contains_key(&n) {
                    return SysResult::Denied;
                }
                if !self.tasks.contains_key(&caller) {
                    return SysResult::Invalid;
                }
                self.raise(n, badge);
                SysResult::Ok(0)
            }
            _ => SysResult::Denied,
        }
    }

    /// **#1 -- REPLY** on the one-shot capability a [`Kernel::receive`] handed over. Needs: the capability verifies and is a reply
    /// capability (WRITE); the slot is still live (`Invalid` once used, or once the caller died); and `replier` is the task it was issued
    /// to (`Denied` for anyone else holding a copy). Carrying capabilities additionally needs GRANT on the reply capability (inherited
    /// from the call's endpoint capability). A refused reply consumes nothing, so the right replier may retry. On success the slot is
    /// consumed and the caller is woken with [`CallResult::Replied`].
    pub fn reply(&mut self, replier: u64, cap: &SealedCap, msg: u64, caps: &[SealedCap]) -> SysResult {
        if !self.cap_ok(cap, ObjKind::Endpoint, Rights::WRITE) || cap.object() & REPLY_BASE == 0 {
            return SysResult::Denied;
        }
        let id = cap.object() & !REPLY_BASE;
        let Some(slot) = self.reply_get(&id) else {
            return SysResult::Invalid;
        };
        if slot.receiver != replier {
            return SysResult::Denied;
        }
        if let Err(e) = self.check_xfer(cap.allows(Rights::GRANT) && slot.grant, caps) {
            return e;
        }
        // the answer's capabilities go into their fixed list BEFORE any state changes (`check_xfer` has refused a longer one, so this cannot fail)
        let Ok(list) = CapList::from_slice(caps) else { return SysResult::Invalid };
        self.reply_remove(&id);
        // The reply object is consumed: free its epoch slot (found by the F27a Linux guest: every answered reply used to leak one, and the bounded table, 20,808 slots, filled -- after that every
        // reply was refused). PLANT (`plant_reply_epoch_leak`): the release is skipped.
        #[cfg(not(feature = "plant_reply_epoch_leak"))]
        self.cap_authority.release_object(ObjKind::Endpoint, REPLY_BASE | id);
        if slot.donated != 0 {
            self.sc_return(Self::sc_id(slot.donated), replier, slot.caller()); // the answered caller runs on its own context again
        }
        if slot.fault {
            self.resume_faulted(slot.caller(), msg);
        } else {
            self.finish_call(slot.caller(), CallResult::Replied { msg, caps: list });
        }
        self.sc_donate_pending(replier); // the server is free of a context now: the next queued call's client lends its own
        SysResult::Ok(0)
    }

    /// **REPLY-AND-RECEIVE in one step (SEL4-EQUIV B9, seL4 `ReplyRecv`).** The server loop: answer the call held on `reply_cap`, then take
    /// the next message from its own endpoint `ep`, with nothing able to happen between the two. Exactly the pair
    /// `reply(who, reply_cap, ..)` then `receive(who, ep)`, with one stronger guarantee: if EITHER half would be refused, NEITHER happens
    /// (the receive capability is checked before the reply is made, and a refused reply never reaches the receive), so a refusal consumes
    /// no reply slot and no queued message. `Err(Denied)` for a receive capability that is not a verified READ capability over `who`'s own
    /// endpoint; the reply half's `Denied`/`Invalid` pass through as `Err`. `Ok(Received::Empty)` means the reply was made and nothing was
    /// queued. This is the semantic fast path; a hand-optimised one must be differentially equal to it (the sweep in `sel4_equiv.rs`).
    pub fn reply_recv(&mut self, who: u64, reply_cap: &SealedCap, msg: u64, caps: &[SealedCap], ep: &SealedCap) -> Result<Received, SysResult> {
        if !self.cap_ok(ep, ObjKind::Endpoint, Rights::READ) || ep.object() != who {
            return Err(SysResult::Denied);
        }
        match self.reply(who, reply_cap, msg, caps) {
            SysResult::Ok(_) => {}
            refused => return Err(refused),
        }
        self.receive(who, ep)
    }

    /// Record `result` for `caller` and wake it.
    fn finish_call(&mut self, caller: u64, result: CallResult) {
        if let Some(t) = self.tasks.get_mut(&caller) {
            t.update_call(&mut self.spaces.obj_ram, |p| p.call = CallState::Done(result));
        }
        self.wake_task(caller);
    }

    /// **RECEIVE on one's own endpoint** (needs READ, like `Recv`), returning everything the word-only `Recv` cannot: capabilities that
    /// travelled, and a call's reply capability. Capabilities revoked while the message sat in the queue are NOT delivered (they no
    /// longer verify). `Err(Denied)` for a capability that is not a verified READ capability over the caller's own endpoint.
    pub fn receive(&mut self, who: u64, cap: &SealedCap) -> Result<Received, SysResult> {
        match self.receive_taken(who, cap) {
            Ok((r, _)) => Ok(r),
            Err(e) => Err(e),
        }
    }

    /// [`Kernel::receive`] that also returns what it took ([`Taken`]), a FIXED-size value (no allocation: the delivery and the lists are held inline), so a caller whose NEXT step can fail
    /// can put everything back with [`Kernel::unreceive`] (F27A-NEXT unit A: the gate's record write).
    pub(crate) fn receive_taken(&mut self, who: u64, cap: &SealedCap) -> Result<(Received, Taken), SysResult> {
        if !self.cap_ok(cap, ObjKind::Endpoint, Rights::READ) || cap.object() != who {
            return Err(SysResult::Denied);
        }
        let prev = self.tasks.get(&who).map_or(XferList::EMPTY, |t| t.ipc_call(&self.spaces.obj_ram).last_xfer);
        self.set_last_xfer(who, XferList::EMPTY); // what an earlier receive carried and nobody installed is gone: it never leaks into this one
        // A pending signal on the notification this task is bound to comes first, so an interrupt is never starved by a queue of messages.
        if let Some(n) = self.tasks.get(&who).and_then(|t| t.x(&self.spaces.obj_ram).bound) {
            if let Some(word) = self.nf_take_word(n) {
                return Ok((Received::Signal(word), Taken::Signal { prev, n, word }));
            }
        }
        if let Some(r) = self.pending_fault_of(who) {
            self.reply_update(&r, ReplyEdit::Reported);
            let caller = self.reply_get(&r).map_or(0, |s| s.caller());
            if let Some(fault) = self.tasks.get(&caller).and_then(|t| t.x(&self.spaces.obj_ram).fault) {
                let reply = self.cap_authority.mint(ObjKind::Endpoint, REPLY_BASE | r, Rights::WRITE);
                return Ok((Received::Fault { task: caller, fault, reply }, Taken::Fault { prev, id: r }));
            }
        }
        let Some(d) = self.tasks.get_mut(&who).and_then(|t| t.inbox_pop_front(&mut self.spaces.obj_ram)) else {
            return if self.tasks.contains_key(&who) { Ok((Received::Empty, Taken::Nothing { prev })) } else { Err(SysResult::Invalid) };
        };
        // the message left the inbox: its sender may send one more (a bounce read frees the READER'S slot)
        match &d {
            Delivery::Msg { from, .. } | Delivery::Rich(Rich::Msg { from, .. }) => self.release_sent(*from),
            Delivery::Bounce { .. } => self.release_sent(who),
            Delivery::Rich(_) => {}
        }
        Ok(match d {
            Delivery::Msg { from, msg } => (Received::Msg { from, msg, caps: CapList::EMPTY }, Taken::Inbox { prev, d: Delivery::Msg { from, msg } }),
            Delivery::Bounce { msg } => (Received::Bounced(msg), Taken::Inbox { prev, d: Delivery::Bounce { msg } }),
            Delivery::Rich(Rich::Msg { from, msg, caps, xfer, badge }) => {
                self.set_last_xfer(who, xfer);
                let seen = self.verified_caps(&caps);
                let taken = Taken::Inbox { prev, d: Delivery::Rich(Rich::Msg { from, msg, caps, xfer, badge }) };
                if badge == 0 {
                    (Received::Msg { from, msg, caps: seen }, taken)
                } else {
                    (Received::BadgedMsg { badge, from, msg, caps: seen }, taken)
                }
            }
            Delivery::Rich(Rich::Call { from, msg, reply, caps, xfer, badge }) => {
                self.set_last_xfer(who, xfer);
                let seen = self.verified_caps(&caps);
                let grant = self.reply_get(&reply).is_some_and(|s| s.grant);
                let rights = if grant { Rights::WRITE.union(Rights::GRANT) } else { Rights::WRITE };
                let minted = self.cap_authority.mint(ObjKind::Endpoint, REPLY_BASE | reply, rights);
                let taken = Taken::Inbox { prev, d: Delivery::Rich(Rich::Call { from, msg, reply, caps, xfer, badge }) };
                if badge == 0 {
                    (Received::Call { from, msg, reply: minted, caps: seen }, taken)
                } else {
                    (Received::BadgedCall { badge, from, msg, reply: minted, caps: seen }, taken)
                }
            }
        })
    }

    /// **Put back what [`Kernel::receive_taken`] took** (F27A-NEXT unit A). Every step is infallible by construction (a field store, a counter, one `push_front` onto a queue that just
    /// lost an entry); the steps that could find the state not as expected say so, and the result is `false` if ANY step did not restore. Order: the reverse of the receive.
    pub(crate) fn unreceive(&mut self, who: u64, taken: Taken) -> bool {
        let mut ok = true;
        let prev = match taken {
            Taken::Nothing { prev } => prev,
            Taken::Signal { prev, n, word } => {
                // PLANT `plant_unreceive_skips_signal`: the word is not put back
                if !cfg!(feature = "plant_unreceive_skips_signal") {
                    let now = self.nf_get(n, NW_WORD).unwrap_or(0);
                    self.nf_set(n, NW_WORD, now | word);
                    ok = self.nf_get(n, NW_WORD).is_some_and(|w| w & word == word);
                }
                prev
            }
            Taken::Fault { prev, id } => {
                // PLANT `plant_unreceive_skips_fault`: the report stays marked as read
                if !cfg!(feature = "plant_unreceive_skips_fault") {
                    ok &= self.reply_update(&id, ReplyEdit::Unreported);
                }
                prev
            }
            Taken::Inbox { prev, d } => {
                // the sender gets its in-flight slot back, exactly as release_sent gave it up
                // PLANT `plant_unreceive_skips_sent`: the sender's counter is not restored
                if !cfg!(feature = "plant_unreceive_skips_sent") {
                    let owner = match &d {
                        Delivery::Msg { from, .. } | Delivery::Rich(Rich::Msg { from, .. }) => Some(*from),
                        Delivery::Bounce { .. } => Some(who),
                        Delivery::Rich(_) => None,
                    };
                    if let Some(o) = owner {
                        match self.tasks.get_mut(&o) {
                            Some(t) => t.update_x(&mut self.spaces.obj_ram, |p| p.outstanding = p.outstanding.saturating_add(1)),
                            None => ok = false,
                        }
                    }
                }
                // PLANT `plant_unreceive_skips_inbox`: the message is not put back
                if !cfg!(feature = "plant_unreceive_skips_inbox") {
                    match self.tasks.get_mut(&who) {
                        // the queue has INBOX_SLOTS places and one entry just left it: this push never finds it full
                        Some(t) => ok &= t.inbox_push_front(&mut self.spaces.obj_ram, d),
                        None => ok = false,
                    }
                }
                prev
            }
        };
        // PLANT `plant_unreceive_skips_xfer`: the transfer list of the earlier receive is not restored
        if !cfg!(feature = "plant_unreceive_skips_xfer") {
            self.set_last_xfer(who, prev);
        }
        ok
    }

    /// Take (and clear) the transfer list of `who`'s last receive; empty for an unknown task.
    fn take_last_xfer(&mut self, who: u64) -> XferList {
        match self.tasks.get_mut(&who) {
            Some(t) => {
                let x = t.ipc_call(&self.spaces.obj_ram).last_xfer;
                t.update_call(&mut self.spaces.obj_ram, |p| p.last_xfer = XferList::EMPTY);
                x
            }
            None => XferList::EMPTY,
        }
    }

    fn set_last_xfer(&mut self, who: u64, x: XferList) {
        if let Some(t) = self.tasks.get_mut(&who) {
            t.update_call(&mut self.spaces.obj_ram, |p| p.last_xfer = x);
        }
    }

    /// The capabilities of a delivered message that still verify, as a fixed list (a counted loop over at most `MAX_XFER_CAPS` places; no allocation).
    fn verified_caps(&self, caps: &CapList) -> CapList {
        let mut out = CapList::EMPTY;
        let mut i = 0;
        while i < MAX_XFER_CAPS {
            let Some(c) = caps.nth(i) else { break };
            if self.cap_verify(c) {
                let _ = out.push(*c);
            }
            i += 1;
        }
        out
    }

    /// **BADGED ENDPOINT CAPABILITIES (SEL4-EQUIV B10, seL4 `Mint` with a badge).** Mint an endpoint capability for `target` that carries a
    /// non-zero `badge`. A message or call sent over it reaches `target` exactly as over a plain endpoint capability, and the receiver
    /// (through [`Kernel::receive`]) sees the badge in [`Received::BadgedMsg`] / [`Received::BadgedCall`]. The badge is fixed here, by the minter:
    /// the sender cannot choose or change it, so a server can tell its clients apart by capability. `None` for badge 0 (that is the
    /// unbadged capability), an unknown target, or when [`MAX_BADGED_ENDPOINTS`] pairs already exist. The same (target, badge) always
    /// yields the same underlying object, so revoking it withdraws every copy. A badged capability cannot RECEIVE (receiving needs the
    /// plain capability over one's own endpoint) and `revoke_object_caps(target)` withdraws every badged capability of `target` too.
    pub fn mint_badged_endpoint(&mut self, target: u64, badge: u64, rights: Rights) -> Option<SealedCap> {
        // Sealed (F6/F7-b): a badged endpoint exists only if retyped out of an untyped region (`retype_badged_endpoint`).
        if badge == 0 || !self.tasks.contains_key(&target) || self.creation_sealed() {
            return None;
        }
        let obj = match self.badged_find(target, badge) {
            Some(o) => o,
            None => {
                if self.x.badged.len() >= MAX_BADGED_ENDPOINTS {
                    self.lim.refused(crate::Limit::BadgedEndpoints);
                    return None;
                }
                // HEAP-1 unit 3: an entry made before the seal has no region to be charged to, so it takes ONE FRAME from the allocator and its record lives there (as a scheduling context made
                // by the heap creator does, F6/F7 gap 1); the frame goes back, scrubbed, when the entry does. No frame left: no endpoint, nothing created.
                let frame = self.spaces.alloc_frame()?;
                self.x.last_badged = self.x.last_badged.saturating_add(1);
                let o = BADGED_TAG | self.x.last_badged;
                let pa = self.spaces.real_phys(frame);
                if self.x.badged.insert_at(&mut self.spaces.obj_ram, o, BadgedRec::new(target, badge), pa, Some(frame)).is_err() {
                    let _ = self.spaces.free_frame(frame);
                    return None;
                }
                o
            }
        };
        Some(self.cap_authority.mint(ObjKind::Endpoint, obj, rights))
    }

    /// Resolve the object an endpoint capability names: `(task, badge)`. A plain capability is the task itself with badge 0; a badged
    /// object is looked up. `None` for a badged-looking object nobody minted.
    fn endpoint_target(&self, object: u64) -> Option<(u64, u64)> {
        if object & (REPLY_BASE | TAG_MASK) == BADGED_TAG {
            let r = self.x.badged.get(&self.spaces.obj_ram, &object)?;
            Some((r.a, r.b))
        } else {
            Some((object, 0))
        }
    }

    /// Withdraw every badged endpoint capability that points at `target` (called by `revoke_object_caps`). Returns how many objects.
    ///
    /// Withdrawal is by DELETING the table entry, not by bumping an epoch: the epoch table has 64 slots shared by every object id
    /// modulo 64 (`synthyrion_capauth::OBJECT_EPOCH_SLOTS`), so an epoch bump on a badged object could also withdraw the server's own endpoint
    /// capability. MEASURED by `bounded_exhaustive_the_receiver_sees_the_badge_...` before this was changed (sequence 25: revoking
    /// badge 1 made the server's own `receive` Denied). Badged object ids are never reused, so a deleted entry stays dead.
    // not inlined: it holds a fixed id list (MAX_BADGED_ENDPOINTS x 8 B) and must not add that to every caller's stack frame (tests/stack_frames.rs)
    #[inline(never)]
    pub(super) fn revoke_badged_of(&mut self, target: u64) -> usize {
        // The matches are found by the target word (the frame's, or the guarded copy's when the frame is damaged), into a fixed list that cannot overflow: at most `MAX_BADGED_ENDPOINTS`
        // records exist. A withdrawal never depends on the record reading well: it removes without checking.
        let mut list = IdList::new();
        if self.x.badged.members_where_into(&self.spaces.obj_ram, 0, target, &mut list).is_err() {
            return 0;
        }
        let mut n = 0usize;
        for i in 0..MAX_BADGED_ENDPOINTS {
            let Some(id) = list.get(i) else { break };
            if self.badged_remove(id) {
                n = n.saturating_add(1);
            }
        }
        n
    }

    /// The badged object, if any, that is exactly `(target, badge)`: a counted scan of the entries naming `target`.
    #[inline(never)] // same reason as `revoke_badged_of`
    fn badged_find(&self, target: u64, badge: u64) -> Option<u64> {
        let mut list = IdList::new();
        self.x.badged.members_where_into(&self.spaces.obj_ram, 0, target, &mut list).ok()?;
        for i in 0..MAX_BADGED_ENDPOINTS {
            let id = list.get(i)?;
            if let Some(r) = self.x.badged.get(&self.spaces.obj_ram, &id) {
                if r.b == badge {
                    return Some(id);
                }
            }
        }
        None
    }

    /// Remove badged entry `id` (its record is scrubbed) and give back the allocator frame it owned, if it owned one. `false` when there was no such entry.
    fn badged_remove(&mut self, id: u64) -> bool {
        let owned = self.x.badged.owned_frame(&self.spaces.obj_ram, id);
        let gone = self.x.badged.remove_unchecked(&mut self.spaces.obj_ram, &id);
        if gone {
            if let Some(frame) = owned {
                let _ = self.spaces.free_frame(frame);
            }
        }
        gone
    }

    /// Withdraw one badged endpoint object (see [`Kernel::revoke_badged_of`] for why this deletes rather than bumps an epoch).
    /// `true` when `object` was a badged object (live or already withdrawn), so the caller must not also bump an epoch for it.
    pub(super) fn revoke_badged_object(&mut self, object: u64) -> bool {
        if object & (REPLY_BASE | TAG_MASK) != BADGED_TAG {
            return false;
        }
        let _ = self.badged_remove(object);
        true
    }

    /// Is `id` blocked in a call, waiting for its answer?
    pub fn is_waiting_reply(&self, id: u64) -> bool {
        self.tasks.get(&id).is_some_and(|t| t.is_held(&self.spaces.obj_ram))
    }

    /// The outcome of `id`'s last call, if it has ended and not yet been collected. Does not consume.
    pub fn call_result(&self, id: u64) -> Option<CallResult> {
        match self.tasks.get(&id).map(|t| t.call_value(&self.spaces.obj_ram)) {
            Some(CallState::Done(r)) => Some(r),
            _ => None,
        }
    }

    /// Collect (and clear) the outcome of `id`'s last call; the task may then call again.
    pub fn take_call_result(&mut self, id: u64) -> Option<CallResult> {
        let t = self.tasks.get_mut(&id)?;
        match t.update_call(&mut self.spaces.obj_ram, |p| core::mem::take(&mut p.call)) {
            CallState::Done(r) => Some(r),
            other => {
                t.update_call(&mut self.spaces.obj_ram, |p| p.call = other);
                None
            }
        }
    }

    /// REPLIES-LINK-1 measurement: the deepest nesting of `retire_task` seen so far (1 = never nested). Read-only, for tests.
    pub fn max_retire_depth(&self) -> u32 {
        self.x.retire_depth_max
    }

    /// REPLIES-LINK-1: how many replies `task` owes as a receiver (the length of its owed list). Read-only, for tests; 0 for an unknown task.
    pub fn owed_replies(&self, task: u64) -> usize {
        self.owed_of(task).map_or(0, |(_, _, c)| c as usize)
    }

    /// How many calls are outstanding (a reply slot exists for each). Read-only, for leak checks: it must return to 0.
    pub fn open_calls(&self) -> usize {
        self.replies_iter().count()
    }

    /// **AUDIT OBSERVATION: every reply slot belongs to ONE live, held task, so the reply table is bounded by the number of tasks (F6/F7-c).**
    /// A task has at most one outstanding call or fault at a time (a call needs an idle caller; a fault needs a task that is not held), so a reply slot is part of its
    /// CALLER'S task object: `TASK_OBJECT_FRAMES` charges one `ReplySlot` per task, and this check says the table never holds more than that:
    ///   1. no two reply slots name the same caller;
    ///   2. every caller is a live task;
    ///   3. a call slot matches the caller's `Waiting(id)` state and a fault slot the caller's recorded fault (the caller is held by exactly this slot);
    ///   4. the table is no longer than the task table.
    pub fn ipc_invariants(&self) -> Result<(), alloc::string::String> {
        let mut callers = alloc::collections::BTreeSet::new();
        for (owner, row) in self.tasks.iter() {
            let Some(s) = row.ipc_call(&self.spaces.obj_ram).reply else { continue };
            let id = &s.id();
            if s.caller() != *owner {
                return Err(alloc::format!("the row of task {owner} holds a reply slot of caller {}", s.caller()));
            }
            if !callers.insert(s.caller()) {
                return Err(alloc::format!("task {} holds two reply slots", s.caller()));
            }
            let Some(t) = self.tasks.get(&s.caller()) else { return Err(alloc::format!("reply slot {id} names a retired caller {}", s.caller())) };
            let held_by_it = if s.fault { t.x(&self.spaces.obj_ram).fault.is_some() } else { matches!(t.ipc_call(&self.spaces.obj_ram).call, CallState::Waiting(r) if r == *id) };
            if !held_by_it {
                return Err(alloc::format!("reply slot {id} of task {} does not match its state", s.caller()));
            }
        }
        if self.replies_iter().count() > self.tasks.len() {
            return Err(alloc::format!("{} reply slots for {} tasks", self.replies_iter().count(), self.tasks.len()));
        }
        // REPLIES-LINK-1: every task's owed list is a well-formed doubly linked list over exactly the slots that name it as receiver (oldest first)
        let mut linked = 0usize;
        for (owner, row) in self.tasks.iter() {
            let c = row.ipc_call(&self.spaces.obj_ram);
            let (mut cur, mut prev, mut n) = (c.owed_head, 0u32, 0usize);
            while cur != 0 {
                if n > self.tasks.len() {
                    return Err(alloc::format!("the owed list of task {owner} is longer than the task table (a cycle)"));
                }
                let Some(s) = self.tasks.get(&u64::from(cur)).and_then(|t| t.ipc_call(&self.spaces.obj_ram).reply) else {
                    return Err(alloc::format!("the owed list of task {owner} names caller {cur}, which holds no slot"));
                };
                if s.receiver != *owner {
                    return Err(alloc::format!("the owed list of task {owner} holds the slot of caller {cur}, whose receiver is {}", s.receiver));
                }
                if s.prev != prev {
                    return Err(alloc::format!("the owed list of task {owner}: caller {cur} has prev {} but follows {prev}", s.prev));
                }
                prev = cur;
                cur = s.next;
                n = n.saturating_add(1); // the counts are bounded by the task table, so saturation never hides a real value (the walk is refused above at len + 1)
            }
            if n != c.owed_count as usize || prev != c.owed_tail {
                return Err(alloc::format!("the owed list of task {owner} has {n} slots ending at {prev}, its record says {} ending at {}", c.owed_count, c.owed_tail));
            }
            linked = linked.saturating_add(n);
        }
        // RETIRE-QUEUE-1: the doomed list (owner 0) is well formed too, holds only doomed fault slots, and a doomed slot is on no task's list
        {
            let (mut cur, mut prev, mut n) = (self.x.doomed_head, 0u32, 0usize);
            while cur != 0 {
                if n > self.tasks.len() {
                    return Err(alloc::format!("the doomed list is longer than the task table (a cycle)"));
                }
                let Some(s) = self.tasks.get(&u64::from(cur)).and_then(|t| t.ipc_call(&self.spaces.obj_ram).reply) else {
                    return Err(alloc::format!("the doomed list names caller {cur}, which holds no slot"));
                };
                if !s.doomed || !s.fault {
                    return Err(alloc::format!("the doomed list holds the slot of caller {cur}, which is not a doomed fault report"));
                }
                if s.prev != prev {
                    return Err(alloc::format!("the doomed list: caller {cur} has prev {} but follows {prev}", s.prev));
                }
                prev = cur;
                cur = s.next;
                n = n.saturating_add(1); // the counts are bounded by the task table, so saturation never hides a real value (the walk is refused above at len + 1)
            }
            if n != self.x.doomed_count as usize || prev != self.x.doomed_tail {
                return Err(alloc::format!("the doomed list has {n} slots ending at {prev}, its record says {} ending at {}", self.x.doomed_count, self.x.doomed_tail));
            }
            linked = linked.saturating_add(n);
        }
        let owed_slots = self.replies_iter().filter(|s| s.doomed || self.tasks.contains_key(&s.receiver)).count();
        if linked != owed_slots {
            return Err(alloc::format!("{owed_slots} reply slots are owed or doomed but {linked} are in a list"));
        }
        Ok(())
    }

    /// **The one way a task leaves the system** (`Exit`, or its box's disposal): bounce what was queued for it, settle every call and reply
    /// right it was party to, then remove it. Idempotent for an unknown task.
    pub(crate) fn retire_task(&mut self, id: u64) {
        self.retire_one(id);
        self.drain_doomed();
    }

    /// RETIRE-QUEUE-1: callers stranded by a death (fault reports whose handler just died) were queued, not retired inline; retire them now, iteratively, up to `drain_fuel` of them. R13 (REAP-DRAIN-ONCE-1): split out of `retire_task` so that `reap_tasks_of` retires each task of a dying box with `retire_one` and drains the queue ONCE after its loop (a drain per task was MAX_TASKS drains of up to MAX_TASKS retires: the product the WCET arithmetic charged).
    pub(crate) fn drain_doomed(&mut self) {
        if !self.x.draining {
            self.x.draining = true;
            let fuel = self.x.drain_fuel;
            let _ = self.doomed_retire_step(fuel);
            self.x.draining = false;
        }
    }

    /// **RETIRE-QUEUE-1: retire up to `fuel` queued callers, oldest first.** Each pop runs the fixed-cost retire of ONE task (`retire_one`), which unlinks its own slot from the doomed list, so the list head
    /// is the cursor and a re-entry resumes from it. The retire of a doomed task can queue more (its own owed fault reports) but never nests: recursion depth is 1. Returns whether callers remain.
    pub fn doomed_retire_step(&mut self, fuel: usize) -> bool {
        for done in 0..crate::limits::MAX_TASKS {
            if done >= fuel {
                break;
            }
            let head = self.x.doomed_head;
            if head == 0 {
                return false;
            }
            self.retire_one(u64::from(head));
            if self.x.doomed_head == head {
                // the retire did not take the head off the list (a damaged list): drop the list rather than loop on it
                self.x.doomed_head = 0;
                self.x.doomed_tail = 0;
                self.x.doomed_count = 0;
                return false;
            }
        }
        self.x.doomed_head != 0
    }

    /// The tasks queued for retirement and not yet retired (RETIRE-QUEUE-1). Read-only, for tests.
    pub fn doomed_count(&self) -> usize {
        self.x.doomed_count as usize
    }

    /// Set how many queued callers one `retire_task` retires before it leaves the rest for `doomed_retire_step` (default: all of them). TEST HOOK for the multi-step evidence.
    pub fn set_retire_fuel(&mut self, fuel: usize) {
        self.x.drain_fuel = fuel;
    }

    /// The fixed-cost retirement of ONE task (the body of what `retire_task` was before RETIRE-QUEUE-1): never nests more than once, because a stranded caller is queued, not retired from in here.
    pub(crate) fn retire_one(&mut self, id: u64) {
        let Some(retiring) = self.tasks.get(&id).map(|t| t.region_retiring()) else { return };
        if !retiring {
            self.x.retire_depth = self.x.retire_depth.saturating_add(1);
            self.x.retire_depth_max = self.x.retire_depth_max.max(self.x.retire_depth);
            self.sc_settle_retiring(id);
            self.hv_task_retired(id); // a VCPU bound to this task can never be entered again (F22a)
            self.bounce_inbox_of(id);
            self.forget_task_ipcx(id);
            self.smp_forget(id);
            self.forget_task_state(id); // every table keyed by this id (`taskstate.rs`)
            if let Some(t) = self.tasks.get_mut(&id) {
                t.retire_frame(&mut self.spaces.obj_ram);
                t.set_region_retiring(); // REGION-DROP-STEP-1: from here the row is RETIRING (never dispatched: its home is retired); it goes when its region records have
            }
            self.note_row_retiring(id);
            let _ = self.run_queue_drop(id, false);
            // the task is gone for every purpose but the records: free its revocation-epoch slot and raise the floor past it, so a reused id starts above every capability that named this life (`epochs.rs`)
            self.cap_authority.release_object(ObjKind::Task, id);
            self.cap_authority.release_object(ObjKind::Endpoint, id);
            self.x.retire_depth = self.x.retire_depth.saturating_sub(1);
        }
        let _ = self.retire_regions_step(id);
    }

    /// **REGION-DROP-STEP-1: one bounded step of a RETIRING row's region records** (at most `REGION_DROP_PER_STEP` unlinks); when the chain is empty the row itself goes. Returns whether the row is gone.
    /// Called by `retire_one` right after the retirement, and by the job (`selfheal.rs`) on every retiring row it meets, so a task with many regions is returned over several steps, never inline.
    /// PLANT `plant_uc2a_retire_keeps_regions`: the records are never returned (the row goes with them stranded).
    pub(crate) fn retire_regions_step(&mut self, id: u64) -> bool {
        if !self.tasks.get(&id).is_some_and(|t| t.region_retiring()) {
            return false;
        }
        #[cfg(not(feature = "plant_uc2a_retire_keeps_regions"))]
        let done = self.region_drop_step(id); // HEAP-UC 2a: its region records go back to the mapper's record frames
        #[cfg(feature = "plant_uc2a_retire_keeps_regions")]
        let done = true;
        if done {
            self.tasks.remove(&id);
            self.note_row_gone(id);
        }
        done
    }

    /// **REPLIES-LINK-1: the owed loop as a RESUMABLE step.** Abort up to `fuel` of the replies `id` owes, oldest first (ascending reply id, as the id-keyed table iterated): each one is taken out of its
    /// caller's row and out of `id`'s doubly linked owed list (`reply_remove`), its donated scheduling context goes back, its reply object dies, and its caller is woken with `Aborted` (the caller of a
    /// fault report is moved to the DOOMED list and retired by `doomed_retire_step`, never inline). No list is collected, nothing is allocated. The LIST HEAD IS THE CURSOR: each handled slot leaves the list, so a re-entry continues from the head with no other state. Returns
    /// whether replies remain. A broken list (a head naming no slot) is dropped, not followed.
    pub(crate) fn forget_owed_step(&mut self, id: u64, fuel: usize) -> bool {
        for done in 0..crate::limits::MAX_TASKS {
            if done >= fuel {
                break; // the step's budget is spent: the list head is where the next entry resumes
            }
            let Some((head, _, _)) = self.owed_of(id) else { return false };
            if head == 0 {
                return false;
            }
            let Some(slot) = self.tasks.get(&u64::from(head)).and_then(|t| t.ipc_call(&self.spaces.obj_ram).reply) else {
                self.owed_set(id, 0, 0, 0);
                return false;
            };
            if slot.fault {
                // RETIRE-QUEUE-1: nobody is left who could answer it, so its caller is retired, but LATER and iteratively: the slot leaves this receiver's list and joins the kernel's doomed list (O(1), the
                // caller stays held by its fault), and `doomed_retire_step` retires it. Retiring it here would nest retire_task once per link of a handler chain, on the kernel stack.
                self.owed_unlink(&slot);
                self.slot_mark_doomed(slot.caller32);
                self.owed_link(0, slot.caller32);
                #[cfg(feature = "plant_retire_inline")]
                self.retire_one(slot.caller()); // PLANT: retired inline, nested (the depth test convicts it)
                continue;
            }
            if self.reply_remove(&slot.id()).is_none() {
                self.owed_set(id, 0, 0, 0);
                return false;
            }
            let r = slot.id();
            #[cfg(not(feature = "plant_reply_epoch_leak"))]
            self.cap_authority.release_object(ObjKind::Endpoint, REPLY_BASE | r); // the receiver died owing this reply: the reply object dies with it
            if slot.donated != 0 {
                self.sc_return(Self::sc_id(slot.donated), slot.receiver, slot.caller()); // the call is aborted: its context goes back to the caller that is woken with `Aborted`
            }
            self.finish_call(slot.caller(), CallResult::Aborted);
        }
        self.owed_of(id).is_some_and(|(h, _, _)| h != 0)
    }

    /// Settle `id`'s part in outstanding calls as it leaves:
    ///   * calls it MADE: the reply slot is removed (so its reply capability is dead: single-use, revoked with the caller), and the queued
    ///     call is taken back out of the callee's inbox;
    ///   * calls it was to ANSWER: each blocked caller is woken with [`CallResult::Aborted`].
    fn forget_task_ipcx(&mut self, id: u64) {
        // notifications: leave the wait queue it is linked into, and unbind (O(1): the queue is linked through the tasks, the binding is named on both sides)
        self.nq_unlink(id);
        if let Some(n) = self.tasks.get(&id).and_then(|t| t.x(&self.spaces.obj_ram).bound) {
            if self.nf_get(n, NW_BOUND).and_then(dec_task) == Some(id) {
                self.nf_set(n, NW_BOUND, 0);
            }
        }
        // calls it MADE: its own slot, if it holds one (a task has at most one): a direct read, no scan (REPLIES-LINK-1)
        if let Some(slot) = self.tasks.get(&id).and_then(|t| t.ipc_call(&self.spaces.obj_ram).reply) {
            self.drop_reply_slot(slot.id());
        }
        // tasks that were registered with this one as their handler lose the registration (FIRST: a stranded caller retired below must not find the dying task as its handler)
        for t in self.tasks.values_mut() {
            if t.x(&self.spaces.obj_ram).fault_handler == Some(id) {
                t.update_x(&mut self.spaces.obj_ram, |p| p.fault_handler = None);
            }
        }
        // calls it was to ANSWER: its owed list, oldest first; the list is never longer than the task table, so one pass of `MAX_TASKS` steps finishes it
        let _more = self.forget_owed_step(id, crate::limits::MAX_TASKS);
    }
}

// ═══════════════════════════════════════ #2 notification objects, bound to a task; hardware IRQs reach ring-3 drivers through them ═══════════════════════════════════════
//
// FACTS the design follows:
//   * a NOTIFICATION is a word of badge bits. SIGNAL ORs a badge into it (it never blocks the signaller and signals do not queue or
//     count: signalling the same bit twice before a wait is one bit); WAIT takes the whole word and clears it, blocking when it is empty;
//   * the badge is fixed by whoever MINTED the signal capability, never chosen by the signaller (so a signaller cannot set another
//     signaller's bits): `sealed_signal_cap(notification, badge)`;
//   * a notification may be BOUND to one task (one each way). A bound task receives the pending word through `receive`, ahead of queued
//     messages, so one receive path serves messages and signals, and a signal wakes a bound task that blocked for either;
//   * a task waiting on a notification is woken ONLY by a signal: an ordinary message to its endpoint waits in the queue;
//   * a hardware IRQ line is BOUND to a signal capability (needs the line's Device capability): when the line fires the kernel signals,
//     so an interrupt reaches a driver domain as a badge bit it can receive -- no handler runs in the kernel on the driver's behalf;
//   * a task that exits leaves every wait queue and unbinds; a revoked signal capability stops delivering (and an IRQ bound to it unbinds).

/// Wait-capability objects: `NOTIF_TAG | notification id` (kind Endpoint, right READ). Task ids and reply ids never reach bit 61.
pub(crate) const NOTIF_TAG: u64 = 0x4100_0000_0000_0000; // 0b010 << 61 | 1 << 56: disjoint from UNTYPED_BASE (1 << 62)
/// Signal-capability objects: `SIGNAL_TAG | slot` (kind Endpoint, right WRITE); the slot records which notification and which badge.
const SIGNAL_TAG: u64 = 0x6100_0000_0000_0000; // 0b011 << 61 | 1 << 56: disjoint from CNODE_BASE (3 << 61)
const TAG_MASK: u64 = 0xE100_0000_0000_0000; // the three tag bits and the IPC discriminator bit 56

/// F6/F7-g: the notification's state, read and written IN ITS FRAME (`objmem.rs`), and its waiter queue, linked through the waiting tasks.
impl Kernel {
    /// Word `off` of notification `n`'s state; `None` for a notification that does not exist.
    fn nf_get(&mut self, n: u64, off: u64) -> Option<u64> {
        let frame = *self.x.notifs.get(&n)?;
        Some(self.obj_word(frame, off))
    }

    /// [`Kernel::nf_get`] for a `&self` reader.
    fn nf_peek(&self, n: u64, off: u64) -> Option<u64> {
        let frame = *self.x.notifs.get(&n)?;
        Some(self.obj_peek_word(frame, off))
    }

    /// Write word `off` of notification `n`'s state (nothing for a notification that does not exist).
    fn nf_set(&mut self, n: u64, off: u64, v: u64) {
        if let Some(&frame) = self.x.notifs.get(&n) {
            self.obj_set_word(frame, off, v);
        }
    }

    /// Take notification `n`'s pending word: `Some(word)` (never 0) and the word clears, or `None` when nothing is pending or `n` does not exist.
    fn nf_take_word(&mut self, n: u64) -> Option<u64> {
        let word = self.nf_get(n, NW_WORD).filter(|&w| w != 0)?;
        self.nf_set(n, NW_WORD, 0);
        Some(word)
    }

    /// Link `who` at the TAIL of notification `n`'s waiter queue and record that it waits on `n`. Already waiting on `n`: nothing changes (one entry per task, as before). Waiting on
    /// ANOTHER notification: it leaves that queue first, so a task is in at most one queue (the old per-notification lists could hold a stale second entry that a later signal then
    /// woke spuriously). `false` (nothing changed) for an unknown task or notification, or the one task id that cannot be stored.
    fn nq_push(&mut self, n: u64, who: u64) -> bool {
        let Some(stored) = enc_task(who) else { return false };
        if !self.x.notifs.contains_key(&n) {
            return false;
        }
        match self.tasks.get(&who).map(|t| t.x(&self.spaces.obj_ram).waiting_notif) {
            None => return false,
            Some(Some(m)) if m == n => return true,
            Some(Some(_)) => self.nq_unlink(who),
            Some(None) => {}
        }
        let tail = self.nf_get(n, NW_TAIL).and_then(dec_task);
        if let Some(t) = self.tasks.get_mut(&who) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.waiting_notif = Some(n));
            t.update_x(&mut self.spaces.obj_ram, |p| p.nq_prev = tail.and_then(enc_task).unwrap_or(0));
            t.update_x(&mut self.spaces.obj_ram, |p| p.nq_next = 0);
        }
        match tail {
            Some(p) => {
                if let Some(t) = self.tasks.get_mut(&p) {
                    t.update_x(&mut self.spaces.obj_ram, |p| p.nq_next = stored);
                }
            }
            None => self.nf_set(n, NW_HEAD, stored),
        }
        self.nf_set(n, NW_TAIL, stored);
        true
    }

    /// Unlink `who` from the waiter queue it is in (O(1)) and clear its `waiting_notif`. Nothing for a task that waits on nothing.
    fn nq_unlink(&mut self, who: u64) {
        let Some((n, prev, next)) = self.tasks.get(&who).and_then(|t| t.x(&self.spaces.obj_ram).waiting_notif.map(|n| (n, dec_task(t.x(&self.spaces.obj_ram).nq_prev), dec_task(t.x(&self.spaces.obj_ram).nq_next)))) else { return };
        if let Some(t) = self.tasks.get_mut(&who) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.waiting_notif = None);
            t.update_x(&mut self.spaces.obj_ram, |p| p.nq_prev = 0);
            t.update_x(&mut self.spaces.obj_ram, |p| p.nq_next = 0);
        }
        match prev {
            Some(p) => {
                if let Some(t) = self.tasks.get_mut(&p) {
                    t.update_x(&mut self.spaces.obj_ram, |p| p.nq_next = next.and_then(enc_task).unwrap_or(0));
                }
            }
            None => self.nf_set(n, NW_HEAD, next.and_then(enc_task).unwrap_or(0)),
        }
        match next {
            Some(q) => {
                if let Some(t) = self.tasks.get_mut(&q) {
                    t.update_x(&mut self.spaces.obj_ram, |p| p.nq_prev = prev.and_then(enc_task).unwrap_or(0));
                }
            }
            None => self.nf_set(n, NW_TAIL, prev.and_then(enc_task).unwrap_or(0)),
        }
    }

    /// Take the OLDEST waiter off notification `n`'s queue (its `waiting_notif` and links cleared). A head that does not name a task waiting on `n` (a corrupted frame) empties the
    /// queue and counts an object-memory fault instead of following it.
    fn nq_pop(&mut self, n: u64) -> Option<u64> {
        let head = self.nf_get(n, NW_HEAD).and_then(dec_task)?;
        if self.tasks.get(&head).map(|t| t.x(&self.spaces.obj_ram).waiting_notif) != Some(Some(n)) {
            self.nf_set(n, NW_HEAD, 0);
            self.nf_set(n, NW_TAIL, 0);
            self.obj_fault();
            return None;
        }
        self.nq_unlink(head);
        Some(head)
    }

    /// **AUDIT OBSERVATION (F6/F7-g): every notification's waiter queue, walked from the head stored in its frame, is exactly the set of tasks whose `waiting_notif` names it, in
    /// order, with consistent back links and a tail word naming the last; and every bound word names a task bound back to it.**
    pub fn notification_invariants(&self) -> Result<(), alloc::string::String> {
        let mut queued = 0usize;
        for &n in self.x.notifs.keys() {
            let mut prev: Option<u64> = None;
            let mut at = self.nf_peek(n, NW_HEAD).and_then(dec_task);
            let mut len = 0usize;
            while let Some(t) = at {
                len = len.checked_add(1).ok_or_else(|| alloc::format!("notification {n}: the queue length overflows"))?;
                if len > self.tasks.len() {
                    return Err(alloc::format!("notification {n}: the waiter queue is longer than the task table (a cycle)"));
                }
                let Some(row) = self.tasks.get(&t) else { return Err(alloc::format!("notification {n}: queued task {t} does not exist")) };
                if row.x(&self.spaces.obj_ram).waiting_notif != Some(n) || dec_task(row.x(&self.spaces.obj_ram).nq_prev) != prev {
                    return Err(alloc::format!("notification {n}: queued task {t} is not linked to it (waiting {:?}, prev {:?} != {prev:?})", row.x(&self.spaces.obj_ram).waiting_notif, dec_task(row.x(&self.spaces.obj_ram).nq_prev)));
                }
                prev = Some(t);
                at = dec_task(row.x(&self.spaces.obj_ram).nq_next);
            }
            if self.nf_peek(n, NW_TAIL).and_then(dec_task) != prev {
                return Err(alloc::format!("notification {n}: the tail word does not name the last waiter {prev:?}"));
            }
            queued = queued.checked_add(len).ok_or_else(|| alloc::string::String::from("the queued count overflows"))?;
            if let Some(b) = self.nf_peek(n, NW_BOUND).and_then(dec_task) {
                if self.tasks.get(&b).map(|t| t.x(&self.spaces.obj_ram).bound) != Some(Some(n)) {
                    return Err(alloc::format!("notification {n}: bound to task {b}, which is not bound back"));
                }
            }
        }
        let waiting = self.tasks.values().filter(|t| t.x(&self.spaces.obj_ram).waiting_notif.is_some()).count();
        if waiting != queued {
            return Err(alloc::format!("{waiting} tasks wait on a notification but {queued} are queued"));
        }
        Ok(())
    }
}

impl Kernel {
    /// Create a notification object (a kernel/boot-time act, like `spawn`). Returns its id (never 0).
    pub fn create_notification(&mut self) -> u64 {
        // Sealed (B1): a notification exists only if retyped out of an untyped region. 0 is never a notification id.
        if self.creation_sealed() {
            return 0;
        }
        // the legacy path takes its frame from the allocator (uncharged, as before the seal every heap-created object was); none left: no notification (0)
        if !self.notif_room(1) {
            return 0;
        }
        let Some(frame) = self.spaces.alloc_frame() else { return 0 };
        self.create_notification_inner(frame)
    }

    /// F29: the kernel holds at most [`MAX_NOTIFICATIONS`](crate::MAX_NOTIFICATIONS) notifications (their state is what bounds the object-memory emulation). `count` more than that is REFUSED
    /// (`false`, nothing created) and COUNTED (`Limit::Notifications`); an overflowing count is refused, never wrapped.
    pub(crate) fn notif_room(&mut self, count: usize) -> bool {
        if cfg!(feature = "plant_f29_notifs_nocap") {
            return true;
        }
        // TASKSIDE-INDEX-1: the index holds `notif_capacity(arena frames)` records (every notification owns one arena frame), never more than MAX_NOTIFICATIONS
        match self.x.notifs.len().checked_add(count) {
            Some(n) if n <= self.x.notifs.cap() => true,
            _ => {
                self.lim.refused(crate::Limit::Notifications);
                false
            }
        }
    }

    /// The one place a notification is made (the legacy heap path and `retype` both come here).
    /// `frame` is the MODEL address of the frame the notification's state lives in: the frame `retype` charged, or (the legacy heap path, before the seal) one taken from the
    /// allocator. Its state words are zeroed here, so a notification never starts with what the frame held before.
    pub(crate) fn create_notification_inner(&mut self, frame: u64) -> u64 {
        let next = self.x.last_notif.saturating_add(1);
        // CAP-REUSE-1: the capability slot of the new notification is reserved HERE, in the creating call, before it exists: a table that cannot give it REFUSES the creation (counted `Limit::EpochSlots`), the
        // id counter does not move. PLANT (`plant_notification_birth_no_reserve`): no slot is reserved at creation.
        if !cfg!(feature = "plant_notification_birth_no_reserve") && !self.cap_authority.reserve_object(ObjKind::Notification, NOTIF_TAG | next) {
            self.lim.refused(crate::Limit::EpochSlots);
            return 0;
        }
        self.x.last_notif = next;
        if !self.x.notifs.insert(self.x.last_notif, frame) {
            return 0; // unreachable: `notif_room` is asked first and the index is sized to the arena
        }
        // DESTROY-HEAP-1 kind B (R6): a constant range of NTFN_WORD_COUNT, indexed (no array by-value iterator)
        for i in 0..crate::objmem::NTFN_WORD_COUNT {
            let Some(&off) = NTFN_WORDS.get(i) else { break };
            self.obj_set_word(frame, off, 0);
        }
        self.x.last_notif
    }

    /// A notification object is being deleted (its untyped was revoked): wake every task waiting on it (their next `wait` finds the capability dead),
    /// unbind its task, withdraw every signal capability that raised it, drop the interrupt lines that signalled it, and remove it.
    pub(crate) fn destroy_notification(&mut self, n: u64) {
        let Some(&frame) = self.x.notifs.get(&n) else { return };
        let bound = self.nf_get(n, NW_BOUND).and_then(dec_task);
        // every waiter leaves the queue (oldest first) and is woken: not held any more, it runs, and its next wait finds the capability dead; a task blocked in the GATE's `wait`
        // keeps its `gate_wait` entry, so its resume answers INVALID. Bounded by the task table (a corrupted queue cannot loop).
        // DESTROY-HEAP-1 kind B (R6): a constant range of MAX_TASKS that stops after `tasks.len()` pops (the same bound as before)
        for i in 0..crate::limits::MAX_TASKS {
            if i >= self.tasks.len() {
                break;
            }
            let Some(w) = self.nq_pop(n) else { break };
            self.wake_task(w);
        }
        // the frame goes back to its region holding nothing of this notification (seL4 zeroes on retype; this kernel also scrubs on delete, as `free_frame` does)
        for i in 0..crate::objmem::NTFN_WORD_COUNT {
            let Some(&off) = NTFN_WORDS.get(i) else { break };
            self.obj_set_word(frame, off, 0);
        }
        self.x.notifs.remove(&n);
        self.sc_notification_destroyed(n);
        self.cap_authority.release_object(ObjKind::Notification, NOTIF_TAG | n); // death: free the notification's epoch slot (`epochs.rs`)
        if let Some(b) = bound {
            if let Some(t) = self.tasks.get_mut(&b) {
                if t.x(&self.spaces.obj_ram).bound == Some(n) {
                    t.update_x(&mut self.spaces.obj_ram, |p| p.bound = None);
                }
            }
        }
        self.signal_slots_die_with(n);
    }

    /// Every signal slot that raises notification `n` (found by the notification word into a fixed list: at most `MAX_SIGNAL_SLOTS` exist) dies with it, and so does every interrupt line that
    /// signalled through one. Not inlined: it holds the 2 KB id list and must not add that to the stack frame of every caller of `destroy_notification` (tests/stack_frames.rs).
    #[inline(never)]
    fn signal_slots_die_with(&mut self, n: u64) {
        let mut dead = IdList::new();
        if self.x.signals.members_where_into(&self.spaces.obj_ram, 0, n, &mut dead).is_err() {
            return;
        }
        for i in 0..MAX_SIGNAL_SLOTS {
            let Some(o) = dead.get(i) else { break };
            self.signal_remove_entry(o);
            self.cap_authority.release_object(ObjKind::Notification, o); // death of a badged signal object
        }
        self.x.irqs.retain(|_, cap| !dead.contains(cap.object()));
    }

    /// **Mint the capability to WAIT on notification `n`** (kind Notification, right READ). Also the proof of authority `bind_notification` wants.
    ///
    /// A generic mint (the notification id is the caller's): for a reserved id (`reserved::is_reserved_authority`; notification ids count up from 1) it confers no rights.
    pub fn sealed_wait_cap(&self, n: u64) -> SealedCap {
        let rights = if crate::reserved::is_reserved_authority(n) { Rights::from_bits_truncate(0) } else { Rights::READ };
        self.cap_authority.mint(ObjKind::Notification, NOTIF_TAG | n, rights)
    }

    /// **Mint a capability to SIGNAL notification `n` with a fixed `badge`** (right WRITE). `None` for an unknown notification or a zero
    /// badge (a signal that changes nothing is a mistake, not a feature). Withdraw it with `revoke_object_caps(cap.object())`.
    pub fn sealed_signal_cap(&mut self, n: u64, badge: u64) -> Option<SealedCap> {
        // Sealed (F6/F7-b): a signal slot exists only if retyped out of an untyped region (`retype_signal_slot`).
        if badge == 0 || !self.x.notifs.contains_key(&n) || self.creation_sealed() || self.x.signals.len() >= MAX_SIGNAL_SLOTS {
            return None;
        }
        // HEAP-1 unit 3b: a slot made before the seal has no region to be charged to, so it takes ONE allocator frame and its record lives there (as a heap-created badged endpoint does); the frame
        // goes back, scrubbed, when the slot does. No frame left: no slot, nothing created.
        let frame = self.spaces.alloc_frame()?;
        self.x.last_signal = self.x.last_signal.saturating_add(1);
        let object = SIGNAL_TAG | self.x.last_signal;
        let pa = self.spaces.real_phys(frame);
        if self.x.signals.insert_at(&mut self.spaces.obj_ram, object, SignalRec::new(n, badge), pa, Some(frame)).is_err() {
            let _ = self.spaces.free_frame(frame);
            return None;
        }
        Some(self.cap_authority.mint(ObjKind::Notification, object, Rights::WRITE))
    }

    // ═══════════════════════════════════════════ badged endpoints and signal slots as objects charged to a region (F6/F7-b) ═══════════════════════════════════════════

    /// How many badged-endpoint table entries exist, and whether one does.
    pub fn badged_endpoint_count(&self) -> usize {
        self.x.badged.len()
    }
    pub fn badged_endpoint_exists(&self, object: u64) -> bool {
        self.x.badged.contains_key(&self.spaces.obj_ram, &object)
    }
    /// The address of the frame a badged endpoint's two words are kept in: the frame a retype charged, or the allocator frame an entry made before the seal owns. `None` for no such entry.
    pub fn badged_endpoint_frame(&self, object: u64) -> Option<u64> {
        self.x.badged.addr_of(&self.spaces.obj_ram, object)
    }
    /// Whether the entry's record is in a frame a region was charged for (a retyped endpoint), not an allocator frame (one made before the seal).
    pub fn badged_endpoint_in_charged_frame(&self, object: u64) -> bool {
        self.x.badged.in_charged_frame(&self.spaces.obj_ram, object)
    }
    /// How many signal slots exist, and whether one does.
    pub fn signal_slot_count(&self) -> usize {
        self.x.signals.len()
    }
    pub fn signal_slot_exists(&self, object: u64) -> bool {
        self.x.signals.contains_key(&self.spaces.obj_ram, &object)
    }
    /// The address of the frame a signal slot's two words are kept in: the frame a retype charged, or the allocator frame a slot made before the seal owns. `None` for no such slot.
    pub fn signal_slot_frame(&self, object: u64) -> Option<u64> {
        self.x.signals.addr_of(&self.spaces.obj_ram, object)
    }
    /// Whether the slot's record is in a frame a region was charged for (a retyped slot), not an allocator frame.
    pub fn signal_slot_in_charged_frame(&self, object: u64) -> bool {
        self.x.signals.in_charged_frame(&self.spaces.obj_ram, object)
    }

    /// A table entry made by `retype`: always a NEW object (never shared with another `(target, badge)` pair), `None` when the target is gone, the table is full or the frame cannot hold the
    /// record. `frame_pa` is the physical address of the frame the retype charged: the entry's two words are written THERE (HEAP-1 unit 3).
    pub(crate) fn badged_insert_charged(&mut self, target: u64, badge: u64, frame_pa: u64) -> Option<u64> {
        if badge == 0 || !self.tasks.contains_key(&target) {
            return None;
        }
        if self.x.badged.len() >= MAX_BADGED_ENDPOINTS {
            self.lim.refused(crate::Limit::BadgedEndpoints);
            return None;
        }
        self.x.last_badged = self.x.last_badged.saturating_add(1);
        let o = BADGED_TAG | self.x.last_badged;
        self.x.badged.insert_at(&mut self.spaces.obj_ram, o, BadgedRec::new(target, badge), frame_pa, None).ok()?;
        Some(o)
    }

    /// A signal slot made by `retype`, `None` when the notification is gone, the badge is 0 or the table is full.
    pub(crate) fn signal_insert_charged(&mut self, n: u64, badge: u64, frame_pa: u64) -> Option<u64> {
        if badge == 0 || !self.x.notifs.contains_key(&n) || self.x.signals.len() >= MAX_SIGNAL_SLOTS {
            return None;
        }
        self.x.last_signal = self.x.last_signal.saturating_add(1);
        let s = SIGNAL_TAG | self.x.last_signal;
        self.x.signals.insert_at(&mut self.spaces.obj_ram, s, SignalRec::new(n, badge), frame_pa, None).ok()?;
        Some(s)
    }

    /// Remove signal slot `id` (its record is scrubbed) and give back the allocator frame it owned, if it owned one. `false` when there was no such slot.
    fn signal_remove_entry(&mut self, id: u64) -> bool {
        let owned = self.x.signals.owned_frame(&self.spaces.obj_ram, id);
        let gone = self.x.signals.remove_unchecked(&mut self.spaces.obj_ram, &id);
        if gone {
            if let Some(frame) = owned {
                let _ = self.spaces.free_frame(frame);
            }
        }
        gone
    }

    /// A signal slot's object is destroyed: the slot and the interrupt lines that signalled through it go.
    pub(crate) fn signal_slot_remove(&mut self, s: u64) {
        let _ = self.signal_remove_entry(s);
        self.x.irqs.retain(|_, cap| cap.object() != s);
    }

    /// **Retype a BADGED ENDPOINT out of region `ut`** (needs WRITE on it). The authority is the SOURCE: `from` must be a genuine, UNBADGED endpoint capability with GRANT (the right to hand out
    /// send rights to that task); a badge cannot be changed once set, so a badged source is `Invalid`. The new capability (kind Endpoint, WRITE only if `from` has it, rights at most
    /// `from`'s) names a table entry that is charged ONE frame to the region, is its own object (copies share it, a second retype does not), and dies with the region: the capability is then dead.
    /// `Invalid` for badge 0, a gone target or a badge on a badged source; `Exhausted` when the region or the table ([`MAX_BADGED_ENDPOINTS`]) is full; `Denied` without the authority.
    pub fn retype_badged_endpoint(&mut self, ut: &SealedCap, from: &SealedCap, badge: u64, rights: Rights) -> Result<SealedCap, ObjError> {
        let id = self.obj_cap(ut, Rights::WRITE, true)?;
        if !self.cap_ok(from, ObjKind::Endpoint, Rights::GRANT) {
            return Err(ObjError::Denied);
        }
        let Some((target, source_badge)) = self.endpoint_target(from.object()) else { return Err(ObjError::Denied) };
        if badge == 0 || source_badge != 0 || !self.tasks.contains_key(&target) {
            return Err(ObjError::Invalid);
        }
        let made = self.retype_in(id, RetypeKind::BadgedEndpoint { target, badge }, 1)?;
        let m = made.first().ok_or(ObjError::Invalid)?;
        // RETYPE-RIGHTS-CEILING-1: also never more than the untyped capability's rights (plant `plant_retype_no_ceiling`).
        let ceiling = if cfg!(feature = "plant_retype_no_ceiling") { Rights::ALL } else { ut.rights() };
        let granted = from.rights().intersection(rights).intersection(ceiling);
        Ok(self.cap_authority.mint(ObjKind::Endpoint, m.object, granted))
    }

    /// **Retype a SIGNAL SLOT out of region `ut`** (needs WRITE on it). The authority is WRITE on the notification OBJECT capability `notif` (the capability `retype` returned for a notification): the
    /// right to hand out signal rights to it. The new capability (kind Notification, WRITE) ORs `badge` into the notification; the slot is charged ONE frame, dies with the region (the
    /// capability is then dead) or with its notification. `Invalid` for badge 0 or a capability that is not a notification object, `Exhausted` when the region or [`MAX_SIGNAL_SLOTS`] is full.
    pub fn retype_signal_slot(&mut self, ut: &SealedCap, notif: &SealedCap, badge: u64) -> Result<SealedCap, ObjError> {
        let id = self.obj_cap(ut, Rights::WRITE, true)?;
        let nid = self.obj_cap(notif, Rights::WRITE, false)?;
        let Some(n) = self.notification_of_object(nid) else { return Err(ObjError::Invalid) };
        if badge == 0 {
            return Err(ObjError::Invalid);
        }
        let made = self.retype_in(id, RetypeKind::SignalSlot { notification: n, badge }, 1)?;
        let m = made.first().ok_or(ObjError::Invalid)?;
        // RETYPE-RIGHTS-CEILING-1: WRITE on the region was required above, so the ceiling keeps WRITE; stated for the rule's sake (plant `plant_retype_no_ceiling`).
        let ceiling = if cfg!(feature = "plant_retype_no_ceiling") { Rights::ALL } else { ut.rights() };
        Ok(self.cap_authority.mint(ObjKind::Notification, m.object, Rights::WRITE.intersection(ceiling)))
    }

    /// **Mint the authority over interrupt line `line`** (kind Device, object = [`irq_line_object`]`(line)`: the line in its OWN id range, never the raw number). WRITE binds /
    /// unbinds it.
    ///
    /// The raw line number used to be the object id, in the same id space as every other object: line 0 IS `SCHEDULE_OBJECT` (so the reserved-authority rule stripped the rights of
    /// the first interrupt line of every domain host, and `dom_ipc_proof --uefi --scenario irq` failed on main), and line N equals task N, endpoint N and notification N, so
    /// `revoke_object_caps(N)` (which withdraws every kind that has an epoch slot for `N`) stripped line N whenever task N died. Now the id is `IRQ_LINE_BASE | line`, disjoint from
    /// every other range (`tests/object_ranges.rs`).
    ///
    /// A `line` outside the range ([`IRQ_LINE_LIMIT`]) is not an interrupt line: the capability is minted over the raw number with NO rights, so this generic mint cannot be used to
    /// obtain an authority (unit hv_mint; the IOMMU authority was F10 / IOMMU-TITAN-1: its object id is far above the limit).
    pub fn sealed_irq_cap(&self, line: u64, rights: Rights) -> SealedCap {
        let Some(object) = irq_line_object(line) else { return self.cap_authority.mint(ObjKind::Device, line, Rights::from_bits_truncate(0)) };
        // F18: once `seal_irq_minting` ran, no generic mint confers authority over a line: an IRQHandler (from the IRQControl capability) is the only route
        let rights = if self.x.irqctl.mint_sealed() { Rights::from_bits_truncate(0) } else { rights };
        self.cap_authority.mint(ObjKind::Device, object, rights)
    }

    /// The live notification a wait capability names, if the capability is genuine, has READ and is tagged as a wait capability.
    fn wait_target(&self, cap: &SealedCap) -> Option<u64> {
        if !self.cap_ok(cap, ObjKind::Notification, Rights::READ) || cap.object() & TAG_MASK != NOTIF_TAG {
            return None;
        }
        let n = cap.object() & !TAG_MASK;
        self.x.notifs.contains_key(&n).then_some(n)
    }

    /// The `(notification, badge)` a signal capability raises, if it is genuine, has WRITE, is tagged as a signal capability and its
    /// notification still exists.
    pub(crate) fn signal_target(&self, cap: &SealedCap) -> Option<(u64, u64)> {
        if !self.cap_ok(cap, ObjKind::Notification, Rights::WRITE) || cap.object() & TAG_MASK != SIGNAL_TAG {
            return None;
        }
        let r = self.x.signals.get(&self.spaces.obj_ram, &cap.object())?;
        let (n, badge) = (r.a, r.b);
        self.x.notifs.contains_key(&n).then_some((n, badge))
    }

    /// OR `badge` into notification `n`, wake the first task waiting on it, and wake the task it is bound to.
    pub(crate) fn raise(&mut self, n: u64, badge: u64) {
        let Some(word) = self.nf_get(n, NW_WORD) else { return };
        self.nf_set(n, NW_WORD, word | badge);
        let waiter = self.nq_pop(n); // the oldest waiter leaves the queue (its `waiting_notif` is cleared with its links)
        let bound = self.nf_get(n, NW_BOUND).and_then(dec_task);
        if let Some(w) = waiter {
            // a task blocked in the GATE's `wait` is handed the word directly (the resume returns it): nobody can take it between the signal and the wake
            // (IPC-GATE-STATE-1: the mark is in the task's own gate piece, rewritten in place)
            if matches!(self.gate_of(w).gate_wait, Some(None)) {
                let word = self.nf_take_word(n).unwrap_or(0);
                let _ = gate_upd!(self, w, |g| g.gate_wait = Some(Some(if cfg!(feature = "plant_notif_wait_lost_word") { 0 } else { word })));
            }
            self.wake_task(w);
            self.sc_lend_notification(n, w); // a passive waiter runs on the notification's context (F10 MCS 4/n)
        }
        if let Some(b) = bound {
            self.wake_task(b);
            self.sc_lend_notification(n, b);
        }
    }

    /// **SIGNAL** (sel4test BIND000x): OR the capability's badge into its notification. `Denied` for a capability that is not a genuine
    /// signal capability; `Invalid` for an unknown signaller. Never blocks.
    pub fn signal(&mut self, caller: u64, cap: &SealedCap) -> SysResult {
        let Some((n, badge)) = self.signal_target(cap) else { return SysResult::Denied };
        if !self.tasks.contains_key(&caller) {
            return SysResult::Invalid;
        }
        self.raise(n, badge);
        SysResult::Ok(0)
    }

    /// **WAIT** on a notification. With a pending word: `Ok(word)` (never 0) and the word clears. With none: the task BLOCKS (it is held,
    /// woken only by a signal) and the answer is `WouldBlock`; after the wake it calls `wait` again and collects the word. `Denied` for a
    /// capability that is not a genuine wait capability; `Invalid` for an unknown notification or task.
    pub fn wait(&mut self, who: u64, cap: &SealedCap) -> SysResult {
        if !self.cap_ok(cap, ObjKind::Notification, Rights::READ) || cap.object() & TAG_MASK != NOTIF_TAG {
            return SysResult::Denied;
        }
        let n = cap.object() & !TAG_MASK;
        if !self.tasks.contains_key(&who) || !self.x.notifs.contains_key(&n) {
            return SysResult::Invalid;
        }
        if let Some(word) = self.nf_take_word(n) {
            return SysResult::Ok(word);
        }
        if !self.nq_push(n, who) {
            return SysResult::Invalid;
        }
        if let Some(t) = self.tasks.get_mut(&who) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.runnable = false);
        }
        self.sc_release_notification(who); // it waits again: a notification context it ran on goes back (F10 MCS 4/n)
        SysResult::WouldBlock
    }

    /// **WAIT by pointer** (DISPATCH-1, seL4 Wait): the capability `(cptr, depth)` names in `who`'s own CSpace must be a NOTIFICATION capability with READ. With a pending word: `Ok(word)` (never 0), and
    /// the word clears. With none the task BLOCKS and the answer is `WouldBlock`: the signal that wakes it hands it the word, which [`Kernel::gate_wait_take`] returns at the resume. `Denied` for
    /// anything else, `Invalid` for an unknown task, a task that is already held, or a notification that no longer exists.
    pub fn cs_wait(&mut self, who: u64, cptr: u64, depth: u8) -> SysResult {
        let n = match self.cs_cap(who, cptr, depth) {
            Ok((ObjKind::Notification, n, rights, _)) if rights.contains(Rights::READ) || cfg!(feature = "plant_notif_wait_no_read_check") => n,
            _ => return SysResult::Denied,
        };
        if !self.tasks.contains_key(&who) || !self.x.notifs.contains_key(&n) {
            return SysResult::Invalid;
        }
        let idle = self.tasks.get(&who).is_some_and(|t| t.ipc_call(&self.spaces.obj_ram).call == CallState::Idle && !t.is_held(&self.spaces.obj_ram));
        if let Some(word) = self.nf_take_word(n) {
            return SysResult::Ok(word);
        }
        if !idle {
            return SysResult::Invalid; // a task that is already held cannot also wait
        }
        if !self.nq_push(n, who) {
            return SysResult::Invalid;
        }
        if let Some(t) = self.tasks.get_mut(&who) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.runnable = false);
        }
        // PLANT (feature `plant_f29_gate_wait_unrecorded`): the blocked wait is not recorded, so a signal finds no entry to hand the word to and the waiter resumes without it
        #[cfg(not(feature = "plant_f29_gate_wait_unrecorded"))]
        let _ = gate_upd!(self, who, |g| g.gate_wait = Some(None));
        self.sc_release_notification(who);
        SysResult::WouldBlock
    }

    /// DISPATCH-1: `task` is being resumed from a gate `wait`: the word a signal handed it, or `Err(())` when the wait ended without one (its notification was destroyed). `None` for a task that was not waiting.
    pub(crate) fn gate_wait_take(&mut self, task: u64) -> Option<Result<u64, ()>> {
        gate_upd!(self, task, |g| g.gate_wait.take()).flatten().map(|w| w.ok_or(()))
    }

    /// **BIND by pointer** (DISPATCH-1, seL4 TCB_BindNotification): `task_cptr` must name a TASK capability with WRITE and `wait_cptr` a NOTIFICATION capability with READ, both in `caller`'s own CSpace
    /// at `depth`. One each way, as [`Kernel::bind_notification`]: `Invalid` when either side is already bound. `Denied` for a missing or insufficient capability.
    pub fn cs_bind_notification(&mut self, caller: u64, task_cptr: u64, wait_cptr: u64, depth: u8) -> SysResult {
        let task = match self.cs_cap(caller, task_cptr, depth) {
            Ok((ObjKind::Task, t, rights, _)) if rights.contains(Rights::WRITE) || cfg!(feature = "plant_notif_bind_no_write_check") => t,
            _ => return SysResult::Denied,
        };
        let n = match self.cs_cap(caller, wait_cptr, depth) {
            Ok((ObjKind::Notification, n, rights, _)) if rights.contains(Rights::READ) => n,
            _ => return SysResult::Denied,
        };
        let free_task = self.tasks.get(&task).is_some_and(|t| t.x(&self.spaces.obj_ram).bound.is_none());
        let free_notif = self.nf_peek(n, NW_BOUND) == Some(0);
        let Some(stored) = enc_task(task) else { return SysResult::Invalid };
        if !free_task || !free_notif {
            return SysResult::Invalid;
        }
        if let Some(t) = self.tasks.get_mut(&task) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.bound = Some(n));
        }
        self.nf_set(n, NW_BOUND, stored);
        SysResult::Ok(0)
    }

    /// **UNBIND by pointer**: `task_cptr` names a TASK capability with WRITE in `caller`'s CSpace; its bound notification is released. `Invalid` when nothing is bound.
    pub fn cs_unbind_notification(&mut self, caller: u64, task_cptr: u64, depth: u8) -> SysResult {
        match self.cs_cap(caller, task_cptr, depth) {
            Ok((ObjKind::Task, t, rights, _)) if rights.contains(Rights::WRITE) => {
                let Some(n) = self.tasks.get_mut(&t).and_then(|x| x.update_x(&mut self.spaces.obj_ram, |p| p.bound.take())) else { return SysResult::Invalid };
                self.nf_set(n, NW_BOUND, 0);
                SysResult::Ok(0)
            }
            _ => SysResult::Denied,
        }
    }

    /// **BIND** notification (named by its wait capability) to a task (named by a Task capability with WRITE). One each way: `Invalid` if the
    /// task already has a bound notification or the notification already has a bound task. `Denied` for a missing / insufficient capability.
    pub fn bind_notification(&mut self, task_cap: &SealedCap, wait_cap: &SealedCap) -> SysResult {
        if !self.cap_ok(task_cap, ObjKind::Task, Rights::WRITE) {
            return SysResult::Denied;
        }
        let Some(n) = self.wait_target(wait_cap) else { return SysResult::Denied };
        let task = task_cap.object();
        let free_task = self.tasks.get(&task).is_some_and(|t| t.x(&self.spaces.obj_ram).bound.is_none());
        let free_notif = self.nf_peek(n, NW_BOUND) == Some(0);
        let Some(stored) = enc_task(task) else { return SysResult::Invalid };
        if !free_task || !free_notif {
            return SysResult::Invalid;
        }
        if let Some(t) = self.tasks.get_mut(&task) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.bound = Some(n));
        }
        self.nf_set(n, NW_BOUND, stored);
        SysResult::Ok(0)
    }

    /// **UNBIND** the task's notification (the binding can then be passed to another task). `Invalid` when nothing is bound.
    pub fn unbind_notification(&mut self, task_cap: &SealedCap) -> SysResult {
        if !self.cap_ok(task_cap, ObjKind::Task, Rights::WRITE) {
            return SysResult::Denied;
        }
        let Some(n) = self.tasks.get_mut(&task_cap.object()).and_then(|t| t.update_x(&mut self.spaces.obj_ram, |p| p.bound.take())) else { return SysResult::Invalid };
        self.nf_set(n, NW_BOUND, 0);
        SysResult::Ok(0)
    }

    /// **BIND an interrupt line to a signal capability.** Needs the line's Device capability with WRITE and a genuine signal capability.
    /// `Invalid` if the line is already bound. This is how a hardware IRQ reaches a ring-3 driver domain.
    pub fn bind_irq(&mut self, irq_cap: &SealedCap, signal_cap: &SealedCap) -> SysResult {
        let Some(line) = irq_cap_line(irq_cap) else { return SysResult::Denied };
        if !self.cap_ok(irq_cap, ObjKind::Device, Rights::WRITE) || self.signal_target(signal_cap).is_none() {
            return SysResult::Denied;
        }
        if self.x.irqs.contains_key(&line) {
            return SysResult::Invalid;
        }
        // F29: the table is fixed-capacity; a NEW line past MAX_IRQ_BINDINGS is a named, counted refusal and nothing is bound (the refused entry comes back in `Full`, never lost).
        match self.x.irqs.insert(line, *signal_cap) {
            Ok(_) => SysResult::Ok(0),
            Err(_full) => {
                self.lim.refused(crate::Limit::IrqBindings);
                SysResult::WouldBlock
            }
        }
    }

    /// Release an interrupt line. `Invalid` if it was not bound.
    pub fn unbind_irq(&mut self, irq_cap: &SealedCap) -> SysResult {
        let Some(line) = irq_cap_line(irq_cap) else { return SysResult::Denied };
        if !self.cap_ok(irq_cap, ObjKind::Device, Rights::WRITE) {
            return SysResult::Denied;
        }
        if self.x.irqs.remove(&line).is_some() { SysResult::Ok(0) } else { SysResult::Invalid }
    }

    /// **The interrupt on `line` fired** (the kernel's trap path calls this): signal the notification the line is bound to. `true` if a
    /// signal was raised; `false` for an unbound line, or one whose signal capability was revoked (that binding is dropped).
    pub fn irq_fired(&mut self, line: u64) -> bool {
        if let Some(delivered) = self.irq_fired_handler(line) {
            return delivered; // a line owned by an IRQHandler: masked after a delivery until acknowledged (F18)
        }
        let Some(cap) = self.x.irqs.get(&line).copied() else { return false };
        match self.signal_target(&cap) {
            Some((n, badge)) => {
                self.raise(n, badge);
                true
            }
            None => {
                self.x.irqs.remove(&line);
                false
            }
        }
    }

    /// Is interrupt line `line` bound?
    pub fn irq_bound(&self, line: u64) -> bool {
        self.x.irqs.contains_key(&line) || self.irq_handler_bound(line)
    }

    /// The notification `task` is bound to.
    pub fn bound_notification(&self, task: u64) -> Option<u64> {
        self.tasks.get(&task).and_then(|t| t.x(&self.spaces.obj_ram).bound)
    }

    /// The pending (not yet collected) badge word of notification `n`. Read-only.
    pub fn notification_word(&self, n: u64) -> Option<u64> {
        self.nf_peek(n, NW_WORD)
    }

    /// **The PHYSICAL address of the frame notification `n`'s state lives in** (F6/F7-g): its charged frame for a retyped notification. Its first four words are the pending word,
    /// the bound task (+1), and the waiter queue's head and tail (+1). Read-only, for the tests that read that frame through the memory they attached.
    pub fn notification_frame(&self, n: u64) -> Option<u64> {
        self.x.notifs.get(&n).map(|&f| self.spaces.real_phys(f))
    }

    /// How many notifications exist.
    pub fn notification_count(&self) -> usize {
        self.x.notifs.len()
    }

    /// Is `task` blocked waiting on a notification?
    pub fn is_waiting_notification(&self, task: u64) -> bool {
        self.tasks.get(&task).is_some_and(|t| t.x(&self.spaces.obj_ram).waiting_notif.is_some())
    }
}

// ═══════════════════════════════════════ #3 fault delivery to a handler in another address space ═══════════════════════════════════════
//
// FACTS the design follows:
//   * a task that FAULTS (a page fault, an unknown system call, an undefined instruction -- raised by the kernel's trap path through
//     [`Kernel::raise_fault`]) is SUSPENDED, never left running and never half-running: it is not dispatched, and neither a message nor a
//     plain wakeup resumes it;
//   * its FAULT MESSAGE (which task, what kind, the address or number, the instruction pointer) is queued at the task's registered HANDLER,
//     which may live in a different address space; the handler is handed a one-shot reply capability for it, exactly as for a call;
//   * the handler ENDS the suspension one of two ways: it REPLIES (the task resumes and can read the resume word it was answered with) or
//     it RESTARTS the task (needs a Task capability with WRITE; the reply capability dies with the suspension); either way the task runs again;
//   * with NO handler registered the faulting task is killed (the platform's behaviour before this existed, now explicit and reported);
//   * a handler that exits strands nobody: every task suspended waiting on it is killed, and tasks it was registered for lose the
//     registration, so a later fault of theirs is a kill rather than a message to a dead endpoint;
//   * registering a handler needs authority over the faulting task (Task capability, WRITE) and the right to send to the handler
//     (endpoint capability, WRITE).

/// What kind of fault a task took.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultKind {
    /// A read of an unmapped or unreadable address.
    PageRead,
    /// A write to an unmapped or read-only address.
    PageWrite,
    /// An instruction fetch from an unmapped or non-executable address.
    PageExec,
    /// A system call number the kernel does not know.
    UnknownSyscall,
    /// An instruction the CPU cannot decode.
    UndefinedInstruction,
    /// Any other CPU exception taken at user level (general protection, stack fault, divide error ...): `addr` carries the exception VECTOR.
    CpuException,
    /// A VM-EXIT of a VCPU bound to the faulting task (B14, HYPERVISOR-PLACE-1): `addr` carries the basic exit reason, `ip` the guest RIP; the qualification, the
    /// guest-physical address and the registers are read with the VCPU capability (`vcpu_exit_info`, `vcpu_regs`).
    VmExit,
    /// F10 TIMEOUT FAULT (seL4 MCS `TimeoutFault`): the task's scheduling context ran out of budget while the task has a TIMEOUT HANDLER. `addr` carries the scheduling-context id,
    /// `ip` its budget. Delivered to the timeout handler (never the fault handler); the task is suspended until the handler replies or restarts it, and then runs again when its
    /// refills come back (a reply does not grant time: only `configure_sched_context` does).
    Timeout,
}

impl FaultKind {
    /// The word a fault message carries for this kind (stable once shipped).
    pub const fn code(self) -> u64 {
        match self {
            FaultKind::PageRead => 1,
            FaultKind::PageWrite => 2,
            FaultKind::PageExec => 3,
            FaultKind::UnknownSyscall => 4,
            FaultKind::UndefinedInstruction => 5,
            FaultKind::CpuException => 6,
            FaultKind::VmExit => 7,
            FaultKind::Timeout => 8,
        }
    }
}

/// A fault report: the kind, the faulting address (or the unknown syscall number), and the instruction pointer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fault {
    pub kind: FaultKind,
    pub addr: u64,
    pub ip: u64,
}

/// What [`Kernel::raise_fault`] did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultDisposition {
    /// The task is suspended and its fault message is queued at this handler.
    Delivered { handler: u64 },
    /// No (live) handler: the task was killed.
    Killed,
    /// No such task, or it is not running (blocked in a call, waiting on a notification, or already suspended by a fault): nothing happened.
    NotRunning,
}

/// F10 timeout faults (seL4 MCS): the timeout handler, the charge that notices an exhausted budget, and the delivery.
impl Kernel {
    /// **Register `handler_ep`'s task as the TIMEOUT HANDLER of the task `task_cap` names** (F10, seL4 `TCB_SetTimeoutEndpoint`): both capabilities need WRITE, as for the fault
    /// handler. From now on, when the task's scheduling context runs out of budget, the next scheduling decision suspends the task and reports a [`FaultKind::Timeout`] to it.
    /// `Invalid` for a task that names itself, or an unknown task or handler.
    pub fn set_timeout_handler(&mut self, task_cap: &SealedCap, handler_ep: &SealedCap) -> SysResult {
        if !self.cap_ok(task_cap, ObjKind::Task, Rights::WRITE) || !self.cap_ok(handler_ep, ObjKind::Endpoint, Rights::WRITE) {
            return SysResult::Denied;
        }
        let (task, handler) = (task_cap.object(), handler_ep.object());
        if task == handler || !self.tasks.contains_key(&handler) {
            return SysResult::Invalid;
        }
        match self.tasks.get_mut(&task) {
            Some(t) => {
                t.update_x(&mut self.spaces.obj_ram, |p| p.timeout_handler = Some(handler));
                SysResult::Ok(0)
            }
            None => SysResult::Invalid,
        }
    }

    /// Remove the task's timeout handler (an exhausted budget then only throttles it). `Invalid` when none is registered.
    pub fn clear_timeout_handler(&mut self, task_cap: &SealedCap) -> SysResult {
        if !self.cap_ok(task_cap, ObjKind::Task, Rights::WRITE) {
            return SysResult::Denied;
        }
        match self.tasks.get_mut(&task_cap.object()).and_then(|t| t.update_x(&mut self.spaces.obj_ram, |p| p.timeout_handler.take())) {
            Some(_) => SysResult::Ok(0),
            None => SysResult::Invalid,
        }
    }

    /// The task registered to handle `task`'s timeout faults.
    pub fn timeout_handler_of(&self, task: u64) -> Option<u64> {
        self.tasks.get(&task).and_then(|t| t.x(&self.spaces.obj_ram).timeout_handler)
    }

    /// **Charge one dispatch to `task`'s scheduling context** (every dispatch path calls this), and note a timeout fault when the charge spent the last of the budget of a task that has
    /// a timeout handler.
    pub(crate) fn sc_charge_task(&mut self, task: u64) {
        self.o.sc_charge(&mut self.spaces.obj_ram, task);
        let has_handler = self.tasks.get(&task).is_some_and(|t| t.x(&self.spaces.obj_ram).timeout_handler.is_some());
        if has_handler && self.sched_context_remaining(task) == Some(0) {
            self.x.timeout_due = Some(task);
        }
    }

    /// **Deliver the pending timeout fault** (the first act of every scheduling decision): the task the last dispatch drove out of budget is suspended and its
    /// [`FaultKind::Timeout`] reported to its timeout handler, if the task is still out of budget, not already held, and the handler lives. A handler that is gone is no handler:
    /// the task is only throttled (unlike a fault, a timeout never kills). `Some(handler)` when a fault was delivered.
    #[inline(never)]
    pub(crate) fn deliver_timeout_fault(&mut self) -> Option<u64> {
        let task = self.x.timeout_due.take()?;
        let t = self.tasks.get(&task)?;
        if t.is_held(&self.spaces.obj_ram) {
            return None;
        }
        let handler = t.x(&self.spaces.obj_ram).timeout_handler.filter(|h| self.tasks.contains_key(h))?;
        if self.sched_context_remaining(task) != Some(0) {
            return None;
        }
        let sid = self.sched_context_of_task(task)?;
        let budget = self.sched_context_budget(sid).unwrap_or(0);
        // F29 WCET-SCHED (WCET-TIMEOUT-NOKILL-1): a timeout NEVER kills (this function's own doc). The report that cannot be recorded (the reply-id sequence is spent, or the task already holds a reply
        // slot) leaves the task throttled -- its budget is spent, so no dispatch path picks it -- and does NOT retire it: retirement walks every table and was reached from every scheduling decision.
        // PLANT (`plant_f29_timeout_kills_on_unrecordable`): the old behaviour, the retire on a failed record.
        if self.suspend_on_fault(task, Fault { kind: FaultKind::Timeout, addr: sid, ip: budget }, handler) {
            Some(handler)
        } else {
            if cfg!(feature = "plant_f29_timeout_kills_on_unrecordable") {
                self.retire_task(task);
            }
            None
        }
    }
}

impl Kernel {
    /// **Register `handler_ep`'s task as the fault handler of the task `task_cap` names.** Needs a Task capability with WRITE over the
    /// faulting task and an Endpoint capability with WRITE over the handler (`Denied` otherwise). `Invalid` for an unknown task or
    /// handler, or a task made its own handler (it could never run to handle itself). Replaces an earlier registration.
    pub fn set_fault_handler(&mut self, task_cap: &SealedCap, handler_ep: &SealedCap) -> SysResult {
        if !self.cap_ok(task_cap, ObjKind::Task, Rights::WRITE) || !self.cap_ok(handler_ep, ObjKind::Endpoint, Rights::WRITE) {
            return SysResult::Denied;
        }
        let (task, handler) = (task_cap.object(), handler_ep.object());
        if task == handler || !self.tasks.contains_key(&handler) {
            return SysResult::Invalid;
        }
        match self.tasks.get_mut(&task) {
            Some(t) => {
                t.update_x(&mut self.spaces.obj_ram, |p| p.fault_handler = Some(handler));
                SysResult::Ok(0)
            }
            None => SysResult::Invalid,
        }
    }

    /// Remove the task's fault handler (a later fault of the task kills it). `Invalid` when none is registered.
    pub fn clear_fault_handler(&mut self, task_cap: &SealedCap) -> SysResult {
        if !self.cap_ok(task_cap, ObjKind::Task, Rights::WRITE) {
            return SysResult::Denied;
        }
        match self.tasks.get_mut(&task_cap.object()).and_then(|t| t.update_x(&mut self.spaces.obj_ram, |p| p.fault_handler.take())) {
            Some(_) => SysResult::Ok(0),
            None => SysResult::Invalid,
        }
    }

    /// The task registered to handle `task`'s faults.
    pub fn fault_handler_of(&self, task: u64) -> Option<u64> {
        self.tasks.get(&task).and_then(|t| t.x(&self.spaces.obj_ram).fault_handler)
    }

    /// **THE KERNEL'S TRAP PATH REPORTS A FAULT.** See [`FaultDisposition`]. The fault message reaches the handler through
    /// [`Kernel::receive`] as [`Received::Fault`].
    pub fn raise_fault(&mut self, task: u64, fault: Fault) -> FaultDisposition {
        let Some(t) = self.tasks.get(&task) else { return FaultDisposition::NotRunning };
        if t.is_held(&self.spaces.obj_ram) {
            return FaultDisposition::NotRunning;
        }
        // A handler that is gone is no handler: the faulting task is killed. A handler whose inbox is FULL is still a handler: the report does not use the inbox.
        let Some(handler) = t.x(&self.spaces.obj_ram).fault_handler.filter(|h| self.tasks.contains_key(h)) else {
            self.retire_task(task);
            return FaultDisposition::Killed;
        };
        self.report_fault_to(task, fault, handler)
    }

    /// Suspend `task` on `fault` and report it to `handler` through a fault reply slot (the caller checked that the task is not held and the handler lives).
    fn report_fault_to(&mut self, task: u64, fault: Fault, handler: u64) -> FaultDisposition {
        if !self.suspend_on_fault(task, fault, handler) {
            self.retire_task(task); // a fault that cannot be recorded is not survivable (a TIMEOUT is: see `deliver_timeout_fault`)
            return FaultDisposition::Killed;
        }
        FaultDisposition::Delivered { handler }
    }

    /// Record `fault` of `task` in a reply slot for `handler`, suspend the task and wake the handler: `true` when it was recorded. `false` -- no slot recorded and the task untouched -- when no reply id can be minted (the
    /// caller does not fit 32 bits or the sequence is spent) or the task already holds a reply slot. Never retires anything: the caller decides what an unrecordable report means.
    fn suspend_on_fault(&mut self, task: u64, fault: Fault, handler: u64) -> bool {
        let Some(id) = self.new_reply_id(task) else {
            return false;
        };
        if !self.reply_insert(id, handler, false, true, false) {
            return false;
        }
        if let Some(t) = self.tasks.get_mut(&task) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.fault = Some(fault));
            t.update_x(&mut self.spaces.obj_ram, |p| p.resume = None);
            t.update_core(&mut self.spaces.obj_ram, |p| p.runnable = false);
        }
        self.wake_receiver(handler);
        true
    }

    /// The oldest fault report `who` (a handler) has not read yet: reports are read in the order the faults happened (reply ids only grow), before the queue.
    pub(crate) fn pending_fault_of(&self, who: u64) -> Option<u64> {
        // The OLDEST unread report: the smallest reply id (the sequence is the high half). A counted walk over the task table (at most MAX_TASKS rows), not an iterator adaptor.
        let mut oldest: Option<u64> = None;
        let mut rows = self.tasks.values();
        while let Some(t) = rows.next() {
            if let Some(s) = t.ipc_call(&self.spaces.obj_ram).reply.as_ref() {
                if s.fault && !s.reported && s.receiver == who && oldest.is_none_or(|o| s.id() < o) {
                    oldest = Some(s.id());
                }
            }
        }
        oldest
    }

    /// **RESTART a fault-suspended task** (needs a Task capability with WRITE over it): its suspension ends, the reply capability for its
    /// fault dies (and an unread fault message is taken back out of the handler's queue), and it runs again. `Invalid` for a task that is
    /// not suspended by a fault.
    pub fn restart_task(&mut self, task_cap: &SealedCap) -> SysResult {
        if !self.cap_ok(task_cap, ObjKind::Task, Rights::WRITE) {
            return SysResult::Denied;
        }
        let task = task_cap.object();
        if self.tasks.get(&task).is_none_or(|t| t.x(&self.spaces.obj_ram).fault.is_none()) {
            return SysResult::Invalid;
        }
        let own_fault = self.tasks.get(&task).and_then(|t| t.ipc_call(&self.spaces.obj_ram).reply).filter(|s| s.fault).map(|s| s.id());
        if let Some(r) = own_fault {
            self.drop_reply_slot(r);
        }
        if let Some(t) = self.tasks.get_mut(&task) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.fault = None);
            t.update_x(&mut self.spaces.obj_ram, |p| p.resume = None);
            t.update_x(&mut self.spaces.obj_ram, |p| p.restarts = p.restarts.saturating_add(1));
        }
        self.wake_task(task);
        SysResult::Ok(0)
    }

    /// End a fault suspension by a REPLY: record the resume word and wake the task.
    fn resume_faulted(&mut self, task: u64, word: u64) {
        if let Some(t) = self.tasks.get_mut(&task) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.fault = None);
            t.update_x(&mut self.spaces.obj_ram, |p| p.resume = Some(word));
        }
        self.wake_task(task);
    }

    /// The fault `task` is currently suspended by.
    pub fn faulted(&self, task: u64) -> Option<Fault> {
        self.tasks.get(&task).and_then(|t| t.x(&self.spaces.obj_ram).fault)
    }

    /// How many times `task` has been restarted by its supervisor.
    pub fn restarts(&self, task: u64) -> u64 {
        self.tasks.get(&task).map_or(0, |t| t.x(&self.spaces.obj_ram).restarts)
    }

    /// Collect the word a handler's reply resumed `task` with.
    pub fn take_fault_resume(&mut self, task: u64) -> Option<u64> {
        self.tasks.get_mut(&task).and_then(|t| t.update_x(&mut self.spaces.obj_ram, |p| p.resume.take()))
    }

    /// Remove reply slot `r` and take its queued, unread message (call or fault report) back out of the receiver's inbox.
    fn drop_reply_slot(&mut self, r: u64) {
        if let Some(slot) = self.reply_remove(&r) {
            if slot.donated != 0 {
                self.sc_return(Self::sc_id(slot.donated), slot.receiver, slot.caller());
            }
            self.cap_authority.release_object(ObjKind::Endpoint, REPLY_BASE | r); // death of a reply object: free its epoch slot (`epochs.rs`)
            if let Some(t) = self.tasks.get_mut(&slot.receiver) {
                t.inbox_remove_reply(&mut self.spaces.obj_ram, r);
            }
        }
    }
}

// ═══════════════════════════════════════ F14: the IPC FAST PATH for call and replyRecv ═══════════════════════════════════════
//
// seL4's fastpath is a hand-optimised path for the COMMON case (a word message, no capabilities, a receiver that is waiting) that must be observably identical to the
// slow path: it is an optimisation, never a different semantics. Here the SLOW path (`call`, `reply_recv`) is the specification; a fast variant takes the straight-line
// route ONLY when every precondition of the common case holds and otherwise hands the whole request to the slow path (so every refusal, and every unusual case, is
// produced by one place). What the fast path skips: the transfer check and the capability copy (there are no capabilities), the O(inbox) room scan (an EMPTY inbox
// has room by definition), the donated-context return (a fast reply is only taken when nothing was donated) and the second capability verification. The property is
// DIFFERENTIAL: `tests/fastpath.rs` runs every operation sequence of a stated domain on two kernels, one through the slow path and one through the fast path, and
// compares results, the server's queue, both clients' state and the scheduler's whole state after every step.
impl Kernel {
    /// **CALL, fast path** (a word message). Takes the straight-line route when: the endpoint capability verifies with WRITE and names a live task other than the caller, the
    /// caller is idle and free to run, and the receiver's inbox is EMPTY. Otherwise it is exactly [`Kernel::call`] with no capabilities. The effects are those of
    /// `call_to`, in the same order.
    pub fn call_fast(&mut self, caller: u64, ep: &SealedCap, msg: u64) -> SysResult {
        if self.cap_ok(ep, ObjKind::Endpoint, Rights::WRITE) {
            if let Some((target, badge)) = self.endpoint_target(ep.object()) {
                return self.call_to(caller, target, badge, ep.allows(Rights::GRANT), msg, &[], XferList::EMPTY, true);
            }
        }
        self.x.fast_fell_back = self.x.fast_fell_back.saturating_add(1);
        self.call(caller, ep, msg, &[])
    }

    /// The straight-line REPLY route, shared by [`Kernel::reply_recv_fast`] and the gate's fast reply: when `reply_cap` verifies as a reply capability, its slot is live, was issued to
    /// `who`, is a CALL (not a fault report) and carries no donated scheduling context, finish the caller's call with the word `msg` and return `true`. Otherwise do nothing and return
    /// `false` (the slow path then produces the refusal).
    fn fast_reply_route(&mut self, who: u64, reply_cap: &SealedCap, msg: u64) -> bool {
        if !(self.cap_ok(reply_cap, ObjKind::Endpoint, Rights::WRITE) && reply_cap.object() & REPLY_BASE != 0) {
            return false;
        }
        let id = reply_cap.object() & !REPLY_BASE;
        match self.reply_get(&id) {
            Some(slot) if slot.receiver == who && !slot.fault && slot.donated == 0 => {
                self.x.fast_taken = self.x.fast_taken.saturating_add(1);
                self.reply_remove(&id);
                #[cfg(not(feature = "plant_reply_epoch_leak"))]
                self.cap_authority.release_object(ObjKind::Endpoint, REPLY_BASE | id); // consumed: free the epoch slot
                self.finish_call(slot.caller(), CallResult::Replied { msg, caps: CapList::EMPTY });
                true
            }
            _ => false,
        }
    }

    /// **CALL by pointer, fast path** (the gate's `call`): the capability `(cptr, depth)` names in `caller`'s CSpace must be an ENDPOINT capability with WRITE, exactly as for
    /// [`Kernel::cs_call`]; a word message to a waiting receiver takes the straight-line route, anything else is `cs_call` itself (so every refusal comes from one place).
    pub fn cs_call_fast(&mut self, caller: u64, cptr: u64, depth: u8, msg: u64) -> SysResult {
        if !self.x.gate_force_slow {
            if let Ok((ObjKind::Endpoint, target, rights, badge)) = self.cs_cap(caller, cptr, depth) {
                if rights.contains(Rights::WRITE) {
                    return self.call_to(caller, target, badge, rights.contains(Rights::GRANT), msg, &[], XferList::EMPTY, true);
                }
            }
            self.x.fast_fell_back = self.x.fast_fell_back.saturating_add(1);
        }
        self.cs_call(caller, cptr, depth, msg, &[])
    }

    /// **REPLY (word), fast path** (the gate's `reply`): [`Kernel::reply`] with no capabilities, taking the straight-line route when the slot is eligible.
    pub fn reply_word_fast(&mut self, who: u64, reply_cap: &SealedCap, msg: u64) -> SysResult {
        if !self.x.gate_force_slow {
            if self.fast_reply_route(who, reply_cap, msg) {
                return SysResult::Ok(0);
            }
            self.x.fast_fell_back = self.x.fast_fell_back.saturating_add(1);
        }
        self.reply(who, reply_cap, msg, &[])
    }

    /// F14 test seam: route the gate's call and reply through the SLOW path always (the specification the differential tests compare against).
    pub fn set_gate_force_slow(&mut self, slow: bool) {
        self.x.gate_force_slow = slow;
    }

    /// **REPLY-AND-RECEIVE, fast path** (a word reply). Takes the straight-line route when: `ep` is a READ capability over the replier's own endpoint, `reply_cap` verifies as a
    /// reply capability, its slot is live, was issued to the replier, is a CALL (not a fault report) and carries no donated scheduling context. Otherwise it is exactly
    /// [`Kernel::reply_recv`] with no capabilities. The effects are those of `reply` then `receive`, in the same order.
    pub fn reply_recv_fast(&mut self, who: u64, reply_cap: &SealedCap, msg: u64, ep: &SealedCap) -> Result<Received, SysResult> {
        if self.cap_ok(ep, ObjKind::Endpoint, Rights::READ) && ep.object() == who && self.fast_reply_route(who, reply_cap, msg) {
            // No `sc_return` and no `sc_donate_pending` here: the eligibility test (`donated == 0`) is what carries that guarantee. The slow path's second call is a no-op
            // for such a slot (the server keeps a context it already runs on, or was lent the queued caller's at that caller's own call); the differential sweep runs the
            // donation sequences (one client on a scheduling context) so a fast path that admitted a donated slot, or needed that call, is convicted.
            return self.receive(who, ep);
        }
        self.x.fast_fell_back = self.x.fast_fell_back.saturating_add(1);
        self.reply_recv(who, reply_cap, msg, &[], ep)
    }

    /// F14 measurement: `(taken, fell_back)`, how many fast-path requests took the straight-line route and how many were handed to the slow path.
    pub fn fast_path_stats(&self) -> (u64, u64) {
        (self.x.fast_taken, self.x.fast_fell_back)
    }
}

// ═══════════════════════════════════════════ F29 retire_task_cleanup: IPC-extension state keyed by a task id

impl Kernel {
    /// A retiring task leaves nothing keyed by its id in the IPC-extension tables. Task ids are not reused today (a counter), but the table side must not rely on that, so an entry left behind would
    /// attach to the next task that gets the id. (`gate_wait` was left behind before this; the rest were left behind by the same omission.)
    pub(crate) fn forget_task_state_x(&mut self, id: u64) {
        // (IPC-GATE-STATE-1: the gate wait mark, the reply capability, the transfer list and the call-receive spec are in the retiring task's own row and leave with it. The plant
        // `plant_f29_retire_keeps_gate_wait` that kept a wait mark in a kernel map has nothing left to keep: a reused id gets a fresh row, which `a_reused_task_id_keeps_no_gate_state` holds.)
        let _ = self.revoke_badged_of(id); // the badged endpoints that reach this task die with it, by deleting the entries (see `revoke_badged_of`)
    }


}

#[cfg(test)]
mod taskstate_hooks;

#[cfg(test)]
mod timeout_nokill;
#[allow(dead_code)] // HEAP-1 unit 1: wired by the retype Task arm after HEAP-C unit 4 lands
pub(crate) mod taskxrow;
#[allow(dead_code)] // HEAP-1 unit 1: wired by the retype Task arm after HEAP-C unit 4 lands
pub(crate) mod taskxcall;
#[allow(dead_code)] // IPC-GATE-STATE-1
pub(crate) mod taskxgate;
pub(crate) mod taskxgrants;

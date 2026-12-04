// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELFHEAL-LISTFREE (F29-HEAL, ruling F29-HEAL-LISTFREE-1, 2026-11-18): CONTAINMENT of a capability record without a list, a queue push or an allocation, resumable across scrub steps.
//!
//! The old containment (`capheal.rs`, kept as `cap_contain_members_heap`, `fault_injection` only, as the differential oracle) built six `Vec`s: the subtree, its referrers, the surviving parents,
//! each parent's children, the ring order, the objects to rebuild. Their length is the number of capability records (up to `MAX_CAP_NODES`), so no fixed array holds them, and a list sized
//! to the live CNodes would make a CNode keep heap that grows with it (`tests/heap_born_census.rs` forbids exactly that: a CNode keeps 0 B). This job keeps O(1) state and finds everything
//! again by scanning the records (a counted scan, only on a fault).
//!
//! * WAVE 0 withdraws the damaged slot's own record: its place in the region bookkeeping ring (`born_withdraw_one`, the slot's own cell), then the record by place.
//! * The SUBTREE goes LEAF-FIRST (F29-CONTAIN-PREEMPT-1, the seL4 model: a revoke is preemptible, deepest first, restartable). The job keeps a CURSOR `x`: a scan (resumable, one record per fuel unit)
//!   looks for a record whose `parent` word names `x`; found, the cursor DESCENDS to it; a full scan with none found makes `x` a LEAF, which is withdrawn, and the cursor goes back to the leaf's
//!   parent (its `parent` word, read before the withdrawal: no stack, no depth cap). A record is withdrawn ONLY when it has no live child, so the tree is well-formed after every step and a
//!   dangling parent cannot exist (by construction; under `fault_injection` a kernel assertion checks it at every withdrawal). The damaged slot (the TARGET) goes last, found by PLACE.
//! * LIVELOCK: a derivation whose parent is the cursor is refused (`CsError::Busy`, an O(1) compare); a delete that re-parents children under the cursor restarts the scan (each such delete removes
//!   a record). Nothing else can add a child to the record about to be withdrawn.
//! * The RINGS of the surviving parents are rebuilt afterwards by a scan: a record whose `first`, `next` or `prev` names an id that no longer resolves has lost a ring neighbour, so the ring of
//!   its parent is rebuilt in the order the old code chose (the first child's chain, then each segment head ascending, then a pure cycle), with no list: placement relinks as it goes.
//! * Destruction of an object that lost its last capability is DEFERRED into a small guarded fixed ring ([`Deferred`]) that normal context drains into the work stack (`step_work`): the stack is
//!   a `Vec`, and a push may allocate. A full ring stalls the job, which resumes when the kernel has drained it (never dropped, never allocating).
//!
//! BOUNDS, stated as they are: one [`Kernel::cap_contain_members`] call is at most `CONTAIN_FUEL` fuel units; a record visited costs one, a withdrawal or a ring rebuild costs `HEAVY_FUEL`, and a
//! ring rebuild or a cascade scan is itself a scan over at most `MAX_CAP_NODES` records (so a call is bounded by about `CONTAIN_FUEL * MAX_CAP_NODES` record reads in the worst case; the real depth
//! of a capability tree and the real fan-out are far smaller, and tightening the bound to them is a follow-up, not a claim). The job needs as many calls as the scans need: it is resumed by every
//! scrub step until it is done.
use super::bornglue::{self, BornW};
use super::bornring::BornCellState as BornCell;
use super::capguard::{DOM_BORN, DOM_CNODE, DOM_NODE};
use super::capheal::{CapReport, Log};
use super::*;
use synthyrion_kheal::{GuardedArr, Outcome};

/// Fuel one `cap_contain_members` call spends (a visited record costs 1; a withdrawal or a ring rebuild costs `HEAVY_FUEL`).
pub(crate) const CONTAIN_FUEL: usize = 256;
const HEAVY_FUEL: usize = 64;
/// How many object destructions a containment may leave for normal context to queue.
pub(crate) const EXPAND_DEFER_MAX: usize = 64;
/// Rounds a caller that must finish the job runs (each round is one `cap_contain_members` call). A job needs at most one round per record visited by the scans.
#[cfg(feature = "fault_injection")]
const FINISH_ROUNDS: usize = MAX_CAP_NODES;
const DOM_DEFER: u64 = 0x4445_4652;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    /// LEAF-FIRST (F29-CONTAIN-PREEMPT-1): scan the records for a child of the cursor `x` (resumable, one record per fuel unit). A child is found: the cursor DESCENDS to it. None: the cursor is a leaf.
    Walk,
    /// The leaf `x` (never the target) is withdrawn: its place in its object's ring, then the record. The cursor goes back to the leaf's parent (its `parent` word, read before the withdrawal).
    Leaf,
    /// The target slot's own cell leaves its object's ring (the target is withdrawn LAST: every record below it is already gone).
    Born0,
    /// The target record by place.
    Remove0,
    /// The rings the withdrawal could not edit are rebuilt from the records.
    Rebuild0,
    /// Rebuild the ring of every parent that lost a ring neighbour.
    Rings,
    /// CNODE MODE: the next occupied slot of the condemned CNode becomes the target of a leaf-first walk (one slot per fuel unit while looking).
    CnNext,
    /// CNODE MODE: every slot is gone: the CNode itself is unregistered and its index freed.
    CnTail,
    // ---- RESUMABLE REBUILDS (F29-CONTAIN-PREEMPT-1): each is a scan with its cursor and a handful of words in the job, one record per fuel unit, never an in-call scan ----
    /// The keeper ring of the object `rb_o`, pass 1: the first and last place and the count of the records that name it.
    RebA,
    /// ... pass 2: each place gets its `next`, one place behind; the end closes the ring and points the header at it.
    RebB,
    /// The sibling ring of the parent `ring_p`: how many children it has.
    RingCount,
    /// ... one step of following `next` from `chain_cur`, placing each child (the first child's chain, then each segment head's).
    RingChain,
    /// ... the smallest segment head above `ring_lo` (a scan).
    RingMin,
    /// ... nothing placed so far: the first child a scan finds starts a pure cycle.
    RingFirstKid,
    /// ... the ring did not come out whole: every child is placed in scan order (whole by construction).
    RingScan,
    /// ... whole (every child placed once) or rewritten: decide.
    RingCheck,
    /// ... the tail's `next`, the head's `prev` and the parent's `first` are written; back to the Rings scan.
    RingClose,
    // ---- KEEPER RING VERIFICATION (2b-ii, SCRUB-WALK-1 condition 1): the closure the O(1) per-cell check cannot see ----
    /// The records naming the object `rb_o` are COUNTED (a scan, one record per fuel unit) ...
    BvCount,
    /// ... and the keeper ring is WALKED from the header's head, one cell per fuel unit, until it returns to the head: the walk's length must equal the count (two disjoint symmetric rings pass every local check).
    BvWalk,
    Done,
}

/// The job: where it is, the slot it is about, the scan cursor. `Copy`, a few words: it lives in the kernel struct, nothing else is owned.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Job {
    phase: Phase,
    cn_idx: u16,
    slot: usize,
    /// The id the slot's record carries (0: none), and the key the log names the containment by.
    w: u64,
    key: u64,
    /// The scan cursor (a CNode id and the next slot), and what the current scan found.
    cur_cn: u64,
    cur_slot: usize,
    found: u64,
    /// Objects whose ring edit failed and must be rebuilt once the record is gone (at most two per withdrawal: the record's, and the slot's own cell).
    reb0: u64,
    reb1: u64,
    /// LEAF-FIRST cursor: `x_target` true = the cursor is the TARGET (the damaged slot, found by PLACE: its own id word cannot be trusted); false = the cursor is the verifying record `x` (found by id).
    x: u64,
    x_target: bool,
    /// RESUMABLE REBUILDS: where the sub-job returns (false: the Walk, true: the Rings scan), its own scan cursor, and its working state (a place is stored as place + 1, 0 = none).
    ret_rings: bool,
    /// CNODE MODE (a whole CNode is being contained): the CNode's id, how many slots it can hold (its verified radix, or what its frames can hold), and the next slot to look at.
    cn_mode: bool,
    cn_id: u64,
    cn_slots: usize,
    cn_at: usize,
    sc_cn: u64,
    sc_slot: usize,
    rb_o: u64,
    rb_first: u64,
    rb_last: u32,
    rb_count: usize,
    rb_held_q: u64,
    rb_held_prev: u32,
    rb_prev: u32,
    ring_p: u64,
    ring_n: usize,
    ring_lo: u64,
    ring_iter: usize,
    chain_cur: u64,
    chain_steps: usize,
    chain_stage: u8,
    best: u64,
    pl_head: u64,
    pl_tail: u64,
    pl_placed: usize,
    /// REBUILD-ONLY / VERIFY-ONLY job (2b-ii): no target slot, no tree: it ends after the keeper-ring sub-job instead of going on to the leaf-first walk.
    rb_only: bool,
    /// A rebuild-only job REBUILT a ring (so it reports a repair when it ends; a verification that found the ring whole reports nothing).
    rb_rebuilt: bool,
    /// How far below the target the cursor is. Only the progress measure uses it (the way back is the parent word, so no stack is kept): its real bound is the number of live records, at most `MAX_CAP_NODES`.
    depth: u32,
}

impl Job {
    /// A job about the slot `(cn_idx, slot)`, at the start of the leaf-first walk.
    fn new(cn_idx: u16, slot: usize, w: u64, key: u64) -> Job {
        Job {
            phase: Phase::Walk,
            cn_idx,
            slot,
            w,
            key,
            cur_cn: 0,
            cur_slot: 0,
            found: 0,
            reb0: 0,
            reb1: 0,
            x: 0,
            x_target: true,
            ret_rings: false,
            cn_mode: false,
            cn_id: 0,
            cn_slots: 0,
            cn_at: 0,
            sc_cn: 0,
            sc_slot: 0,
            rb_o: 0,
            rb_first: 0,
            rb_last: 0,
            rb_count: 0,
            rb_held_q: 0,
            rb_held_prev: 0,
            rb_prev: 0,
            ring_p: 0,
            ring_n: 0,
            ring_lo: 0,
            ring_iter: 0,
            chain_cur: 0,
            chain_steps: 0,
            chain_stage: 0,
            best: 0,
            pl_head: 0,
            pl_tail: 0,
            pl_placed: 0,
            rb_only: false,
            rb_rebuilt: false,
            depth: 0,
        }
    }
}

/// A ring built from nothing but what it has placed so far: the first and last placed, how many.
#[derive(Clone, Copy, Debug, Default)]
struct Placing {
    head: Option<u64>,
    tail: Option<u64>,
    placed: usize,
}

/// The destructions a containment queued, in a FIXED guarded ring (`synthyrion_kheal::GuardedArr`): no heap, check words and parity per entry. Normal context drains it into the work stack.
#[derive(Clone, Debug)]
pub(crate) struct Deferred {
    g: GuardedArr<EXPAND_DEFER_MAX>,
    /// Entries dropped because their check words failed (a leak, never a wrong object id).
    pub(crate) lost: u64,
}

impl Default for Deferred {
    fn default() -> Self {
        Deferred { g: GuardedArr::new(DOM_DEFER, 0), lost: 0 }
    }
}

impl Deferred {
    pub(crate) fn len(&self) -> usize {
        self.g.len()
    }

    pub(crate) fn has_room(&self, n: usize) -> bool {
        self.g.len().saturating_add(n) <= EXPAND_DEFER_MAX
    }

    /// The entries as a fixed array, and how many.
    fn copy_out(&self) -> ([u64; EXPAND_DEFER_MAX], usize) {
        let mut w = [0u64; EXPAND_DEFER_MAX];
        let n = self.g.len().min(EXPAND_DEFER_MAX);
        for i in 0..EXPAND_DEFER_MAX {
            if i >= n {
                break;
            }
            if let Some(s) = w.get_mut(i) {
                *s = self.g.raw_words().get(i).copied().unwrap_or(0);
            }
        }
        (w, n)
    }

    /// Append `o`. `false` (nothing changed) when full.
    pub(crate) fn push(&mut self, o: u64) -> bool {
        let (mut w, n) = self.copy_out();
        if n >= EXPAND_DEFER_MAX {
            return false;
        }
        if let Some(s) = w.get_mut(n) {
            *s = o;
        }
        let n1 = n.saturating_add(1);
        match self.g.reload(w.get(..n1).unwrap_or(&[])) {
            Ok(()) => true,
            Err(_) => false,
        }
    }

    /// Take the last entry: `None` when empty, `Some(None)` when its check words fail (counted in `lost`), `Some(Some(o))` otherwise.
    pub(crate) fn pop(&mut self) -> Option<Option<u64>> {
        let (w, n) = self.copy_out();
        if n == 0 {
            return None;
        }
        let at = n.saturating_sub(1);
        let ok = self.g.word_ok(at) && self.g.parity_ok();
        let v = w.get(at).copied().unwrap_or(0);
        let _ = self.g.reload(w.get(..at).unwrap_or(&[]));
        if ok {
            Some(Some(v))
        } else {
            self.lost = self.lost.saturating_add(1);
            Some(None)
        }
    }
}

impl Kernel {
    /// Queued destruction work counting what a containment deferred.
    /// The oracle stack's length (cfg(test) only; 0 in a kernel: there is no stack).
    pub(crate) fn legacy_len(&self) -> usize {
        #[cfg(test)]
        {
            self.c.pending.len()
        }
        #[cfg(not(test))]
        {
            0
        }
    }

    pub(crate) fn pending_total(&self) -> usize {
        // PENDING-COUNT-1: roots queued + dying CNodes (they are roots) + deferred, plus the legacy stack (empty in a shipped kernel): 0 <=> no destruction work pending; otherwise a LOWER BOUND on the units still to do
        self.dq_len().saturating_add(self.dq_unlinked()).saturating_add(self.dq_dying_pending()).saturating_add(self.legacy_len()).saturating_add(self.c.defer.len())
    }

    /// OBJECT SCRUB (CONTAIN-ORPHAN-1): queue the destruction of the ORPHAN `o` into the fixed deferred ring (no allocation). `false` when the ring is full (the scrub's cursor moves on; the
    /// orphan is met again on the next pass) or when `o` is the object being destroyed right now.
    pub(crate) fn orphan_defer(&mut self, o: u64) -> bool {
        if self.c.born_dying == o || !self.c.defer.has_room(1) {
            return false;
        }
        #[cfg(feature = "fault_injection")]
        {
            self.c.orphans_found = self.c.orphans_found.saturating_add(1);
        }
        self.c.defer.push(o)
    }

    /// Whether the object scrub's orphan arm runs (always, except in the equivalence test's oracle kernel).
    pub(crate) fn orphan_arm_enabled(&self) -> bool {
        #[cfg(feature = "fault_injection")]
        if self.c.no_orphan_arm {
            return false;
        }
        true
    }

    /// NORMAL CONTEXT: move the destructions a containment deferred onto the work stack (a push may allocate, so the scrub step never does it).
    pub(crate) fn drain_deferred(&mut self) {
        for _ in 0..EXPAND_DEFER_MAX {
            match self.c.defer.pop() {
                None => break,
                Some(None) => {}
                Some(Some(o)) => {
                    #[cfg(test)]
                    if self.c.oracle {
                        self.c.pending.push(Work::Expand(o));
                        continue;
                    }
                    let _ = self.dq_push_root(o);
                }
            }
        }
    }

    /// Whether the capability id `id` no longer resolves: its CNode is gone, its slot is empty, or the slot holds another VERIFYING record (a stale reference). A slot that is occupied by a record
    /// that does not verify is NOT dangling (the record is damaged, not gone), and neither is an id that is not an id at all or a slot that cannot be read.
    pub(crate) fn id_dangling(&self, id: u64) -> bool {
        let Some(n) = nodeid::NodeId::from_raw(id) else { return false };
        let i = n.cn_idx();
        if self.c.cn_by_idx.get(usize::from(i)).copied().unwrap_or(1) == 0 || !self.c.nodes.cn_registered(i) {
            return true;
        }
        let at = usize::from(n.slot_no());
        match self.c.nodes.slot_word_in(&self.spaces.obj_ram, i, at) {
            Some(None) => true,
            Some(Some(_)) => matches!(self.c.nodes.get_at(&self.spaces.obj_ram, i, at), Some((rid, _)) if rid != id),
            None => false,
        }
    }

    /// Start the containment of the record in `(cn_idx, slot)` (when none runs) and give it one step. A job that is already running is stepped instead: the record stays damaged and the
    /// scrubber finds it again when the job is done.
    pub(crate) fn contain_slot_job(&mut self, cn_idx: u16, slot: usize, rep: &mut CapReport, log: &mut Log) {
        if cfg!(feature = "plant_cap_no_contain") {
            return;
        }
        self.contain_start_slot(cn_idx, slot);
        // SCRUB-BUDGET-1: the job is only STARTED here; its steps are taken, charged to the budget, by `cap_scrub`
        let _ = (rep, log);
    }

    /// Start the containment of the record in `(cn_idx, slot)` when no job runs, WITHOUT stepping it (the scrub steps resume it). A job that is already running keeps its place: the record
    /// stays damaged and the scrubber finds it again when the job is done.
    pub(crate) fn contain_start_slot(&mut self, cn_idx: u16, slot: usize) {
        if self.c.contain.is_none() {
            let place = (u64::from(cn_idx) << 8) | (slot as u64 & 0xFF);
            let w = match self.c.nodes.slot_word_in(&self.spaces.obj_ram, cn_idx, slot) {
                Some(Some(w)) => w,
                _ => 0,
            };
            self.c.contain = Some(Job::new(cn_idx, slot, w, if w != 0 { w } else { place }));
        }
    }

    /// A containment job is condemning the CNode `cn`: every operation that names it is refused (`CsError::Busy`), as an operation on a dying object is (seL4's zombie).
    pub(crate) fn contain_holds_cnode(&self, cn: u64) -> bool {
        match self.c.contain {
            Some(j) => j.cn_mode && j.cn_id == cn && !matches!(j.phase, Phase::Done),
            None => false,
        }
    }

    /// **CONTAIN A CNODE, restartable** (F29-CONTAIN-PREEMPT-1): the CNode leaves every CSpace root at once and is marked dying (every call that names it is refused), then ONE job withdraws the
    /// capability in each occupied slot, leaf first, a slot after the other, and unregisters the CNode last. Nothing is finished here: the scrub steps resume the job. When another job runs the
    /// request is dropped (the damage is found again). The old finish-in-call version is `cap_contain_cnode_in_call`, the differential oracle.
    pub(crate) fn cap_contain_cnode(&mut self, id: u64, _rep: &mut CapReport, _log: &mut Log) {
        let _ = self.contain_cnode_handoff(id);
    }

    /// **THE O(1) HANDOFF OF A CNODE** (OBJ-CONTAIN-2B-1 rule 3): the CNode leaves every CSpace root, is marked dying (`contain_holds_cnode`) and becomes the job's target, in a constant number of steps
    /// and WITHOUT an allocation (the old object containment pushed `Work::CnodeSlots` onto the heap work stack). `false` when the CNode is not live or the one job slot is busy (the caller waits: the
    /// object job never waits inside a call, it returns and is called again after the capability job has been driven, see `objects/objcontain.rs`).
    pub(crate) fn contain_cnode_handoff(&mut self, id: u64) -> bool {
        if self.c.contain.is_some() {
            return false;
        }
        let Some(i) = self.cn_index(id) else { return false };
        let n = self.cn_slot_bound(id);
        self.drop_roots_of_cnode(id);
        let mut j = Job::new(i, 0, 0, id);
        j.cn_mode = true;
        j.cn_id = id;
        j.cn_slots = n;
        j.phase = Phase::CnNext;
        self.c.contain = Some(j);
        true
    }

    /// START the REBUILD of the keeper ring of `o` (2b-ii: replaces the in-call, allocating `born_rebuild`) when no job runs. `false` when the one job slot is busy (the caller's cursor stays on its cell).
    pub(crate) fn contain_start_rebuild(&mut self, o: u64) -> bool {
        if self.c.contain.is_some() {
            return false;
        }
        let mut j = Job::new(0, 0, 0, o);
        j.rb_only = true;
        j.rb_rebuilt = true;
        j.reb0 = o;
        j.ret_rings = false;
        j.phase = Phase::Rebuild0;
        self.c.contain = Some(j);
        true
    }

    /// START the closure verification of the keeper ring of `o` (count the records naming it, walk the ring from its head, compare) when no job runs. `false` when the job slot is busy.
    pub(crate) fn contain_start_bverify(&mut self, o: u64) -> bool {
        if self.c.contain.is_some() {
            return false;
        }
        let mut j = Job::new(0, 0, 0, o);
        j.rb_only = true;
        j.rb_o = o;
        j.phase = Phase::BvCount;
        self.c.contain = Some(j);
        true
    }

    /// A keeper ring that does not verify is rebuilt from the records by the resumable sub-job (the job ends after it).
    fn bv_rebuild(j: &mut Job) {
        j.rb_rebuilt = true;
        j.reb0 = j.rb_o;
        j.ret_rings = false;
        j.phase = Phase::Rebuild0;
    }

    /// Whether the record in `(cn_idx, slot)` verifies and keeps the object `o` alive (the object job's scan of the keepers).
    pub(crate) fn record_names_object(&self, cn_idx: u16, slot: usize, o: u64) -> bool {
        match self.c.nodes.get_at(&self.spaces.obj_ram, cn_idx, slot) {
            Some((_, r)) => r.obj == Some(o),
            None => false,
        }
    }

    /// Whether the capability record `id` keeps the object `o` alive (one record read: the refusal of a derivation from a keeper of the header an object job is handling).
    pub(crate) fn node_keeps_object(&self, id: u64, o: u64) -> bool {
        match self.nd(&id) {
            Some(n) => n.obj == Some(o),
            None => false,
        }
    }

    /// Whether a capability containment job is running (the object job's wait condition).
    pub(crate) fn contain_busy(&self) -> bool {
        self.c.contain.is_some()
    }

    /// Run the running job to its end (a caller that cannot leave a tree half-edited: the delete of a capability that is going, the containment of a whole CNode). Counted rounds.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn contain_finish(&mut self, rep: &mut CapReport, log: &mut Log) {
        for _ in 0..FINISH_ROUNDS {
            if self.c.contain.is_none() {
                break;
            }
            let before = self.c.contain.map(|j| (j.phase, j.cur_cn, j.cur_slot, j.found));
            let _ = self.cap_contain_members(CONTAIN_FUEL, rep, log);
            // a job that did not move (the deferred ring is full and normal context has not drained it) is drained here, then goes on: this caller IS normal context
            if self.c.contain.map(|j| (j.phase, j.cur_cn, j.cur_slot, j.found)) == before {
                self.drain_deferred();
            }
        }
    }

    /// **THE CONTAINMENT STEP: advance the running job by at most `CONTAIN_FUEL` fuel.** Nothing here allocates: the job is a `Copy` struct, every scan is a counted loop over the records, a
    /// withdrawal that needs the work stack goes through the fixed [`Deferred`] ring. A job that cannot go on (the ring is full) stays where it is.
    pub(crate) fn cap_contain_members(&mut self, budget: usize, rep: &mut CapReport, log: &mut Log) -> usize {
        // PLANT (feature `plant_contain_no_progress`): the step returns without moving the job: re-pushed for ever (the convergence test must FAIL by name)
        if cfg!(feature = "plant_contain_no_progress") {
            return 0;
        }
        // PLANT (feature `plant_cap_job_waits_on_obj_job`): the capability job waits while an object job runs, and the object job waits for the capability job: a cycle (the convergence test must FAIL by name, never hang)
        if cfg!(feature = "plant_cap_job_waits_on_obj_job") && self.obj_contain_running() {
            return 0;
        }
        #[cfg(feature = "fault_injection")]
        if self.c.contain_hold {
            return 0;
        }
        let Some(mut j) = self.c.contain else { return 0 };
        // SCRUB-BUDGET-1: a STEP of the job is ONE unit of the caller's budget (the atomic operations differ in cost; the row names the largest), and the call takes at most `budget` of them, never more than
        // CONTAIN_FUEL. PLANT (feature `plant_job_ignores_budget`): the budget is ignored, the job spends its full CONTAIN_FUEL whatever the caller allowed.
        let cap = if cfg!(feature = "plant_job_ignores_budget") { CONTAIN_FUEL } else { budget.min(CONTAIN_FUEL) };
        let mut left = cap;
        let mut steps = 0usize;
        while left > 0 {
            let spent = self.contain_one(&mut j, rep, log);
            if spent == 0 {
                break;
            }
            left = left.saturating_sub(1);
            steps = steps.saturating_add(1);
            if matches!(j.phase, Phase::Done) {
                self.c.contain = None;
                return steps;
            }
            // ONE heavy operation per call (a ring rebuild is a scan over the records): the call ends after it, so a call is cheap steps OR one heavy one, never several
            if spent >= HEAVY_FUEL {
                break;
            }
        }
        self.c.contain = Some(j);
        steps
    }

    /// One sub-step of the job; the fuel it spent, 0 when it cannot go on.
    fn contain_one(&mut self, j: &mut Job, rep: &mut CapReport, log: &mut Log) -> usize {
        match j.phase {
            Phase::Walk => {
                // PLANT (feature `plant_contain_withdraw_parent`): the descent is skipped, so the target (a parent) is withdrawn while it still has live children
                if cfg!(feature = "plant_contain_withdraw_parent") {
                    j.phase = Phase::Born0;
                    j.cur_cn = 0;
                    j.cur_slot = 0;
                    return 1;
                }
                let Some((ci, at)) = self.next_record(&mut j.cur_cn, &mut j.cur_slot) else {
                    // the end of the scan: the cursor has no child, it is a leaf (the target itself is withdrawn by place)
                    j.cur_cn = 0;
                    j.cur_slot = 0;
                    j.phase = if j.x_target { Phase::Born0 } else { Phase::Leaf };
                    return 1;
                };
                if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, ci, at) {
                    if id != r.parent && self.is_child_of_cursor(j, r.parent) {
                        // a cycle in the parent words (a damaged tree) would descend for ever: past the number of records the cursor is withdrawn as it stands (fail closed)
                        if j.depth as usize >= MAX_CAP_NODES {
                            j.cur_cn = 0;
                            j.cur_slot = 0;
                            j.phase = if j.x_target { Phase::Born0 } else { Phase::Leaf };
                            return 1;
                        }
                        j.x = id;
                        j.x_target = false;
                        j.depth = j.depth.saturating_add(1);
                        j.cur_cn = 0;
                        j.cur_slot = 0;
                    }
                }
                1
            }
            Phase::Leaf => {
                // PLANT (feature `plant_contain_needs_ring_room`): the step waits for room in the deferred ring, as the cascade job did (the no-cycle test must FAIL by name)
                if cfg!(feature = "plant_contain_needs_ring_room") && !self.c.defer.has_room(2) {
                    return 0;
                }
                let x = j.x;
                let Some(n) = self.nd(&x) else {
                    // the record was taken from under the job (a delete between steps): the walk starts again from the target, nothing is withdrawn
                    j.x = 0;
                    j.x_target = true;
                    j.depth = 0;
                    j.cur_cn = 0;
                    j.cur_slot = 0;
                    j.phase = Phase::Walk;
                    return 1;
                };
                // KERNEL ASSERTION (fault_injection): a record is withdrawn only when it has NO live child, so no parent word ever dangles (F29-CONTAIN-PREEMPT-1 rule 1)
                #[cfg(feature = "fault_injection")]
                assert_eq!(self.count_kids(x), 0, "a capability with a live child was withdrawn");
                let parent = n.parent.unwrap_or(0);
                self.contain_born(j, x);
                self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, x);
                let heavy = j.reb0 != 0 || j.reb1 != 0;
                // back to the parent: the target when the parent word names the target's place, else the parent record itself
                if parent != 0 && !self.names_target_place(j, parent) {
                    j.x = parent;
                    j.x_target = false;
                } else {
                    j.x = 0;
                    j.x_target = true;
                }
                j.depth = j.depth.saturating_sub(1);
                j.cur_cn = 0;
                j.cur_slot = 0;
                // the objects whose rings the withdrawal could not edit are rebuilt by RESUMABLE sub-jobs (one record per fuel unit), then the walk goes on
                j.ret_rings = false;
                j.phase = if heavy { Phase::Rebuild0 } else { Phase::Walk };
                1
            }
            Phase::Born0 => {
                // the withdrawal of the record's own place in the ring of the object it keeps alive, then the slot's own cell
                if j.w != 0 {
                    self.contain_born(j, j.w);
                }
                let (cn_idx, slot) = (j.cn_idx, j.slot);
                if let Some(o) = self.c.nodes.obj_word_at(&self.spaces.obj_ram, cn_idx, slot) {
                    if self.c.nodes.born_cell(&self.spaces.obj_ram, cn_idx, slot) != BornCell::Free {
                        let place = (u32::from(cn_idx) << 8) | (slot as u32 & 0xFF);
                        match (bornglue::KRing { nodes: &mut self.c.nodes, objs: &self.o.objs, sp: &mut self.spaces, o }).ring_remove(place) {
                            // CONTAIN-ORPHAN-1 (K = 0): the ring is now empty and the object keeps the keeper-seen flag: it is an ORPHAN, found by the object scrub. Nothing is queued here.
                            Some(true) => {}
                            Some(false) => {}
                            None => {
                                self.born_wipe_cell_at(cn_idx, slot);
                                Self::note_rebuild(j, o);
                            }
                        }
                    }
                } else {
                    self.born_wipe_cell_at(cn_idx, slot);
                }
                j.phase = Phase::Remove0;
                HEAVY_FUEL
            }
            Phase::Remove0 => {
                // KERNEL ASSERTION (fault_injection): the target is withdrawn only when nothing below it is left
                #[cfg(feature = "fault_injection")]
                assert_eq!(self.count_kids_of_place(j.cn_idx, j.slot), 0, "the target was withdrawn while a capability below it is live");
                if j.w != 0 {
                    self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, j.w);
                }
                self.c.nodes.wipe_slot(&mut self.spaces.obj_ram, j.cn_idx, j.slot);
                j.ret_rings = true;
                j.phase = Phase::Rebuild0;
                1
            }
            Phase::Rebuild0 => {
                // the dispatcher: the next object whose keeper ring is to be rebuilt, or the end
                let o = if j.reb0 != 0 {
                    let o = j.reb0;
                    j.reb0 = 0;
                    o
                } else if j.reb1 != 0 {
                    let o = j.reb1;
                    j.reb1 = 0;
                    o
                } else {
                    0
                };
                if o == 0 {
                    j.cur_cn = 0;
                    j.cur_slot = 0;
                    j.found = 0;
                    if j.rb_only && j.rb_rebuilt {
                        rep.stats.repaired = rep.stats.repaired.saturating_add(1);
                        Self::log_event(log, DOM_BORN, j.key, Outcome::Repaired);
                    }
                    j.phase = if j.rb_only {
                        Phase::Done
                    } else if j.ret_rings {
                        Phase::Rings
                    } else {
                        Phase::Walk
                    };
                    return 1;
                }
                j.rb_o = o;
                j.sc_cn = 0;
                j.sc_slot = 0;
                j.rb_first = 0;
                j.rb_last = 0;
                j.rb_count = 0;
                j.phase = Phase::RebA;
                1
            }
            Phase::RebA => {
                let Some((ci, at)) = self.next_record(&mut j.sc_cn, &mut j.sc_slot) else {
                    if j.rb_first == 0 {
                        // no record names it: the ring is empty (an ORPHAN if it had a keeper; the object scrub collects it, nothing is queued here)
                        let o = j.rb_o;
                        self.born_clear_head(o);
                        j.phase = Phase::Rebuild0;
                        return 1;
                    }
                    j.sc_cn = 0;
                    j.sc_slot = 0;
                    j.rb_held_q = 0;
                    j.rb_held_prev = 0;
                    j.rb_prev = j.rb_last;
                    j.phase = Phase::RebB;
                    return 1;
                };
                if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, ci, at) {
                    if r.obj == Some(j.rb_o) {
                        if let Some(p) = bornglue::place_of(id) {
                            if j.rb_first == 0 {
                                j.rb_first = u64::from(p).saturating_add(1);
                            }
                            j.rb_last = p;
                            j.rb_count = j.rb_count.saturating_add(1);
                        }
                    }
                }
                1
            }
            Phase::RebB => {
                let o = j.rb_o;
                let Some((ci, at)) = self.next_record(&mut j.sc_cn, &mut j.sc_slot) else {
                    let first = u32::try_from(j.rb_first.saturating_sub(1)).unwrap_or(0);
                    let mut ring = bornglue::KRing { nodes: &mut self.c.nodes, objs: &self.o.objs, sp: &mut self.spaces, o };
                    if j.rb_held_q != 0 {
                        let q = u32::try_from(j.rb_held_q.saturating_sub(1)).unwrap_or(0);
                        let _ = ring.ring_set_cell(q, Some((first, j.rb_held_prev)));
                    }
                    let _ = ring.ring_set_head(Some(first));
                    j.phase = Phase::Rebuild0;
                    return 1;
                };
                if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, ci, at) {
                    if r.obj == Some(o) {
                        if let Some(p) = bornglue::place_of(id) {
                            let mut ring = bornglue::KRing { nodes: &mut self.c.nodes, objs: &self.o.objs, sp: &mut self.spaces, o };
                            if j.rb_held_q != 0 {
                                let q = u32::try_from(j.rb_held_q.saturating_sub(1)).unwrap_or(0);
                                let _ = ring.ring_set_cell(q, Some((p, j.rb_held_prev)));
                            }
                            j.rb_held_q = u64::from(p).saturating_add(1);
                            j.rb_held_prev = j.rb_prev;
                            j.rb_prev = p;
                        }
                    }
                }
                1
            }
            Phase::BvCount => {
                let Some((ci, at)) = self.next_record(&mut j.sc_cn, &mut j.sc_slot) else {
                    // the end of the scan: the walk starts at the header's head. A header that does not read is the object scrubber's business.
                    let head = bornglue::RingRead { nodes: &self.c.nodes, objs: &self.o.objs, sp: &self.spaces, o: j.rb_o }.ring_head();
                    match head {
                        None => j.phase = Phase::Done,
                        Some(None) => {
                            if j.rb_count == 0 {
                                j.phase = Phase::Done;
                            } else {
                                Self::bv_rebuild(j);
                            }
                        }
                        Some(Some(h)) => {
                            j.rb_first = u64::from(h).saturating_add(1);
                            j.rb_last = h;
                            j.chain_steps = 0;
                            j.phase = Phase::BvWalk;
                        }
                    }
                    return 1;
                };
                if let Some((_, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, ci, at) {
                    if r.obj == Some(j.rb_o) {
                        j.rb_count = j.rb_count.saturating_add(1);
                    }
                }
                1
            }
            Phase::BvWalk => {
                let cell = bornglue::RingRead { nodes: &self.c.nodes, objs: &self.o.objs, sp: &self.spaces, o: j.rb_o }.ring_cell(j.rb_last);
                match cell {
                    BornCell::Member { next, .. } => {
                        j.chain_steps = j.chain_steps.saturating_add(1);
                        if u64::from(next).saturating_add(1) == j.rb_first {
                            // the walk is closed: it must have visited exactly the records the scan counted (PLANT `plant_born_verify_skip_closure`: the comparison is skipped, a second ring goes unseen)
                            if j.chain_steps == j.rb_count || cfg!(feature = "plant_born_verify_skip_closure") {
                                j.phase = Phase::Done;
                            } else {
                                Self::bv_rebuild(j);
                            }
                        } else if j.chain_steps > j.rb_count {
                            Self::bv_rebuild(j); // a walk that outlives the count does not come back to the head
                        } else {
                            j.rb_last = next;
                        }
                    }
                    _ => Self::bv_rebuild(j),
                }
                1
            }
            Phase::Rings => {
                let Some((ci, at)) = self.next_record(&mut j.cur_cn, &mut j.cur_slot) else {
                    rep.contained = rep.contained.saturating_add(1);
                    Self::log_event(log, DOM_NODE, j.key, Outcome::Contained);
                    j.phase = if j.cn_mode { Phase::CnNext } else { Phase::Done };
                    return 1;
                };
                let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, ci, at) else { return 1 };
                let (first_lost, next_lost, prev_lost) = (r.first != 0 && self.id_dangling(r.first), r.next != 0 && self.id_dangling(r.next), r.prev != 0 && self.id_dangling(r.prev));
                if !(first_lost || next_lost || prev_lost) {
                    return 1;
                }
                // the parent that lost a child: this record when its `first` is gone, else its own parent
                let p = if first_lost { id } else { r.parent };
                if p == 0 || self.id_dangling(p) || self.nd(&p).is_none() {
                    return 1;
                }
                // its sibling ring is rebuilt by a RESUMABLE sub-job (the outer scan cursor stays where it is)
                j.ring_p = p;
                j.ring_n = 0;
                j.sc_cn = 0;
                j.sc_slot = 0;
                j.pl_head = 0;
                j.pl_tail = 0;
                j.pl_placed = 0;
                j.phase = Phase::RingCount;
                1
            }
            Phase::RingCount => {
                let Some((ci, at)) = self.next_record(&mut j.sc_cn, &mut j.sc_slot) else {
                    let p = j.ring_p;
                    if j.ring_n == 0 {
                        if let Some(mut pn) = self.nd(&p) {
                            pn.first = None;
                            let _ = self.nd_put(p, &pn);
                        }
                        j.phase = Phase::Rings;
                        return 1;
                    }
                    j.pl_head = 0;
                    j.pl_tail = 0;
                    j.pl_placed = 0;
                    j.ring_lo = 0;
                    j.ring_iter = 0;
                    j.sc_cn = 0;
                    j.sc_slot = 0;
                    // PLANT (feature `plant_contain_resorts_ring`): the order is the scan order
                    if cfg!(feature = "plant_contain_resorts_ring") {
                        j.phase = Phase::RingScan;
                        return 1;
                    }
                    let first = match self.nd(&p) {
                        Some(x) => x.first,
                        None => None,
                    };
                    match first {
                        Some(f) if self.is_kid(f, p) => {
                            j.chain_cur = f;
                            j.chain_steps = 0;
                            j.chain_stage = 0;
                            j.phase = Phase::RingChain;
                        }
                        _ => {
                            j.best = 0;
                            j.phase = Phase::RingMin;
                        }
                    }
                    return 1;
                };
                if let Some((_, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, ci, at) {
                    if r.parent == j.ring_p {
                        j.ring_n = j.ring_n.saturating_add(1);
                    }
                }
                1
            }
            Phase::RingChain => {
                let (c, p, n) = (j.chain_cur, j.ring_p, j.ring_n);
                let head = if j.pl_head == 0 { None } else { Some(j.pl_head) };
                if c == 0 || j.chain_steps > n || head == Some(c) || !self.is_kid(c, p) {
                    // the chain ends
                    j.sc_cn = 0;
                    j.sc_slot = 0;
                    if j.chain_stage >= 2 {
                        j.phase = Phase::RingCheck;
                    } else {
                        j.best = 0;
                        j.phase = Phase::RingMin;
                    }
                    return 1;
                }
                let mut st = Placing { head, tail: if j.pl_tail == 0 { None } else { Some(j.pl_tail) }, placed: j.pl_placed };
                self.place(c, &mut st);
                j.pl_head = st.head.unwrap_or(0);
                j.pl_tail = st.tail.unwrap_or(0);
                j.pl_placed = st.placed;
                // PLANT (feature `plant_ring_chain_prev`): the chain is followed by `prev`, so the placements come out in the wrong order
                j.chain_cur = match self.nd(&c) {
                    Some(x) => if cfg!(feature = "plant_ring_chain_prev") { x.prev.unwrap_or(0) } else { x.next.unwrap_or(0) },
                    None => 0,
                };
                j.chain_steps = j.chain_steps.saturating_add(1);
                1
            }
            Phase::RingMin => {
                let Some((ci, at)) = self.next_record(&mut j.sc_cn, &mut j.sc_slot) else {
                    j.sc_cn = 0;
                    j.sc_slot = 0;
                    if j.best == 0 || j.ring_iter >= j.ring_n {
                        j.phase = if j.pl_placed == 0 { Phase::RingFirstKid } else { Phase::RingCheck };
                    } else {
                        j.ring_lo = j.best;
                        j.chain_cur = j.best;
                        j.chain_steps = 0;
                        j.chain_stage = 1;
                        j.ring_iter = j.ring_iter.saturating_add(1);
                        j.phase = Phase::RingChain;
                    }
                    return 1;
                };
                if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, ci, at) {
                    if r.parent == j.ring_p && id > j.ring_lo && (r.prev == 0 || !self.is_kid(r.prev, j.ring_p)) && (j.best == 0 || id < j.best) {
                        j.best = id;
                    }
                }
                1
            }
            Phase::RingFirstKid => {
                let Some((ci, at)) = self.next_record(&mut j.sc_cn, &mut j.sc_slot) else {
                    j.phase = Phase::RingCheck;
                    return 1;
                };
                if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, ci, at) {
                    if r.parent == j.ring_p {
                        j.chain_cur = id;
                        j.chain_steps = 0;
                        j.chain_stage = 2;
                        j.phase = Phase::RingChain;
                    }
                }
                1
            }
            Phase::RingCheck => {
                if j.pl_placed != j.ring_n {
                    // an anomaly (a ring that does not come out whole): every child is rewritten in scan order
                    j.pl_head = 0;
                    j.pl_tail = 0;
                    j.pl_placed = 0;
                    j.sc_cn = 0;
                    j.sc_slot = 0;
                    j.phase = Phase::RingScan;
                } else {
                    j.phase = Phase::RingClose;
                }
                1
            }
            Phase::RingScan => {
                let Some((ci, at)) = self.next_record(&mut j.sc_cn, &mut j.sc_slot) else {
                    j.phase = Phase::RingClose;
                    return 1;
                };
                if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, ci, at) {
                    if r.parent == j.ring_p && self.nd(&id).is_some() {
                        let mut st = Placing { head: if j.pl_head == 0 { None } else { Some(j.pl_head) }, tail: if j.pl_tail == 0 { None } else { Some(j.pl_tail) }, placed: j.pl_placed };
                        self.place(id, &mut st);
                        j.pl_head = st.head.unwrap_or(0);
                        j.pl_tail = st.tail.unwrap_or(0);
                        j.pl_placed = st.placed;
                    }
                }
                1
            }
            Phase::RingClose => {
                let st = Placing { head: if j.pl_head == 0 { None } else { Some(j.pl_head) }, tail: if j.pl_tail == 0 { None } else { Some(j.pl_tail) }, placed: j.pl_placed };
                let p = j.ring_p;
                self.ring_close(p, &st);
                j.phase = Phase::Rings;
                1
            }
            Phase::CnNext => {
                if j.cn_at >= j.cn_slots {
                    j.phase = Phase::CnTail;
                    return 1;
                }
                let (i, at) = (j.cn_idx, j.cn_at);
                j.cn_at = j.cn_at.saturating_add(1);
                if let Some(Some(w)) = self.c.nodes.slot_word_in(&self.spaces.obj_ram, i, at) {
                    // an occupied slot: it becomes the target of a leaf-first walk, from scratch
                    let place = (u64::from(i) << 8) | (at as u64 & 0xFF);
                    j.slot = at;
                    j.w = w;
                    j.key = if w != 0 { w } else { place };
                    j.x = 0;
                    j.x_target = true;
                    j.depth = 0;
                    j.cur_cn = 0;
                    j.cur_slot = 0;
                    j.found = 0;
                    j.reb0 = 0;
                    j.reb1 = 0;
                    j.ret_rings = false;
                    j.phase = Phase::Walk;
                }
                1
            }
            Phase::CnTail => {
                let (id, i) = (j.cn_id, j.cn_idx);
                self.drop_roots_of_cnode(id);
                if let Some(e) = self.c.cn_by_idx.get_mut(usize::from(i)) {
                    *e = 0;
                }
                self.c.nodes.unregister_cnode(&mut self.spaces.obj_ram, i);
                let _ = self.c.cn_free.push(i); // O(1), no allocation (CNFREE-1)
                rep.contained = rep.contained.saturating_add(1);
                Self::log_event(log, DOM_CNODE, id, Outcome::Contained);
                j.phase = Phase::Done;
                HEAVY_FUEL
            }
            Phase::Done => 1,
        }
    }

    /// Whether the record whose `parent` word is `parent` is a child of the cursor: the target by PLACE (every id that may have been in the damaged slot), a record by exact id.
    fn is_child_of_cursor(&self, j: &Job, parent: u64) -> bool {
        if parent == 0 {
            return false;
        }
        if j.x_target {
            self.names_target_place(j, parent)
        } else {
            parent == j.x
        }
    }

    /// Whether the id names the place of the damaged target slot.
    fn names_target_place(&self, j: &Job, id: u64) -> bool {
        match nodeid::NodeId::from_raw(id) {
            Some(n) => n.cn_idx() == j.cn_idx && usize::from(n.slot_no()) == j.slot,
            None => false,
        }
    }

    /// Whether a containment job holds the capability `id` as its cursor: a derivation under it is REFUSED (`CsError::Busy`), so nothing can add a child to the record the job is about to
    /// withdraw (F29-CONTAIN-PREEMPT-1, the livelock rule: O(1), a compare with the job's cursor).
    pub(crate) fn contain_holds(&self, id: u64) -> bool {
        // PLANT (feature `plant_contain_restart_on_insert`): nothing is refused; a derivation under the cursor goes through and RESTARTS the scan instead (`contain_note_reparent` in `derive_ids`)
        if cfg!(feature = "plant_contain_restart_on_insert") {
            return false;
        }
        self.contain_cursor_is(id)
    }

    /// Whether the running job's cursor is the capability `id` (the real compare, whatever a plant does to the refusal).
    pub(crate) fn contain_cursor_is(&self, id: u64) -> bool {
        match self.c.contain {
            Some(j) => {
                if matches!(j.phase, Phase::Done) {
                    return false;
                }
                if j.x_target {
                    self.names_target_place(&j, id)
                } else {
                    j.x == id
                }
            }
            None => false,
        }
    }

    /// A delete is about to re-parent the children of a record under `parent`: when `parent` is the job's cursor the scan starts again (each such delete removes a record, so the live count falls:
    /// the restart cannot livelock).
    pub(crate) fn contain_note_reparent(&mut self, parent: u64) {
        if self.contain_cursor_is(parent) {
            if let Some(j) = self.c.contain.as_mut() {
                j.cur_cn = 0;
                j.cur_slot = 0;
            }
        }
    }

    /// How many records name the place `(cn_idx, slot)` as their parent (a counted scan of the records: the kernel assertion only).
    #[cfg(feature = "fault_injection")]
    fn count_kids_of_place(&self, cn_idx: u16, slot: usize) -> usize {
        let (mut cn, mut sl) = (0u64, 0usize);
        let mut n = 0usize;
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut sl) else { break };
            if let Some((_, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if let Some(pn) = nodeid::NodeId::from_raw(r.parent) {
                    if pn.cn_idx() == cn_idx && usize::from(pn.slot_no()) == slot {
                        n = n.saturating_add(1);
                    }
                }
            }
        }
        n
    }

    fn log_event(log: &mut Log, domain: u64, key: u64, outcome: Outcome) {
        log.record(synthyrion_kheal::Event { domain, key, index: 0, outcome });
    }

    /// Withdraw the capability `m` from the ring of the object it keeps alive and act on what that found.
    fn contain_born(&mut self, j: &mut Job, m: u64) {
        match self.born_withdraw_one(m) {
            BornW::Nothing => {}
            // CONTAIN-ORPHAN-1 (K = 0): the object lost its last keeper: it is an ORPHAN now (flag set, ring empty); the object scrub finds it. Nothing is queued here.
            BornW::Expand(_) => {}
            BornW::Rebuild(o) => Self::note_rebuild(j, o),
        }
    }

    fn note_rebuild(j: &mut Job, o: u64) {
        if j.reb0 == 0 {
            j.reb0 = o;
        } else {
            j.reb1 = o;
        }
    }

    /// Rebuild the ring of object `o` from the capability records' own `obj` words, without a list: every slot whose verified record names `o` is linked, the header points at the first. No
    /// record names it: the object is going (its destruction is deferred), as when the last capability was deleted.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn born_rebuild_free(&mut self, o: u64) {
        let (mut cn, mut slot) = (0u64, 0usize);
        let (mut first, mut last, mut count) = (None::<u32>, 0u32, 0usize);
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if r.obj == Some(o) {
                    if let Some(p) = bornglue::place_of(id) {
                        if first.is_none() {
                            first = Some(p);
                        }
                        last = p;
                        count = count.saturating_add(1);
                    }
                }
            }
        }
        let Some(first) = first else {
            let _ = count;
            // no record names it: the ring is empty (an ORPHAN if it had a keeper; the object scrub collects it, nothing is queued here)
            self.born_clear_head(o);
            return;
        };
        // second scan, one place behind: a place gets its `next` when the following place is seen
        let (mut cn, mut slot) = (0u64, 0usize);
        let mut held: Option<(u32, u32)> = None;
        let mut prev = last;
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) else { continue };
            if r.obj != Some(o) {
                continue;
            }
            let Some(p) = bornglue::place_of(id) else { continue };
            let mut ring = bornglue::KRing { nodes: &mut self.c.nodes, objs: &self.o.objs, sp: &mut self.spaces, o };
            if let Some((q, qprev)) = held {
                let _ = ring.ring_set_cell(q, Some((p, qprev)));
            }
            held = Some((p, prev));
            prev = p;
        }
        let mut ring = bornglue::KRing { nodes: &mut self.c.nodes, objs: &self.o.objs, sp: &mut self.spaces, o };
        if let Some((q, qprev)) = held {
            let _ = ring.ring_set_cell(q, Some((first, qprev)));
        }
        let _ = ring.ring_set_head(Some(first));
    }

    // ───────────────────────────── the sibling ring of a parent, rebuilt without a list ─────────────────────────────

    /// Whether `c` is a child of `p`: a record that verifies and names `p` as its parent.
    fn is_kid(&self, c: u64, p: u64) -> bool {
        match self.nd(&c) {
            Some(n) => match n.parent {
                Some(q) => q == p,
                None => false,
            },
            None => false,
        }
    }

    /// How many children `p` has (a counted scan of the records).
    #[cfg(feature = "fault_injection")]
    fn count_kids(&self, p: u64) -> usize {
        let (mut cn, mut slot) = (0u64, 0usize);
        let mut n = 0usize;
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            if let Some((_, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if r.parent == p {
                    n = n.saturating_add(1);
                }
            }
        }
        n
    }

    /// Append the child `c` to the ring being built: the previous tail's `next` and `c`'s `prev` are written; the first placed gets itself as `prev` for now (so it is no segment head again).
    fn place(&mut self, c: u64, st: &mut Placing) {
        match st.tail {
            None => {
                st.head = Some(c);
                if let Some(mut n) = self.nd(&c) {
                    n.prev = Some(c);
                    let _ = self.nd_put(c, &n);
                }
            }
            Some(t) => {
                if let Some(mut tn) = self.nd(&t) {
                    tn.next = Some(c);
                    let _ = self.nd_put(t, &tn);
                }
                if let Some(mut n) = self.nd(&c) {
                    n.prev = Some(t);
                    let _ = self.nd_put(c, &n);
                }
            }
        }
        st.tail = Some(c);
        st.placed = st.placed.saturating_add(1);
    }

    /// Follow `next` from `start` while the record is a child of `p`, placing each (at most `n` steps; a return to the first placed ends the walk).
    #[cfg(feature = "fault_injection")]
    fn chain(&mut self, start: u64, p: u64, n: usize, st: &mut Placing) {
        let mut cur = Some(start);
        let mut steps = 0usize;
        while let Some(c) = cur {
            if steps > n || st.head == Some(c) || !self.is_kid(c, p) {
                break;
            }
            self.place(c, st);
            cur = match self.nd(&c) {
                Some(x) => x.next,
                None => None,
            };
            steps = steps.saturating_add(1);
        }
    }

    /// The smallest child of `p` above `lo` whose `prev` is not a child of `p` (a segment head), by one scan.
    #[cfg(feature = "fault_injection")]
    fn min_head(&self, p: u64, lo: u64) -> Option<u64> {
        let (mut cn, mut slot) = (0u64, 0usize);
        let mut best: Option<u64> = None;
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if r.parent == p && id > lo && (r.prev == 0 || !self.is_kid(r.prev, p)) {
                    let better = match best {
                        Some(b) => id < b,
                        None => true,
                    };
                    if better {
                        best = Some(id);
                    }
                }
            }
        }
        best
    }

    /// Place every child of `p` in the order a scan finds them (the fallback, and what a pure cycle starts from).
    #[cfg(feature = "fault_injection")]
    fn place_in_scan_order(&mut self, p: u64, st: &mut Placing) {
        let (mut cn, mut slot) = (0u64, 0usize);
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if r.parent == p && self.nd(&id).is_some() {
                    self.place(id, st);
                }
            }
        }
    }

    /// The first child of `p` a scan finds.
    #[cfg(feature = "fault_injection")]
    fn first_kid_in_scan(&self, p: u64) -> Option<u64> {
        let (mut cn, mut slot) = (0u64, 0usize);
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if r.parent == p {
                    return Some(id);
                }
            }
        }
        None
    }

    /// Rebuild the sibling ring of `p` from the records that name it, in the order the old containment chose (review of sched_2b2d, finding 13): the first child's chain when it survived, then
    /// each segment head in ascending order, then (when nothing was placed) a pure cycle from the first child a scan finds. NO list: placement relinks as it goes, and a ring that does not come out
    /// whole (every child placed once, the walk from the head closing after exactly that many steps) is rewritten in scan order, which is whole by construction.
    /// PLANT (feature `plant_contain_resorts_ring`): the order is the scan order.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn ring_rebuild_free(&mut self, p: u64) {
        let n = self.count_kids(p);
        if n == 0 {
            if let Some(mut pn) = self.nd(&p) {
                pn.first = None;
                let _ = self.nd_put(p, &pn);
            }
            return;
        }
        let first = match self.nd(&p) {
            Some(x) => x.first,
            None => None,
        };
        let mut st = Placing { head: None, tail: None, placed: 0 };
        if cfg!(feature = "plant_contain_resorts_ring") {
            self.place_in_scan_order(p, &mut st);
        } else {
            if let Some(f) = first {
                if self.is_kid(f, p) {
                    self.chain(f, p, n, &mut st);
                }
            }
            let mut lo = 0u64;
            for _ in 0..n {
                let Some(h) = self.min_head(p, lo) else { break };
                lo = h;
                self.chain(h, p, n, &mut st);
            }
            if st.placed == 0 {
                if let Some(k) = self.first_kid_in_scan(p) {
                    self.chain(k, p, n, &mut st);
                }
            }
        }
        if st.placed != n {
            // an anomaly (a ring that does not come out whole): every child is rewritten in scan order
            st = Placing { head: None, tail: None, placed: 0 };
            self.place_in_scan_order(p, &mut st);
        }
        self.ring_close(p, &st);
    }

    /// Close the ring: the tail's `next` is the head, the head's `prev` is the tail, the parent's `first` is the head.
    fn ring_close(&mut self, p: u64, st: &Placing) {
        if let (Some(h), Some(t)) = (st.head, st.tail) {
            if let Some(mut tn) = self.nd(&t) {
                tn.next = Some(h);
                let _ = self.nd_put(t, &tn);
            }
            if let Some(mut hn) = self.nd(&h) {
                hn.prev = Some(t);
                let _ = self.nd_put(h, &hn);
            }
            if let Some(mut pn) = self.nd(&p) {
                pn.first = Some(h);
                let _ = self.nd_put(p, &pn);
            }
        }
    }
}

#[allow(dead_code)]
const _UNUSED: u64 = DOM_CNODE;

impl Kernel {
    /// Contain the record in `(cn_idx, slot)` from the scrub step: start the job when none runs and give it one bounded step (it resumes on the next).
    pub(crate) fn cap_contain_slot(&mut self, cn_idx: u16, slot: usize, rep: &mut CapReport, log: &mut Log) {
        self.contain_slot_job(cn_idx, slot, rep, log);
    }

    /// Contain the record in `(cn_idx, slot)`: START the job and return (restartable: the scrub steps and the destruction work resume it; a capability that is going stays until the job withdraws it).
    pub(crate) fn cap_contain_slot_now(&mut self, cn_idx: u16, slot: usize, _rep: &mut CapReport, _log: &mut Log) {
        self.contain_start_slot(cn_idx, slot);
    }

    /// The OLD finish-in-call version (the oracle of the restartable teardown and the test hook `selfheal_contain_node_job`): a job that is running is finished first, then this one is started
    /// and finished (`FINISH_ROUNDS` rounds: not preemptible; `fault_injection` only).
    #[cfg(feature = "fault_injection")]
    pub(crate) fn cap_contain_slot_finish(&mut self, cn_idx: u16, slot: usize, rep: &mut CapReport, log: &mut Log) {
        self.contain_finish(rep, log);
        self.contain_slot_job(cn_idx, slot, rep, log);
        self.contain_finish(rep, log);
    }

    /// TEST HOOK: contain the capability `id` with the list-free job and finish it. `false` when `id` is not an id.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_node_job(&mut self, id: u64) -> bool {
        let Some(n) = nodeid::NodeId::from_raw(id) else { return false };
        let (mut rep, mut log) = (CapReport::default(), Log::default());
        self.cap_contain_slot_finish(n.cn_idx(), usize::from(n.slot_no()), &mut rep, &mut log);
        true
    }

    /// TEST HOOK: contain the CNode `id` with the restartable job, run to its end.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_cnode_job(&mut self, id: u64) {
        let (mut rep, mut log) = (CapReport::default(), Log::default());
        self.contain_finish(&mut rep, &mut log);
        self.cap_contain_cnode(id, &mut rep, &mut log);
        self.contain_finish(&mut rep, &mut log);
    }

    /// TEST HOOK: start the CNode containment of `id` (the CNode is marked dying) WITHOUT running a step.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_cnode_start(&mut self, id: u64) {
        let (mut rep, mut log) = (CapReport::default(), Log::default());
        self.cap_contain_cnode(id, &mut rep, &mut log);
    }

    /// TEST HOOK: contain the CNode `id` with the OLD finish-in-call version (the oracle).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_cnode_oracle(&mut self, id: u64) {
        let (mut rep, mut log) = (CapReport::default(), Log::default());
        self.cap_contain_cnode_in_call(id, &mut rep, &mut log);
    }

    /// TEST HOOK: contain the capability `id` with the PRE-REWRITE heap version (the differential oracle, `capheal.rs`).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_node_oracle(&mut self, id: u64) -> bool {
        let Some(n) = nodeid::NodeId::from_raw(id) else { return false };
        let (mut rep, mut log) = (CapReport::default(), Log::default());
        self.cap_contain_slot_heap(n.cn_idx(), usize::from(n.slot_no()), &mut rep, &mut log);
        true
    }

    /// TEST HOOK: the running job's progress state `(phase rank, depth, scan cursor cn, scan cursor slot, cursor is the target, cursor id)`; `None` when no job runs. The convergence test checks that
    /// (live records, MAX_CAP_NODES - depth, scan position) falls in lexicographic order on EVERY step.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_state(&self) -> Option<(u8, u32, u64, usize, bool, u64)> {
        // the phase RANK falls as the job moves through its phases (Walk 6, Leaf 5, Born0 4, Remove0 3, Rebuild0 2, Rings 1, Done 0): the second component of the progress measure
        self.c.contain.map(|j| {
            let rank = match j.phase {
                Phase::CnNext | Phase::CnTail => 7,
                Phase::Walk => 6,
                Phase::Leaf => 5,
                Phase::Born0 => 4,
                Phase::Remove0 => 3,
                Phase::BvCount => 9,
                Phase::BvWalk => 8,
                Phase::Rebuild0 | Phase::RebA | Phase::RebB => 2,
                Phase::Rings | Phase::RingCount | Phase::RingChain | Phase::RingMin | Phase::RingFirstKid | Phase::RingScan | Phase::RingCheck | Phase::RingClose => 1,
                Phase::Done => 0,
            };
            (rank, j.depth, j.cur_cn, j.cur_slot, j.x_target, j.x)
        })
    }

    /// TEST HOOK: one containment step (`cap_contain_members`) with nothing else.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_step(&mut self) {
        let (mut rep, mut log) = (CapReport::default(), Log::default());
        let _ = self.cap_contain_members(CONTAIN_FUEL, &mut rep, &mut log);
    }

    /// TEST HOOK: start the leaf-first containment of the capability `id` WITHOUT running a step. `false` when `id` is not an id.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_start(&mut self, id: u64) -> bool {
        let Some(n) = nodeid::NodeId::from_raw(id) else { return false };
        if self.c.contain.is_none() {
            let (cn_idx, slot) = (n.cn_idx(), usize::from(n.slot_no()));
            let place = (u64::from(cn_idx) << 8) | (slot as u64 & 0xFF);
            let w = match self.c.nodes.slot_word_in(&self.spaces.obj_ram, cn_idx, slot) {
                Some(Some(w)) => w,
                _ => 0,
            };
            self.c.contain = Some(Job::new(cn_idx, slot, w, if w != 0 { w } else { place }));
        }
        true
    }

    /// TEST HOOK: suppress the immediate destruction queued when an object's last capability goes: the object scrub's orphan arm must then find and destroy it (the differential test, the liveness test).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_suppress_immediate_expand(&mut self, on: bool) {
        self.c.suppress_expand = on;
    }

    /// TEST HOOK: the `(cn_idx, slot)` a capability id names (`None` when `id` is not an id).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_node_slot(&self, id: u64) -> Option<(u16, usize)> {
        nodeid::NodeId::from_raw(id).map(|n| (n.cn_idx(), usize::from(n.slot_no())))
    }

    /// TEST HOOK: fill the fixed deferred ring to its capacity with a harmless entry (an object id that names nothing); how many entries it holds.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_fill_deferred(&mut self) -> usize {
        for _ in 0..EXPAND_DEFER_MAX {
            if !self.c.defer.push(0xFFFF_0000_0000_0001) {
                break;
            }
        }
        self.c.defer.len()
    }

    /// TEST HOOK: queue up to `n` REAL objects (those with a parent: frames, notifications, CNodes ...) as destruction roots, WITHOUT destroying them; the length of the queue afterwards. (Replaces the old hook that
    /// pushed items naming nothing onto the work stack: a root needs a header to carry its link.)
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_queue_roots(&mut self, n: usize) -> usize {
        let ids: Vec<u64> = self.o.objs.ids(&self.spaces).into_iter().filter(|id| self.o.objs.get(&self.spaces, id).is_some_and(|o| o.parent_is_some())).take(n).collect();
        for id in ids {
            let _ = self.dq_push_root(id);
        }
        self.dq_len()
    }

    /// TEST HOOK: queued destruction work plus what a containment or the orphan arm deferred.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_pending_total(&self) -> usize {
        self.pending_total()
    }

    /// TEST HOOK: switch the object scrub's orphan arm off (a pure immediate-path oracle kernel).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_disable_orphan_arm(&mut self, off: bool) {
        self.c.no_orphan_arm = off;
    }

    /// TEST HOOK: rebuild the sibling ring of capability `id` with the OLD in-call algorithm (the differential oracle for the resumable rebuild; `fault_injection` only).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_ring_rebuild_oracle(&mut self, id: u64) {
        self.ring_rebuild_free(id);
    }

    /// TEST HOOK: rebuild the sibling ring of capability `id` with the NEW resumable machine, run to its end; the number of steps it took (one record or one placement each).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_ring_rebuild_resumable(&mut self, id: u64) -> usize {
        let mut j = Job::new(0, 0, 0, 0);
        j.phase = Phase::RingCount;
        j.ring_p = id;
        let (mut rep, mut log) = (CapReport::default(), Log::default());
        let mut steps = 0usize;
        while !matches!(j.phase, Phase::Rings) && steps < 8_000_000 {
            if self.contain_one(&mut j, &mut rep, &mut log) == 0 {
                break;
            }
            steps = steps.saturating_add(1);
        }
        steps
    }

    /// TEST HOOK: overwrite the `first`, `next` and `prev` words of capability record `id` (0 = none; the parent word and everything else stay). `false` when `id` names no record that reads.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_set_links(&mut self, id: u64, first: u64, next: u64, prev: u64) -> bool {
        let Some(mut n) = self.nd(&id) else { return false };
        n.first = if first == 0 { None } else { Some(first) };
        n.next = if next == 0 { None } else { Some(next) };
        n.prev = if prev == 0 { None } else { Some(prev) };
        self.nd_put(id, &n)
    }

    /// TEST HOOK: rebuild the keeper ring of object `o` with the OLD in-call algorithm (the differential oracle for the resumable rebuild; `fault_injection` only).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_born_rebuild_oracle(&mut self, o: u64) {
        self.born_rebuild_free(o);
    }

    /// TEST HOOK: the number of orphans the scrub's orphan arm has queued so far.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_orphans_found(&self) -> u64 {
        self.c.orphans_found
    }

    /// TEST HOOK: whether the object `id` is alive (not destroyed).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_obj_alive(&self, id: u64) -> bool {
        self.object_alive(id)
    }

    /// TEST HOOK: a containment job is running.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_running(&self) -> bool {
        self.c.contain.is_some()
    }

    /// TEST HOOK: destructions deferred and not yet moved onto the work stack.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_contain_deferred(&self) -> usize {
        self.c.defer.len()
    }
}

#[cfg(feature = "fault_injection")]
impl Kernel {
    /// TEST HOOK (the planted interleave of tests/selfheal_contain_listfree.rs): rewrite the record `id` so that its `parent` is `parent` (an id that does not resolve), sealed as a normal
    /// write: a half-finished teardown that left a child behind. `false` when the record does not read.
    pub fn selfheal_plant_dangling_parent(&mut self, id: u64, parent: u64) -> bool {
        let Some(mut n) = self.nd(&id) else { return false };
        n.parent = Some(parent);
        self.nd_put(id, &n)
    }
}

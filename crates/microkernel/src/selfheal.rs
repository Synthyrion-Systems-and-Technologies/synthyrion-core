// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELF-HEAL (L5-PREFREEZE-1, T2.11): the kernel's side of bit-flip resilience. The tables are guarded (check words and parity in `synthyrion_kheal`; a working copy beside a
//! guarded copy in `guardmap.rs`); this file is the SCRUBBER TICK that walks them under a budget, the COUNTERS and LOG, and the CONTAINMENT of a page table that cannot be repaired
//! (the capability, object-header and scheduling-context tables contain in `cspace/capheal.rs` and `objects/objheal.rs`).
//!
//! * `selfheal_step(budget)` verifies at most `budget` units of protected state per call, spread round-robin over EIGHT tables (the page tables, the capability records, the
//!   CNode slot words, the task roots, the region bookkeeping, the queued destruction work, the object headers, the scheduling contexts), so a budget of 1 still visits every table
//!   in 8 calls. It also heals ONE suspect item per table (the one a reader last found bad): that extra work is bounded by one item. A repairable flip is repaired in place; the call
//!   returns what it saw. A timer tick runs it ONCE through `Kernel::scrub_on_tick` (selfheal_tick.rs), called by the boot crate that owns the tick (see its `tick` documentation; the lean release loader has no tick and does not run it); nothing here loops without a bound.
//! * An UNREPAIRABLE page table poisons its space (`synthyrion_vmm::AddressSpace::is_poisoned`): `map` is already refused. Here the OWNERS are contained: every task placed in
//!   that space is retired (`reap_tasks_of`, which bounces their undelivered messages and settles their calls). The frames of a poisoned tree are QUARANTINED: they are not
//!   returned to the allocator, because the tree that says which frames are live cannot be trusted (a leak is the safe error; freeing a live frame is not).
//! * The KERNEL's own address space cannot be contained by killing its owner. If it is poisoned the kernel records it (`selfheal_kernel_space_poisoned`) and keeps refusing
//!   maps in it; what the platform does next (reboot into the measured start kernel, T2.11 phase 1) is the caller's policy.
//!
//! What this is NOT: cryptography (the check words are CRC-32C, see `synthyrion_kheal`), a defence against a deliberate writer (the sealed capabilities are that), or a repair
//! of anything outside a guarded table (heap metadata, code, stacks, the order of the work stack, the id counters).
use super::*;
use synthyrion_kheal::{Event, FaultLog, KeyScrubber, Outcome, RegionStep, ScrubStats, KHEAL_STEP_BUDGET, KHEAL_STEP_REGIONS};
use synthyrion_vmm::PT_DOMAIN;

/// Events kept in the log ring.
pub const SELFHEAL_LOG: usize = 64;

/// The tables one step spreads its budget over.
pub const CLASSES: usize = 8;

#[derive(Clone, Debug, Default)]
pub(crate) struct KernelH {
    scrub: KeyScrubber,
    log: FaultLog<SELFHEAL_LOG>,
    /// SELFHEAL-STEP-PLAN-1 (2): the root whose tasks the retirement JOB is retiring (0 = no job), the next task id it examines, and how many poisoned spaces are not fully retired yet (the scheduler's fast
    /// path: 0 means nothing is checked). The poisoned/contained marks themselves are bytes of the root's own record (`rootidx.rs`), not a set here.
    retire_root: u64,
    retire_cursor: u64,
    /// REGION-DROP-STEP-1: the next task id the region-drain step examines (a retiring row it has not finished stays the cursor). A scalar: no task-keyed set.
    drain_cursor: u64,
    /// REGION-DROP-STEP-1: how many rows are RETIRING (a scalar count, NOT a set keyed by task) and the id of one of them (0 = none known): what lets an allocation reclaim on demand in O(1), in any image,
    /// without waiting for the timer tick. A count that drifts high only costs a bounded scan; it can never go below zero (saturating).
    retiring: u32,
    retiring_hint: u64,
    poison_pending: u32,
    kernel_space_poisoned: bool,
    /// The capability scrubber's cursor (cspace/capheal.rs).
    cap: crate::cspace::capheal::CapCursor,
    /// The object scrubber's cursor (objects/objheal.rs).
    obj: crate::objects::objheal::ObjCursor,
    /// Capability-table items withdrawn or neutralised because they could not be repaired.
    cap_contained: u64,
    /// Object headers and scheduling contexts condemned because they could not be repaired.
    obj_contained: u64,
    /// Which table the next unit of budget goes to.
    rr: usize,
    /// Steps the capability and object jobs have taken in all (SCRUB-BUDGET-1: each is charged to the call's budget; a test hook reads the total to prove no call exceeded its budget). fault_injection builds only.
    #[cfg(feature = "fault_injection")]
    job_steps: u64,
    /// Which call of a budget-1 pair the jobs get their one step in (SCRUB-BUDGET-1 detection fairness: at budget 1 the calls ALTERNATE between the jobs and the tables).
    job_turn: bool,
    /// The units the last `selfheal_step` ALLOTTED to each of the CLASSES tables (before the jobs were charged): a test hook reads them to prove the round-robin reaches every class. fault_injection builds only.
    #[cfg(feature = "fault_injection")]
    last_alloc: [usize; CLASSES],
    /// How many task rows the last step was allowed to scrub: a COUNT of rows (`budget / 2` at most TASK_SCRUB_PER_STEP), NOT a set of task ids, so it is not keyed by task. fault_injection builds only.
    #[cfg(feature = "fault_injection")]
    last_task_rows: usize,
    /// The task-frame scrubber's cursor: the next task id to look at (0 starts a pass).
    task_cur: u64,
    /// Timer ticks that reached [`Kernel::scrub_on_tick`] (selfheal_tick.rs).
    pub(crate) tick_scrubs: u64,
}

/// **How many task rows one `selfheal_step` scrubs** (HEAP-1 unit 1b-2, rulings 2026-11-10). A framed row defers its repairs to the next update of a piece or to this scrubber, so the deferral is
/// bounded by the scrub PERIOD, which HOLDS FOR A BUDGET OF AT LEAST `2 * TASK_SCRUB_PER_STEP` (4; a budget of 1 scrubs no task row so that it starves no table; the quota comes OUT of the budget, one
/// unit per row, so a step never exceeds its budget; the tick hook's `TICK_SCRUB_UNITS` must therefore be at least 4), STATED PER `selfheal_step` CALL (SCHEDULING OF `selfheal_step` IS NOT GUARANTEED TODAY: finding SELFHEAL-UNSCHEDULED-1, the tick hook is RELEASE-SEAL's): every framed row is visited at least once in `TASK_SCRUB_PERIOD_STEPS` consecutive `selfheal_step` calls, at most `MAX_TASKS / TASK_SCRUB_PER_STEP` = 2,048 steps for a
/// full table (and `ceil(live rows / 2)` for fewer), the quota being independent of the caller's budget. THE RISK, stated: while a block waits for its repair a second fault can land on the SAME
/// block, and two faults in one block are not repairable (reads then fail closed); the period is the window in which that can happen.
pub const TASK_SCRUB_PER_STEP: usize = 2;

/// The task ids one retirement step examines (the most `TaskTable::ids_from` fills in a call, IDS_FROM_MAX): a step retires AT MOST ONE task (one retire unit) and scans at most this many ids of the task table, so a space with few tasks among many costs
/// `ceil(table ids / RETIRE_SCAN_PER_STEP)` steps in all, plus one per victim.
pub const RETIRE_SCAN_PER_STEP: usize = 2;
// The WCET constants table names this capacity (the table check compares the source's `const NAME: usize = <literal>;` with its row). It is the length of the id buffer one retirement step fills and the end of the
// counted loop that walks it (`let mut ids = [0u64; RETIRE_SCAN_PER_STEP]`, `for i in 0..RETIRE_SCAN_PER_STEP`), and the test's derived step count divides by it: one number, three uses, so the pin below guards them all.
const _: () = assert!(RETIRE_SCAN_PER_STEP == crate::tasktable::IDS_FROM_MAX && RETIRE_SCAN_PER_STEP == 2, "RETIRE_SCAN_PER_STEP is the retirement step's id buffer and loop end, and TaskTable::ids_from fills at most IDS_FROM_MAX ids a call (TASKSIDE-INDEX-1): a larger buffer would make the step read a short fill as an exhausted table. Change the WCET constants row and the loop row with it");
/// The iterations of the page-table scrub's walk over regions in one `selfheal_step`: the slots verified (KHEAL_STEP_BUDGET) plus the regions walked past (KHEAL_STEP_REGIONS) plus one. ONE constant: the loop binder reads a
/// constant range end named as the row's own capacity, not a sum computed in the body.
pub const REGION_WALK_ITERS: usize = 8193;
// The WCET constants table names this capacity as a literal (the table check compares the source's `const NAME: usize = <literal>;` with its row); the compile-time assert pins the literal to what it counts, so it cannot drift
// from the two synthyrion_kheal bounds it is made of: one iteration per slot verified, one per region walked past, and the last lookup that finds no region.
const _: () = assert!(REGION_WALK_ITERS == KHEAL_STEP_BUDGET + KHEAL_STEP_REGIONS + 1, "REGION_WALK_ITERS counts KHEAL_STEP_BUDGET slots + KHEAL_STEP_REGIONS regions + 1: change the WCET constants row with it");
/// The most `selfheal_step` calls between two visits of the same framed task row.
pub const TASK_SCRUB_PERIOD_STEPS: usize = crate::MAX_TASKS.div_ceil(TASK_SCRUB_PER_STEP);
/// The fault-log domain of a task frame ("TASK").
const TASK_DOMAIN: u64 = 0x5441_534B;

/// The most units one `selfheal_step` call spends over the eight tables, whatever budget the caller passes (PREEMPTIBLE-LONG-OPS-1: a source constant, so the step's cost has a ceiling).
pub const MAX_SCRUB_UNITS: usize = 4096;

/// How a step's budget is shared round-robin over the eight tables, and where the round-robin stands afterwards. Extracted so the verdict can be tested through its own inputs.
pub fn selfheal_units(rr: usize, budget: usize) -> ([usize; CLASSES], usize) {
    // The ceiling is a source constant, the sharing is closed-form (every table gets `budget / CLASSES`, the first `budget % CLASSES` from the cursor one more): no loop over the caller's number.
    #[cfg(not(feature = "plant_f29b_scrub_budget_unclamped"))]
    let budget = budget.min(MAX_SCRUB_UNITS);
    // Census R1: no checked add in the body (every sum is wrapping on values that cannot reach the limit: budget <= MAX_SCRUB_UNITS, indexes < CLASSES, masks keep rr in range).
    const MASK: usize = CLASSES - 1;
    const _: () = assert!(CLASSES == 8, "the shift and mask below are written for eight tables");
    let (each, extra) = (budget >> 3, budget & MASK);
    let rm = rr & MASK;
    let mut units = [each; CLASSES];
    for k in 0..CLASSES {
        // k's distance from the cursor, going round: tables rm, rm+1, .. rm+extra-1 take one more
        let off = k.wrapping_add(CLASSES).wrapping_sub(rm) & MASK;
        if off < extra {
            if let Some(u) = units.get_mut(k) {
                *u = each.wrapping_add(1);
            }
        }
    }
    (units, rm.wrapping_add(budget) & MASK)
}

impl Kernel {
    /// One BUDGETED scrub step over every protected table. At most `budget` units are verified (spread round-robin over the eight tables), plus one suspect item per table
    /// is healed in full. Returns what the step saw; the log and counters are updated; poisoned spaces have their owners contained.
    pub fn selfheal_step(&mut self, budget: usize) -> ScrubStats {
        let mut seen = ScrubStats::default();
        // A space a reader already found a bad entry in is healed now (one per step), so a user task does not wait a whole pass for a repairable flip.
        // ONE counted pass over the trees that exist (at most ROOT_MAX_RECORDS records; a stated cost of this call, not a cursor): it finds the first space a reader found a bad entry in, and DETECTS the
        // poisoned ones (SELFHEAL-STEP-PLAN-1 (2)): a newly poisoned space is MARKED in its own root record (O(1)): from that moment its tasks are not dispatched and not reachable (`in_poisoned_space`),
        // and its retirement is queued for the job (`retire_step`), one task per step. Nothing is collected, nothing is retired inline.
        let mut suspect: Option<u64> = None;
        let (mut pending, mut next_job) = (0u32, 0u64);
        for i in 0..crate::rootidx::ROOT_MAX_RECORDS {
            if i >= self.spaces.roots.records() {
                break;
            }
            let Some(r) = self.spaces.roots.born_root_at(i) else { continue };
            let (poisoned, needs_heal) = match self.spaces.space(r) {
                Some(s) => (s.is_poisoned(), s.needs_heal()),
                None => (false, false),
            };
            if poisoned {
                self.detect_poisoned(r);
                if self.spaces.roots.poisoned_pending(r) {
                    pending = pending.saturating_add(1);
                    if next_job == 0 {
                        next_job = r;
                    }
                }
            } else if needs_heal && suspect.is_none() {
                suspect = Some(r);
            }
        }
        self.sh.poison_pending = pending;
        if self.sh.retire_root == 0 && next_job != 0 {
            self.sh.retire_root = next_job;
            self.sh.retire_cursor = 0;
        }
        if let Some(root) = suspect {
            if let Some(st) = self.spaces.edit(root, |sp| sp.heal()) {
                // a heal that could not repair poisons the space: it is detected NOW, not at the next pass
                if self.spaces.space(root).is_some_and(|s| s.is_poisoned()) {
                    self.detect_poisoned(root);
                }
                seen.add(st);
                if st.repaired > 0 {
                    self.sh.log.record(Event { domain: PT_DOMAIN, key: root, index: 0, outcome: Outcome::Repaired });
                }
            }
        }
        // the budget, one unit at a time, round-robin over the tables
        // TASK ROWS TAKE THEIR QUOTA OUT OF THE BUDGET (ruling 2026-11-10, "a step never exceeds its budget"): one unit per row, `budget / 2` rows at most `TASK_SCRUB_PER_STEP`, so a budget of 1
        // starves no table (it scrubs no task row) and the eight tables share what is left.
        let task_rows = (budget.min(MAX_SCRUB_UNITS) / 2).min(TASK_SCRUB_PER_STEP);
        let (units, rr) = selfheal_units(self.sh.rr, budget.saturating_sub(task_rows));
        #[cfg(feature = "fault_injection")]
        {
            self.sh.last_alloc = units;
            self.sh.last_task_rows = task_rows;
        }
        // PLANT (feature `plant_scrub_rr_pinned`): the round-robin does not advance, so the spare unit is PINNED to the same table class every call (the allotment-fairness test must FAIL by name)
        if !cfg!(feature = "plant_scrub_rr_pinned") {
            self.sh.rr = rr;
        }
        // SCRUB-BUDGET-1, DETECTION FAIRNESS: the jobs run first and are charged to the budget, but they may never take it ALL: at budget >= 2 they take at most `budget - 1` steps between them (at least one unit
        // of every call goes to the tables, so no damage goes undetected while a long job runs); at budget 1 the calls ALTERNATE (one for the jobs' single step, the next for the tables). Budget 0: none.
        let job_allow = match budget.min(MAX_SCRUB_UNITS) {
            0 => 0,
            1 => {
                self.sh.job_turn = !self.sh.job_turn;
                usize::from(self.sh.job_turn)
            }
            b => b.saturating_sub(1),
        };
        let mut allow = job_allow;
        // the retirement job's step first (one unit of the jobs' allowance), so a poisoned space is emptied whatever the cap and object jobs are doing
        if allow >= 1 && self.retire_step() {
            allow = allow.saturating_sub(1);
        }
        // REGION-DROP-STEP-1: a task retired from anywhere (exit, a fault, a disposed box, the job above) whose region records are not all back yet is finished here, one bounded step
        if allow >= 1 && self.region_drain_step() {
            allow = allow.saturating_sub(1);
        }
        seen.add(self.selfheal_caps([units[1], units[2], units[3], units[4], units[5]], &mut allow));
        seen.add(self.selfheal_objs([units[6], units[7]], &mut allow));
        seen.add(self.selfheal_tasks(task_rows));
        // PREEMPTIBLE-LONG-OPS-1: the page tables are scrubbed from a KEY cursor (a space's root), one `range(cursor..).next()` per region (O(log n), not the O(n) walk of an ordinal), at most
        // KHEAL_STEP_BUDGET slots and KHEAL_STEP_REGIONS regions a call; the cursor persists, so repeated calls finish the pass and a space made or destroyed between calls is neither visited twice nor shifts the rest.
        #[cfg(feature = "plant_selfheal_skip_last_space")]
        let last = self.spaces.roots.born_roots().next_back();
        let mut sc = self.sh.scrub;
        let spaces = &mut self.spaces;
        let log = &mut self.sh.log;
        let mut st = ScrubStats::default();
        let mut left = units[0].min(KHEAL_STEP_BUDGET);
        let mut fresh = 0u64;
        for _ in 0..REGION_WALK_ITERS {
            let first = spaces.roots.first_born_from(sc.key());
            #[cfg(feature = "plant_selfheal_skip_last_space")]
            let first = first.filter(|k| Some(*k) != last);
            let Some((root, from)) = sc.locate(first) else { break };
            if left == 0 {
                break;
            }
            let res = match spaces.edit(root, |sp| sp.scrub(from, left)) {
                Some(r) => {
                    let r: RegionStep = r;
                    // the scrub of this region may have poisoned the space: noted here, detected right after the loop (the borrows of the loop are the space table and the log)
                    if fresh == 0 && spaces.space(root).is_some_and(|s| s.is_poisoned()) {
                        fresh = root;
                    }
                    if r.stats.repaired > 0 {
                        log.record(Event { domain: PT_DOMAIN, key: root, index: from as u64, outcome: Outcome::Repaired });
                    }
                    st.add(r.stats);
                    Some(r)
                }
                None => None,
            };
            left -= sc.advance(res, left);
        }
        self.sh.scrub = sc;
        seen.add(st);
        // a space the page-table scrub just poisoned is detected in THIS call: from here its tasks are not dispatched and not reachable, and its retirement starts next step
        if fresh != 0 {
            self.detect_poisoned(fresh);
        }
        seen
    }

    /// **DETECTION of a poisoned space, O(1)** (SELFHEAL-STEP-PLAN-1 (2)): mark `r` poisoned in its own root record; the first time, log `Contained`, count it pending and start the retirement job when none
    /// runs (the kernel's own space cannot be retired: it is recorded, `selfheal_kernel_space_poisoned`, and finished at once). From the mark on, `in_poisoned_space(r)` is true: the scheduler, the syscall
    /// entry and `deliver` refuse its tasks. Nothing is collected and no task is retired here.
    fn detect_poisoned(&mut self, r: u64) {
        if !self.spaces.roots.mark_poisoned(r) {
            return;
        }
        self.sh.log.record(Event { domain: PT_DOMAIN, key: r, index: 0, outcome: Outcome::Contained });
        if r == KERNEL_ASPACE_ROOT {
            self.sh.kernel_space_poisoned = true;
            self.spaces.roots.mark_contained(r);
            return;
        }
        self.sh.poison_pending = self.sh.poison_pending.saturating_add(1);
        if self.sh.retire_root == 0 {
            self.sh.retire_root = r;
            self.sh.retire_cursor = 0;
        }
    }

    /// **The task frames' share of a step**: scrub the next `TASK_SCRUB_PER_STEP` task ids from the cursor (a pass wraps to 0 when the table runs out). A heap row has no frame and costs nothing.
    /// A repair is logged `Repaired`; a piece that reads damaged is logged `Contained` (it reads as a dead task: fail closed) and nothing is rewritten.
    fn selfheal_tasks(&mut self, rows: usize) -> ScrubStats {
        let mut ids = [0u64; TASK_SCRUB_PER_STEP];
        let want = rows.min(TASK_SCRUB_PER_STEP);
        let mut seen = ScrubStats::default();
        if want == 0 {
            return seen;
        }
        let n = match ids.get_mut(..want) {
            Some(out) => self.tasks.ids_from(self.sh.task_cur, out),
            None => 0,
        };
        for i in 0..TASK_SCRUB_PER_STEP {
            if i >= n {
                break;
            }
            let Some(id) = ids.get(i).copied() else { break };
            let Some(t) = self.tasks.get_mut(&id) else { continue };
            let Some(r) = t.scrub_frame(&mut self.spaces.obj_ram) else { continue };
            // one unit per row visited (the budget's unit), however many pieces it holds
            seen.add(ScrubStats { checked: 1, repaired: r.repaired, unrepairable: r.corrupt });
            if r.repaired > 0 {
                self.sh.log.record(Event { domain: TASK_DOMAIN, key: id, index: 0, outcome: Outcome::Repaired });
            }
            if r.corrupt > 0 {
                self.sh.log.record(Event { domain: TASK_DOMAIN, key: id, index: 1, outcome: Outcome::Contained });
            }
        }
        self.sh.task_cur = if n < want { 0 } else { ids.get(n.wrapping_sub(1)).copied().unwrap_or(0).saturating_add(1) };
        seen
    }

    /// The capability tables' share of a step: heal what a reader last found bad (one item per table), then scrub `units` from the cursors.
    fn selfheal_caps(&mut self, units: crate::cspace::capheal::CapUnits, allow: &mut usize) -> ScrubStats {
        let mut cur = self.sh.cap;
        let mut log = core::mem::take(&mut self.sh.log);
        let mut rep = crate::cspace::capheal::CapReport::default();
        let [bad_node, bad_cn, _, bad_born, _] = self.cap_take_bad();
        if bad_node != 0 {
            self.cap_heal_node(bad_node, &mut rep, &mut log);
        }
        if bad_cn != 0 {
            self.cap_heal_cnode(bad_cn, &mut rep, &mut log);
        }
        if bad_born != 0 {
            let p = bad_born.saturating_sub(1);
            self.cap_heal_born_slot((p >> 8) as u16, (p & 0xFF) as usize, &mut rep, &mut log);
        }
        let before = cur.passes();
        let r = self.cap_scrub(&mut cur, &mut log, units, *allow);
        *allow = allow.saturating_sub(r.job_steps);
        rep.stats.add(r.stats);
        rep.contained += r.contained;
        if cur.passes() > before && rep.stats.unrepairable == 0 {
            self.c.clear_suspect();
        }
        #[cfg(feature = "fault_injection")]
        {
            self.sh.job_steps = self.sh.job_steps.saturating_add(r.job_steps as u64);
        }
        self.sh.cap = cur;
        self.sh.log = log;
        self.sh.cap_contained = self.sh.cap_contained.saturating_add(rep.contained);
        rep.stats
    }

    /// The object tables' share of a step.
    fn selfheal_objs(&mut self, units: [usize; 2], allow: &mut usize) -> ScrubStats {
        let [h_units, s_units] = units;
        let mut cur = self.sh.obj;
        let mut log = core::mem::take(&mut self.sh.log);
        let mut rep = crate::objects::objheal::ObjReport::default();
        let [bad_obj, bad_sc] = self.obj_take_bad();
        if bad_obj != 0 {
            self.obj_heal(bad_obj, &mut rep, &mut log);
        }
        if bad_sc != 0 {
            self.sc_heal(bad_sc, &mut rep, &mut log);
        }
        // OBJ-CONTAIN-2B-1 rule 1: the capability job runs FIRST whenever the object job is waiting on it (the object job never waits inside a call)
        // SCRUB-BUDGET-1: its steps are charged to this call's header units.
        let mut h_units = h_units;
        if self.obj_contain_waits_on_cap() {
            let mut caprep = crate::cspace::capheal::CapReport::default();
            let steps = self.cap_contain_members(h_units.min(*allow), &mut caprep, &mut log);
            h_units = h_units.saturating_sub(steps);
            *allow = allow.saturating_sub(steps);
            #[cfg(feature = "fault_injection")]
            {
                self.sh.job_steps = self.sh.job_steps.saturating_add(steps as u64);
            }
            rep.contained += caprep.contained;
        }
        let before = cur.passes();
        let r = self.obj_scrub(&mut cur, &mut log, [h_units, s_units], *allow);
        *allow = allow.saturating_sub(r.job_steps);
        #[cfg(feature = "fault_injection")]
        {
            self.sh.job_steps = self.sh.job_steps.saturating_add(r.job_steps as u64);
        }
        rep.stats.add(r.stats);
        rep.contained += r.contained;
        if cur.passes() > before && rep.stats.unrepairable == 0 {
            self.obj_clear_suspect();
        }
        self.sh.obj = cur;
        self.sh.log = log;
        self.sh.obj_contained = self.sh.obj_contained.saturating_add(rep.contained);
        rep.stats
    }

    /// Capability-table items (records, CNodes, root bindings, work items) withdrawn or neutralised because they could not be repaired.
    pub fn selfheal_cap_contained(&self) -> u64 {
        self.sh.cap_contained
    }

    /// Object headers and scheduling contexts condemned because they could not be repaired.
    pub fn selfheal_obj_contained(&self) -> u64 {
        self.sh.obj_contained
    }

    /// TEST HOOK: the capability scrub's born-ring position `(CNode id, next slot)`.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_cap_born_cursor(&self) -> (u64, usize) {
        self.sh.cap.born_pos()
    }

    /// TEST HOOK: hold (true) or release (false) the running capability job: while held it takes no step.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_cap_hold_job(&mut self, on: bool) {
        self.c.contain_hold = on;
    }

    /// TEST HOOK: the units the last step ALLOTTED to each of the CLASSES tables, and to the task rows.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_last_alloc(&self) -> ([usize; CLASSES], usize) {
        (self.sh.last_alloc, self.sh.last_task_rows)
    }

    /// TEST HOOK: the steps the capability and object jobs have taken in all (each charged to its call's budget).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_job_steps(&self) -> u64 {
        self.sh.job_steps
    }

    /// Complete scrub passes over every capability table.
    pub fn selfheal_cap_passes(&self) -> u64 {
        self.sh.cap.passes()
    }

    /// TEST HOOK: the locator of the header slot the object scrub's walk stands on.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_obj_cursor(&self) -> u64 {
        self.sh.obj.loc()
    }

    /// Complete scrub passes over the object headers and scheduling contexts.
    pub fn selfheal_obj_passes(&self) -> u64 {
        self.sh.obj.passes()
    }

    /// **THE RETIREMENT JOB'S STEP** (SELFHEAL-STEP-PLAN-1 (2)): retire the tasks of the poisoned space `retire_root`, ONE TASK PER STEP (one retire unit, charged to the call's job allowance). It scans at
    /// most RETIRE_SCAN_PER_STEP task ids from its cursor, retires the first one placed in the space and stops; when the task table runs out the space is marked contained and the job ends (the next
    /// detection pass starts the next queued space). `true` when the step did work (it takes the unit). Retiring a task bounces its undelivered messages and settles its calls (`retire_task`), as
    /// `reap_tasks_of` did. PLANT (`plant_selfheal_no_contain`): the victims are found but not retired. PLANT (`plant_retire_job_multi_unit`): every victim of the scanned ids is retired, not one.
    fn retire_step(&mut self) -> bool {
        let root = self.sh.retire_root;
        if root == 0 {
            return false;
        }
        if !self.spaces.roots.poisoned_pending(root) {
            // the record is gone (the space was destroyed meanwhile) or already done: nothing to retire
            self.sh.retire_root = 0;
            self.sh.retire_cursor = 0;
            return false;
        }
        let mut ids = [0u64; RETIRE_SCAN_PER_STEP];
        let n = self.tasks.ids_from(self.sh.retire_cursor, &mut ids);
        let mut retired = false;
        for i in 0..RETIRE_SCAN_PER_STEP {
            if i >= n {
                break;
            }
            let Some(id) = ids.get(i).copied() else { break };
            self.sh.retire_cursor = id.saturating_add(1);
            let in_space = self.tasks.get(&id).is_some_and(|t| t.core(&self.spaces.obj_ram).aspace_root == root);
            if in_space {
                if !cfg!(feature = "plant_selfheal_no_contain") {
                    self.retire_task(id);
                }
                retired = true;
                if !cfg!(feature = "plant_retire_job_multi_unit") {
                    break;
                }
            }
        }
        if !retired && n < RETIRE_SCAN_PER_STEP {
            self.spaces.roots.mark_contained(root);
            self.sh.retire_root = 0;
            self.sh.retire_cursor = 0;
        }
        true
    }

    /// A row has just become RETIRING (REGION-DROP-STEP-1).
    pub(crate) fn note_row_retiring(&mut self, id: u64) {
        self.sh.retiring = self.sh.retiring.saturating_add(1);
        self.sh.retiring_hint = id;
    }

    /// A retiring row has just gone (REGION-DROP-STEP-1).
    pub(crate) fn note_row_gone(&mut self, id: u64) {
        self.sh.retiring = self.sh.retiring.saturating_sub(1);
        if self.sh.retiring_hint == id {
            self.sh.retiring_hint = 0;
        }
    }

    /// **REGION-DROP-STEP-1: reclaim on demand, in ANY image.** Called at the start of every allocation of a region record (`region_add_with`): when a row is retiring, ONE bounded step of its records is returned
    /// first (at most `REGION_DROP_PER_STEP`; the hinted row in O(1), else the bounded two-id scan of `region_drain_step`). Reclamation therefore never depends on the timer: a task exit that leaves records
    /// behind is paid for by the next mapping, so record frames cannot run out for want of a tick. PLANT (`plant_region_reclaim_on_demand_dropped`): the step is not taken.
    pub(crate) fn region_reclaim_on_demand(&mut self) {
        if self.sh.retiring == 0 || cfg!(feature = "plant_region_reclaim_on_demand_dropped") {
            return;
        }
        let id = self.sh.retiring_hint;
        if id != 0 && self.tasks.get(&id).is_some_and(|t| t.region_retiring()) {
            let _ = self.retire_regions_step(id);
            return;
        }
        self.sh.retiring_hint = 0;
        let _ = self.region_drain_step();
    }

    /// **REGION-DROP-STEP-1: finish the retirement of the tasks whose region records are still being returned.** Looks at the next `RETIRE_SCAN_PER_STEP` task ids from the cursor; for the first RETIRING row
    /// it meets it runs one bounded step (`retire_regions_step`: at most `REGION_DROP_PER_STEP` unlinks, the row goes when its chain is empty) and, while the row stays, keeps the cursor ON it so the next
    /// step resumes there. Returns whether a row was worked on (that is the unit of the job's allowance). A pass over the table ends when the scan reaches its end (cursor back to 0).
    fn region_drain_step(&mut self) -> bool {
        let mut ids = [0u64; RETIRE_SCAN_PER_STEP];
        let n = self.tasks.ids_from(self.sh.drain_cursor, &mut ids);
        let mut worked = false;
        for i in 0..RETIRE_SCAN_PER_STEP {
            if i >= n {
                break;
            }
            let Some(id) = ids.get(i).copied() else { break };
            if self.tasks.get(&id).is_some_and(|t| t.region_retiring()) {
                worked = true;
                self.sh.retiring_hint = id;
                if !self.retire_regions_step(id) {
                    self.sh.drain_cursor = id;
                    return true;
                }
            }
            self.sh.drain_cursor = id.saturating_add(1);
            if worked {
                break;
            }
        }
        if n < RETIRE_SCAN_PER_STEP {
            self.sh.drain_cursor = 0;
        }
        worked
    }

    /// **Whether a task placed in the address space `aspace_root` must not run, be dispatched, make a call or take a message**: its space is POISONED and its retirement is not finished. The
    /// scheduler's candidate tests, the syscall entry and `deliver` ask it. The common case is ONE compare: no space is pending (`poison_pending == 0`); with exactly one pending space it is one
    /// compare of the root with the job's root; only with several queued does it look at the root's record. The kernel's own space (root 0) is never refused (its owner cannot be retired).
    /// PLANT (`plant_poisoned_task_dispatched`): never refused.
    #[inline]
    pub(crate) fn in_poisoned_space(&self, aspace_root: u64) -> bool {
        if cfg!(feature = "plant_poisoned_task_dispatched") {
            return false;
        }
        match self.sh.poison_pending {
            0 => false,
            1 => aspace_root != 0 && aspace_root == self.sh.retire_root,
            _ => aspace_root != 0 && self.spaces.roots.poisoned_pending(aspace_root),
        }
    }

    /// Whether the task `id` is placed in a poisoned space with its retirement pending (the syscall entry's and `deliver`'s question; the cheap check first).
    pub(crate) fn task_in_poisoned_space(&self, id: u64) -> bool {
        self.sh.poison_pending != 0 && self.tasks.get(&id).is_some_and(|t| self.in_poisoned_space(t.core(&self.spaces.obj_ram).aspace_root))
    }

    /// Faults seen so far: `(detected, repaired, contained)`.
    pub fn selfheal_counters(&self) -> (u64, u64, u64) {
        (self.sh.log.detected, self.sh.log.repaired, self.sh.log.contained)
    }

    /// The event `back` places before the newest (0 = newest).
    pub fn selfheal_event(&self, back: usize) -> Option<Event> {
        self.sh.log.recent(back)
    }

    /// Complete scrub passes over every page table.
    pub fn selfheal_passes(&self) -> u64 {
        self.sh.scrub.passes
    }

    /// True once the kernel's OWN address space was found corrupt and could not be repaired.
    pub fn selfheal_kernel_space_poisoned(&self) -> bool {
        self.sh.kernel_space_poisoned
    }

    /// Whether the space `root` is poisoned (its owners were contained).
    pub fn selfheal_space_poisoned(&self, root: u64) -> bool {
        self.spaces.space(root).is_some_and(|s| s.is_poisoned())
    }

    /// The task's address-space root as the kernel keys it (`0` means the kernel's own space).
    pub fn selfheal_root_of(&self, id: u64) -> Option<u64> {
        let t = self.tasks.get(&id)?;
        Some(if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root })
    }

    /// TEST HOOK (feature `fault_injection`): the page-table frames of space `root`, ascending.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_pt_frames(&self, root: u64) -> alloc::vec::Vec<u64> {
        self.spaces.space(root).map(|s| s.table_frames()).unwrap_or_default()
    }

    /// TEST HOOK (feature `fault_injection`): flip one bit of a stored field of a page table. Never in a shipped kernel build.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_pt(&mut self, root: u64, table: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        self.spaces.edit(root, |s| s.inject(table, t, bit)).unwrap_or(false)
    }
}

impl Kernel {
    /// TEST HOOK (SELFHEAL-RETYPE-OVERLAP-1): the `stranded` flag of the untyped `cap` names (needs READ); `None` when the header does not read.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_untyped_stranded(&self, cap: &SealedCap) -> Option<bool> {
        let id = self.obj_cap(cap, Rights::READ, true).ok()?;
        self.o.objs.get(&self.spaces, &id).map(|o| o.is_stranded())
    }
}

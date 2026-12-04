// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29-HEAL unit 2b: CONTAINMENT of an unrepairable object header as a LEAF-FIRST, FUEL-LIMITED, RESTARTABLE job (OBJ-CONTAIN-2B-1; the object tables' counterpart of `cspace/capcontain.rs`).
//!
//! The old containment (`objheal.rs`, kept as `obj_contain_heap`, `fault_injection` only, the differential oracle) built a `Vec` queue, a `BTreeSet`, a members list and a parents list, scanned the
//! whole header table once per member, and finished in one call. This job keeps O(1) state in the kernel (`KernelO::contain`, a `Copy` struct) and finds everything again by scanning the header
//! slots, ONE slot per fuel unit (`ObjMap::scrub_next`, the walk the scrubber uses).
//!
//! * The condemned header `x` cannot be trusted, so the subtree is defined by the PARENT words that still verify. The job keeps a cursor `cur` (starting at `x`): a scan looks for a header whose
//!   parent word names `cur`; found, the cursor DESCENDS to it; a full scan with none found makes `cur` a LEAF, which is handled and removed, and the cursor goes back to the leaf's parent (its
//!   parent word, read before the removal: no stack, no depth cap but a cycle guard). A header is removed ONLY when no header names it as parent, so no parent word dangles after any step.
//! * HANDLING a leaf: (1) it is marked destroy-queued (so the orphan arm of the object scrub, which would queue the destruction of an object that lost its last capability, leaves it alone);
//!   (2) a CNODE is handed to the capability job in O(1) (`contain_cnode_handoff`: marked dying, set as the job target; the old path pushed `Work::CnodeSlots` onto the heap work stack);
//!   (3) every capability that keeps it alive is handed to the capability job, one record at a time (a scan of the records: the keeper ring of an unreadable header cannot be trusted, and a scan
//!   needs no allocation); (4) the header is removed.
//! * THE INTERLOCK (OBJ-CONTAIN-2B-1 rule 1), ONE WAY ONLY: there is ONE capability job slot. When the object job needs it and it is busy, the object job RETURNS (`fuel 0`, its cursor and its
//!   measure unchanged) and is called again: it NEVER waits inside a call, and the capability job NEVER waits on the object job (so no cycle). Progress is the LEXICOGRAPHIC PAIR
//!   (capability-job measure, object-job measure); the driving step (`selfheal_objs`) runs the capability job FIRST whenever the object job is waiting on it.
//! * The ring of the parent of `x` is REBUILT last, by a resumable scan (one header per fuel unit): the kids (readable headers whose parent word names it) are placed oldest first by frame address.
//! * LIVELOCK: a retype under the cursor, or under the parent whose ring is being rebuilt, is refused (`ObjError::Revoking`, an O(1) compare); nothing else can add a child to the header about to be
//!   removed. A retype under a member the cursor has not reached is allowed (it is found by the scan later), so against an adversary that keeps creating objects under unvisited members the
//!   TOTAL completion is not bounded (the seL4 preemptible-revoke property); each CALL is bounded by its fuel.
//!
//! The frames a removed header's object was charged to its region stay charged (a leak until the region is revoked, never a reuse of memory whose owner is unknown): unchanged from the old code.
use super::objheal::{Log, ObjReport};
use super::*;
use crate::objhdr::Loc;
use synthyrion_kheal::Outcome;

/// Fuel one `obj_contain` call spends (a header slot visited costs 1; a removal costs [`OBJ_HEAVY_FUEL`]).
pub const OBJ_CONTAIN_FUEL: usize = 256;
const OBJ_HEAVY_FUEL: usize = 8;
/// The deepest cursor a job descends to: the object tree is as deep as the regions nest, far below it; a cursor deeper than this is treated as a leaf (fail closed: a cycle in the parent words).
pub(crate) const OBJ_DEPTH_MAX: usize = crate::cspace::linktree::WALK_MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    /// The parent of `x`, found before anything goes (an unreadable header cannot name it: a scan of the siblings).
    Parent,
    /// LEAF-FIRST: scan the header slots for a child of the cursor (one slot a fuel unit). Found: descend. None: the cursor is a leaf.
    Walk,
    /// The leaf is marked destroy-queued.
    Mark,
    /// A CNODE leaf is handed to the capability job (O(1)), when the job slot is free.
    CnGo,
    /// ... and waited for.
    CnWait,
    /// Every capability record that keeps the leaf alive is handed to the capability job (a scan of the records, one a fuel unit).
    Keepers,
    /// The leaf's header is removed; the cursor goes back to its parent.
    Remove,
    /// The ring of the parent of `x`: the next kid in creation order (a scan).
    RingPick,
    /// ... the picked kid is linked behind the last placed.
    RingPlace,
    /// ... the ring is closed and the parent points at its first kid.
    RingClose,
    /// VERIFY kind (SCRUB-WALK-1 condition 1): the kids of the parent `x` are COUNTED by a scan (one header slot a fuel unit) ...
    VCount,
    /// ... and the ring is WALKED from `first_child`, one header a fuel unit, until it returns to the start: the walk's length must equal the count (the local link check cannot see a second, disjoint ring).
    VWalk,
    /// IDENT kind: the header slot `loc` does not verify and its id word does not either: a scan for a link word that names the slot gives its id (one header slot a fuel unit) ...
    IdScan,
    /// ... nothing names it: the slot is freed ...
    IdFree,
    /// ... and every CNode index entry that named it is forgotten (one table entry a fuel unit).
    CnForget,
    /// Finished: the caller clears the job.
    Done,
}

/// What the job is for.
#[derive(Clone, Copy, Debug)]
enum Kind {
    /// Condemn the header `x` and its subtree (2b-i).
    Contain,
    /// Verify (and if need be rebuild) the child ring of the parent `x` (2b-ii).
    Verify,
    /// Identify, then condemn or free, the header slot `loc` (2b-ii).
    Ident,
}

/// The job: where it is, the header it is about, the scan cursors. `Copy`, a few words.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ObjJob {
    phase: Phase,
    /// The condemned header and its parent (0 = none known).
    x: u64,
    parent: u64,
    /// The cursor (`x` itself, `cur_is_target`, or a verifying header found by id) and how far below `x` it is.
    cur: u64,
    cur_is_target: bool,
    depth: u32,
    /// The header-slot scan cursor (a locator, 0 = from the start).
    scan: Loc,
    /// The record scan cursor of the keepers, and whether a handoff happened in this pass (the pass is repeated until one finds none).
    kc: u64,
    ks: usize,
    kfound: bool,
    /// The ring rebuild: the last placed (key, id), the best candidate of the scan, the first and last placed.
    lo_key: u64,
    lo_id: u64,
    best_key: u64,
    best_id: u64,
    rf: u64,
    rl: u64,
    kind: Kind,
    /// IDENT: the slot, and the CNode index cursor. VERIFY: the kids counted, the walk's length, its current header and its start, and whether the ring was already rebuilt once.
    loc: Loc,
    cnx: usize,
    vcount: u64,
    vwalk: u64,
    vcur: u64,
    vfirst: u64,
    retry: bool,
    /// VERIFY: the region's `stranded` flag was SET when the job began (SELFHEAL-RETYPE-OVERLAP-1). Only such a job clears it. While it is set no retype can start (it is refused), so nothing can strand the
    /// region during the job's flight, and the job sees every header that names the parent: no epoch is needed, hence no epoch to wrap. A verification that began with the flag clear never clears it.
    repair: bool,
}

impl ObjJob {
    fn new(x: u64) -> ObjJob {
        ObjJob { phase: Phase::Parent, x, parent: 0, cur: x, cur_is_target: true, depth: 0, scan: 0, kc: 0, ks: 0, kfound: false, lo_key: 0, lo_id: 0, best_key: 0, best_id: 0, rf: 0, rl: 0, kind: Kind::Contain, loc: 0, cnx: 0, vcount: 0, vwalk: 0, vcur: 0, vfirst: 0, retry: false, repair: false }
    }

    /// A verification of the child ring of `p`: no cursor on any header (nothing is held until the rebuild phases).
    fn verify(p: u64) -> ObjJob {
        let mut j = ObjJob::new(p);
        j.kind = Kind::Verify;
        j.cur = 0;
        j.cur_is_target = false;
        j.phase = Phase::VCount;
        j
    }

    /// The identification of the slot at `loc`.
    fn ident(loc: Loc) -> ObjJob {
        let mut j = ObjJob::new(0);
        j.kind = Kind::Ident;
        j.cur = 0;
        j.cur_is_target = false;
        j.loc = loc;
        j.phase = Phase::IdScan;
        j
    }
}

/// The kernel's object-containment state: the running job, if any.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct ObjContain {
    job: Option<ObjJob>,
    /// TEST ONLY (fault_injection): the running job takes no step (it stands for a long job that holds the one job slot), so the head-of-line behaviour of the scrub can be observed.
    #[cfg(feature = "fault_injection")]
    hold: bool,
}

impl Kernel {
    /// Whether an object containment job is running.
    pub(crate) fn obj_contain_running(&self) -> bool {
        self.o.contain.job.is_some()
    }

    /// Whether the job is waiting for the capability job (the driving step runs the capability job first, OBJ-CONTAIN-2B-1 rule 1).
    pub(crate) fn obj_contain_waits_on_cap(&self) -> bool {
        match self.o.contain.job {
            Some(j) => matches!(j.phase, Phase::CnGo | Phase::CnWait | Phase::Keepers) && self.contain_busy(),
            None => false,
        }
    }

    /// Whether the job holds the object `o`: a retype under it is REFUSED (`ObjError::Revoking`). The cursor is held (the leaf about to be removed must gain no child), and so is the parent whose
    /// ring is being rebuilt. O(1): a compare with the job's words. PLANT (feature `plant_obj_contain_no_refusal`): nothing is refused.
    pub(crate) fn obj_contain_holds(&self, o: u64) -> bool {
        if cfg!(feature = "plant_obj_contain_no_refusal") {
            return false;
        }
        match self.o.contain.job {
            Some(j) => match j.phase {
                Phase::RingPick | Phase::RingPlace | Phase::RingClose => j.parent == o,
                _ => j.cur == o,
            },
            None => false,
        }
    }

    /// Whether the capability record `snid` is a KEEPER of the object the job's cursor is on: a copy, mint or install under it is REFUSED (`CsError::Busy`, `st::BUSY`; OBJ-CONTAIN-2B-1 rule 2, "derive"),
    /// so no new keeper of the header about to be removed can appear while the keepers are handed over. O(1): the record's object word against the job's cursor. PLANT (feature
    /// `plant_obj_contain_no_keeper_refusal`): nothing is refused.
    pub(crate) fn obj_contain_holds_node(&self, snid: u64) -> bool {
        if cfg!(feature = "plant_obj_contain_no_keeper_refusal") {
            return false;
        }
        match self.o.contain.job {
            Some(j) => match j.phase {
                Phase::Mark | Phase::CnGo | Phase::CnWait | Phase::Keepers | Phase::Remove => self.node_keeps_object(snid, j.cur),
                _ => false,
            },
            None => false,
        }
    }

    /// START the containment of the header `x` when no job runs. `false` when another job runs (the header stays damaged and the scrubber finds it again when the job is done).
    pub(crate) fn obj_contain_start(&mut self, x: u64) -> bool {
        if cfg!(feature = "plant_obj_no_contain") {
            return true;
        }
        if self.o.contain.job.is_some() {
            return false;
        }
        self.o.contain.job = Some(ObjJob::new(x));
        true
    }

    /// START the verification of the child ring of `p` when no job runs (the scrub's trigger: O(1)). `false` when a job runs (the ring is looked at again on the next pass).
    pub(crate) fn obj_verify_start(&mut self, p: u64, force: bool) -> bool {
        if self.o.contain.job.is_some() {
            return false;
        }
        let mut j = ObjJob::verify(p);
        j.repair = self.o.objs.get(&self.spaces, &p).is_some_and(|h| h.stranded);
        if force {
            Self::verify_rebuild(&mut j);
        }
        self.o.contain.job = Some(j);
        true
    }

    /// START the identification of the header slot at `loc` (it does not verify and its id word does not either) when no job runs. `false` when a job runs (the slot stays damaged: the scrub finds it again).
    pub(crate) fn obj_ident_start(&mut self, loc: Loc) -> bool {
        if cfg!(feature = "plant_obj_no_contain") {
            return true;
        }
        if self.o.contain.job.is_some() {
            return false;
        }
        self.o.contain.job = Some(ObjJob::ident(loc));
        true
    }

    /// **THE OBJECT CONTAINMENT STEP: advance the running job by at most `OBJ_CONTAIN_FUEL` fuel.** Nothing here allocates. When the job needs the capability job slot and it is busy, the step returns
    /// at once with the job unchanged.
    pub(crate) fn obj_contain_run(&mut self, budget: usize, rep: &mut ObjReport, log: &mut Log) -> usize {
        #[cfg(feature = "fault_injection")]
        if self.o.contain.hold {
            return 0;
        }
        let Some(mut j) = self.o.contain.job else { return 0 };
        // SCRUB-BUDGET-1: a STEP is ONE unit of the caller's budget (the row names the largest step), the call takes at most `budget` of them and never more than OBJ_CONTAIN_FUEL.
        // PLANT (feature `plant_job_ignores_budget`): the budget is ignored.
        let cap = if cfg!(feature = "plant_job_ignores_budget") { OBJ_CONTAIN_FUEL } else { budget.min(OBJ_CONTAIN_FUEL) };
        // PLANT (feature `plant_scrub_job_one_step_per_call`): a job takes ONE step a call whatever the budget (a slow repair: the repair-call cap of tree_edit_refusals must FAIL by name)
        let cap = if cfg!(feature = "plant_scrub_job_one_step_per_call") { cap.min(1) } else { cap };
        let mut left = cap;
        let mut steps = 0usize;
        while left > 0 {
            let spent = self.obj_contain_one(&mut j, rep, log);
            if spent == 0 {
                break;
            }
            left = left.saturating_sub(1);
            steps = steps.saturating_add(1);
            if matches!(j.phase, Phase::Done) {
                self.o.contain.job = None;
                return steps;
            }
        }
        self.o.contain.job = Some(j);
        steps
    }

    /// One sub-step; the fuel it spent, 0 when it cannot go on (the job is left exactly as it was).
    fn obj_contain_one(&mut self, j: &mut ObjJob, rep: &mut ObjReport, log: &mut Log) -> usize {
        match j.phase {
            Phase::Parent => {
                // a header that reads names its own parent; one that does not is found by the siblings and the parent that still point at it
                if let Some(h) = self.o.objs.get(&self.spaces, &j.x) {
                    j.parent = h.parent.unwrap_or(0);
                    j.scan = 0;
                    j.phase = Phase::Walk;
                    return 1;
                }
                match self.o.objs.scrub_next(&self.spaces, &mut j.scan) {
                    super::objtab::Scan::End => {
                        j.scan = 0;
                        j.phase = Phase::Walk;
                    }
                    super::objtab::Scan::Idle => {}
                    super::objtab::Scan::Slot(loc) => {
                        if let Some(v) = self.o.objs.view_at(&self.spaces, loc) {
                            if v.id != j.x {
                                if v.first_child == j.x {
                                    j.parent = v.id;
                                    j.scan = 0;
                                    j.phase = Phase::Walk;
                                } else if (v.next == j.x || v.prev == j.x) && v.parent != 0 {
                                    j.parent = v.parent;
                                    j.scan = 0;
                                    j.phase = Phase::Walk;
                                }
                            }
                        }
                    }
                }
                1
            }
            Phase::Walk => match self.o.objs.scrub_next(&self.spaces, &mut j.scan) {
                super::objtab::Scan::End => {
                    // the end of the scan: the cursor has no child, it is a leaf
                    j.scan = 0;
                    j.phase = Phase::Mark;
                    1
                }
                super::objtab::Scan::Idle => 1,
                super::objtab::Scan::Slot(loc) => {
                    if let Some(v) = self.o.objs.view_at(&self.spaces, loc) {
                        if v.parent == j.cur && v.id != j.cur && v.id != j.x {
                            // a cycle in the parent words (a damaged tree) would descend for ever: past the guard the cursor is a leaf as it stands (fail closed)
                            if j.depth as usize >= OBJ_DEPTH_MAX {
                                j.scan = 0;
                                j.phase = Phase::Mark;
                                return 1;
                            }
                            j.cur = v.id;
                            j.cur_is_target = false;
                            j.depth = j.depth.saturating_add(1);
                            j.scan = 0;
                        }
                    }
                    1
                }
            },
            Phase::Mark => {
                if let Some(mut m) = self.o.objs.get_mut(&mut self.spaces, &j.cur) {
                    m.mark_destroy_queued();
                }
                j.phase = Phase::CnGo;
                1
            }
            Phase::CnGo => {
                if !self.cn_live(j.cur) {
                    j.kc = 0;
                    j.ks = 0;
                    j.kfound = false;
                    j.phase = Phase::Keepers;
                    return 1;
                }
                // PLANT (feature `plant_obj_contain_cnode_push`): the old path, an allocating push of the CNode's slot work onto the heap work stack
                if cfg!(feature = "plant_obj_contain_cnode_push") {
                    self.begin_destroy_cnode(j.cur);
                    j.phase = Phase::CnWait;
                    return 1;
                }
                if !self.contain_cnode_handoff(j.cur) {
                    return 0; // the capability job slot is busy: return, unchanged
                }
                j.phase = Phase::CnWait;
                1
            }
            Phase::CnWait => {
                if !self.cn_live(j.cur) || cfg!(feature = "plant_obj_contain_cnode_push") {
                    j.kc = 0;
                    j.ks = 0;
                    j.kfound = false;
                    j.phase = Phase::Keepers;
                    return 1;
                }
                if !self.contain_busy() {
                    j.phase = Phase::CnGo; // the request was dropped: ask again
                    return 1;
                }
                0
            }
            Phase::Keepers => {
                let (mut c, mut s) = (j.kc, j.ks);
                match self.next_record(&mut c, &mut s) {
                    None => {
                        // the end of a pass: the last handoff must be finished before the header goes
                        if self.contain_busy() {
                            return 0;
                        }
                        if j.kfound {
                            // a keeper may have been made while the pass ran: one more pass, until a pass finds none
                            j.kfound = false;
                            j.kc = 0;
                            j.ks = 0;
                            return 1;
                        }
                        j.phase = Phase::Remove;
                        1
                    }
                    Some((ci, at)) => {
                        let names = self.record_names_object(ci, at, j.cur);
                        if names {
                            if self.contain_busy() {
                                return 0; // the capability job slot is busy: the cursor stays on this record
                            }
                            self.contain_start_slot(ci, at);
                            j.kfound = true;
                        }
                        j.kc = c;
                        j.ks = s;
                        1
                    }
                }
            }
            Phase::Remove => {
                if j.cur_is_target {
                    // the target goes last: every header below it is already gone
                    let _ = self.o.objs.remove_unchecked(&mut self.spaces, &j.x);
                    j.scan = 0;
                    j.lo_key = 0;
                    j.lo_id = 0;
                    j.best_key = 0;
                    j.best_id = 0;
                    j.rf = 0;
                    j.rl = 0;
                    // the parent's ring stops naming it: it is rebuilt from the kids whose parent words verify. A parent that does not check stays damaged for the scrubber to find.
                    j.phase = if j.parent != 0 && self.o.objs.get(&self.spaces, &j.parent).is_some() { Phase::RingPick } else { Phase::RingClose };
                    if matches!(j.phase, Phase::RingClose) {
                        j.parent = 0;
                    }
                    return OBJ_HEAVY_FUEL;
                }
                let Some(h) = self.o.objs.get(&self.spaces, &j.cur) else {
                    // the header was taken from under the job (a delete between steps): the walk starts again from the target, nothing is removed
                    j.cur = j.x;
                    j.cur_is_target = true;
                    j.depth = 0;
                    j.scan = 0;
                    j.phase = Phase::Walk;
                    return 1;
                };
                let up = h.parent.unwrap_or(0);
                let _ = self.o.objs.remove_unchecked(&mut self.spaces, &j.cur);
                if up != 0 && up != j.x {
                    j.cur = up;
                    j.cur_is_target = false;
                } else {
                    j.cur = j.x;
                    j.cur_is_target = true;
                }
                j.depth = j.depth.saturating_sub(1);
                j.scan = 0;
                j.phase = Phase::Walk;
                OBJ_HEAVY_FUEL
            }
            Phase::RingPick => match self.o.objs.scrub_next(&self.spaces, &mut j.scan) {
                super::objtab::Scan::End => {
                    j.scan = 0;
                    j.phase = if j.best_id == 0 { Phase::RingClose } else { Phase::RingPlace };
                    1
                }
                super::objtab::Scan::Idle => 1,
                super::objtab::Scan::Slot(loc) => {
                    if let Some(v) = self.o.objs.view_at(&self.spaces, loc) {
                        if v.parent == j.parent && v.id != j.parent {
                            let key = v.first.saturating_sub(v.pad);
                            let after = key > j.lo_key || (key == j.lo_key && v.id > j.lo_id);
                            let better = j.best_id == 0 || key < j.best_key || (key == j.best_key && v.id < j.best_id);
                            if after && better {
                                j.best_key = key;
                                j.best_id = v.id;
                            }
                        }
                    }
                    1
                }
            },
            Phase::RingPlace => {
                let c = j.best_id;
                // behind the last placed (the first has no `prev` until the ring is closed)
                let _ = self.o.objs.ring_set_prev(&mut self.spaces, c, j.rl);
                if j.rl == 0 {
                    j.rf = c;
                } else {
                    let _ = self.o.objs.ring_set_next(&mut self.spaces, j.rl, c);
                }
                j.rl = c;
                j.lo_key = j.best_key;
                j.lo_id = c;
                j.best_key = 0;
                j.best_id = 0;
                j.scan = 0;
                j.phase = Phase::RingPick;
                1
            }
            Phase::VCount => match self.o.objs.scrub_next(&self.spaces, &mut j.scan) {
                super::objtab::Scan::End => {
                    j.scan = 0;
                    // PLANT (feature `plant_obj_verify_extra_pass`): the count scan runs a SECOND time (a job that takes extra steps: the step-cap assertion of the scrubber-walk test must FAIL by name)
                    if cfg!(feature = "plant_obj_verify_extra_pass") && !j.kfound {
                        j.kfound = true;
                        j.vcount = 0;
                        return 1;
                    }
                    // a parent that does not read is the slot pass's business (it heals or contains it): nothing to verify here
                    let first = match self.o.objs.view_of(&self.spaces, j.x) {
                        Some(v) => v.first_child,
                        None => {
                            j.phase = Phase::Done;
                            return 1;
                        }
                    };
                    if first == 0 {
                        if j.vcount == 0 {
                            self.verify_done(j, rep, log);
                        } else {
                            Self::verify_rebuild(j);
                        }
                    } else {
                        j.vfirst = first;
                        j.vcur = first;
                        j.vwalk = 0;
                        j.phase = Phase::VWalk;
                    }
                    1
                }
                super::objtab::Scan::Idle => 1,
                super::objtab::Scan::Slot(loc) => {
                    if let Some(v) = self.o.objs.view_at(&self.spaces, loc) {
                        if v.parent == j.x && v.id != j.x {
                            j.vcount = j.vcount.saturating_add(1);
                        }
                    }
                    1
                }
            },
            Phase::VWalk => {
                let Some(v) = self.o.objs.view_of(&self.spaces, j.vcur) else {
                    Self::verify_rebuild(j);
                    return 1;
                };
                j.vwalk = j.vwalk.saturating_add(1);
                if v.next == j.vfirst {
                    // the walk is closed: it must have visited exactly the kids the scan counted (PLANT `plant_obj_verify_skip_closure`: the comparison is skipped, a second ring goes unseen)
                    // SELFHEAL-RETYPE-OVERLAP-1: and the walk's last header must be the one the OLDEST names as its `prev` (the closing link: a ring edit cut after the new child's own words leaves it naming an
                    // older child, which `last_child` would then take for the youngest). A ring whose closing link is stale is REBUILT. PLANT (feature `plant_obj_verify_skip_closing_link`): not looked at.
                    let closed = self.o.objs.view_of(&self.spaces, j.vfirst).is_some_and(|f| f.prev == j.vcur) || cfg!(feature = "plant_obj_verify_skip_closing_link");
                    if (j.vwalk == j.vcount || cfg!(feature = "plant_obj_verify_skip_closure")) && closed {
                        self.verify_done(j, rep, log);
                    } else {
                        Self::verify_rebuild(j);
                    }
                } else if j.vwalk > j.vcount {
                    Self::verify_rebuild(j); // a walk that outlives the count does not come back to its start
                } else {
                    j.vcur = v.next;
                }
                1
            }
            Phase::IdScan => match self.o.objs.scrub_next(&self.spaces, &mut j.scan) {
                super::objtab::Scan::End => {
                    j.scan = 0;
                    j.phase = Phase::IdFree;
                    1
                }
                super::objtab::Scan::Idle => 1,
                super::objtab::Scan::Slot(l) => {
                    if l != j.loc {
                        if let Some(v) = self.o.objs.view_at(&self.spaces, l) {
                            if let Some(w) = self.o.objs.names_loc(&self.spaces, &v, j.loc) {
                                // a link word names the slot: its id is `w`; the slot is condemned as a header with that id
                                j.kind = Kind::Contain;
                                j.x = w;
                                j.cur = w;
                                j.cur_is_target = true;
                                j.depth = 0;
                                j.scan = 0;
                                j.phase = Phase::Parent;
                            }
                        }
                    }
                    1
                }
            },
            Phase::IdFree => {
                let _ = self.o.objs.free_slot_only(&mut self.spaces, j.loc);
                j.cnx = 0;
                j.phase = Phase::CnForget;
                OBJ_HEAVY_FUEL
            }
            Phase::CnForget => {
                if self.o.objs.cn_forget_at(j.cnx, j.loc) {
                    rep.contained = rep.contained.saturating_add(1);
                    Self::olog(log, super::objguard::DOM_OBJ, j.loc, Outcome::Contained);
                    j.phase = Phase::Done;
                } else {
                    j.cnx = j.cnx.saturating_add(1);
                }
                1
            }
            Phase::Done => 0,
            Phase::RingClose => {
                let p = j.parent;
                if p != 0 {
                    if j.rf != 0 {
                        let _ = self.o.objs.ring_set_next(&mut self.spaces, j.rl, j.rf);
                        let _ = self.o.objs.ring_set_prev(&mut self.spaces, j.rf, j.rl);
                    }
                    let _ = self.o.objs.ring_set_first(&mut self.spaces, p, j.rf);
                }
                // a VERIFY job has rebuilt the ring: it is verified once more (a ring that is still bad condemns the parent)
                if matches!(j.kind, Kind::Verify) {
                    j.vcount = 0;
                    j.scan = 0;
                    j.phase = Phase::VCount;
                    return 1;
                }
                rep.contained = rep.contained.saturating_add(1);
                Self::olog(log, super::objguard::DOM_OBJ, j.x, Outcome::Contained);
                j.phase = Phase::Done;
                1
            }
        }
    }

    /// A verification came out clean. When the ring had been REBUILT first, that is a repair.
    fn verify_done(&mut self, j: &mut ObjJob, rep: &mut ObjReport, log: &mut Log) {
        let mut repaired = j.retry;
        // the WATERMARK is derived data: the end of the youngest child less the region's start (a retype whose last write was refused leaves it behind its children). Read from the VERIFIED ring: O(1).
        if let Some(h) = self.o.objs.get(&self.spaces, &j.x) {
            if h.is_untyped {
                let want = match self.o.objs.last_child(&self.spaces, &j.x).and_then(|c| self.o.objs.get(&self.spaces, &c)) {
                    Some(c) => c.first.saturating_add(c.frames).saturating_sub(h.first),
                    None => 0,
                };
                if h.mark != want && !h.revoking {
                    if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &j.x) {
                        o.mark = want;
                    }
                    repaired = true;
                }
            }
        }
        // SELFHEAL-RETYPE-OVERLAP-1: the retype refusal on this region ends here, but ONLY when the region TILES after the repair (the same predicate as the retype's guard: `region_tiled`), and only for a
        // verification that began with the flag set (it saw every header that names the parent, and no retype could start during its flight). Else the flag stays, the region keeps refusing retypes and the
        // scrub counts it (`unrepairable`): the audit's overlap check is the detector of what a rebuild cannot make whole. The mark is in the region's own header record (integrity covered).
        // PLANT (feature `plant_strand_clears_early`): cleared by ANY verification. PLANT (feature `plant_strand_clear_skips_tiling_check`): cleared without asking whether the region tiles.
        if let Some(h) = self.o.objs.get(&self.spaces, &j.x) {
            if h.stranded && (j.repair || cfg!(feature = "plant_strand_clears_early")) {
                if cfg!(feature = "plant_strand_clear_skips_tiling_check") || self.region_tiled(j.x, h.first, h.mark, h.frames, h.hdr) {
                    if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &j.x) {
                        o.stranded = false;
                    }
                    repaired = true;
                } else {
                    rep.stats.unrepairable = rep.stats.unrepairable.saturating_add(1);
                }
            }
        }
        if repaired {
            rep.stats.repaired = rep.stats.repaired.saturating_add(1);
            Self::olog(log, super::objguard::DOM_OBJ, j.x, Outcome::Repaired);
        }
        j.phase = Phase::Done;
    }

    /// The ring of `x` does not verify: rebuild it (once); a ring that is still bad after the rebuild condemns the parent (the old rule: only a ring that is still bad afterwards condemns the object).
    fn verify_rebuild(j: &mut ObjJob) {
        if j.retry {
            j.kind = Kind::Contain;
            j.cur = j.x;
            j.cur_is_target = true;
            j.depth = 0;
            j.scan = 0;
            j.phase = Phase::Parent;
            return;
        }
        j.retry = true;
        j.parent = j.x;
        j.scan = 0;
        j.lo_key = 0;
        j.lo_id = 0;
        j.best_key = 0;
        j.best_id = 0;
        j.rf = 0;
        j.rl = 0;
        j.phase = Phase::RingPick;
    }
}

// ---- TEST HOOKS (fault_injection only) ----
#[cfg(feature = "fault_injection")]
impl Kernel {
    /// TEST HOOK: start the containment of the header `x` WITHOUT running a step. `false` when a job already runs.
    pub fn selfheal_obj_contain_start(&mut self, x: u64) -> bool {
        self.obj_contain_start(x)
    }

    /// TEST HOOK: one object containment step (`obj_contain`) with nothing else.
    pub fn selfheal_obj_contain_step(&mut self) {
        let (mut rep, mut log) = (ObjReport::default(), Log::default());
        let _ = self.obj_contain(OBJ_CONTAIN_FUEL, &mut rep, &mut log);
    }

    /// TEST HOOK: exactly ONE sub-step of the job (one header slot, one record, one removal): the finest grain the convergence tests act between.
    pub fn selfheal_obj_contain_substep(&mut self) {
        let Some(mut j) = self.o.contain.job else { return };
        let (mut rep, mut log) = (ObjReport::default(), Log::default());
        let _ = self.obj_contain_one(&mut j, &mut rep, &mut log);
        self.o.contain.job = if matches!(j.phase, Phase::Done) { None } else { Some(j) };
    }

    /// TEST HOOK: `(parent, first_child, next, prev)` of the header `id` when it reads.
    pub fn selfheal_obj_links(&self, id: u64) -> Option<(u64, u64, u64, u64)> {
        self.o.objs.view_of(&self.spaces, id).map(|v| (v.parent, v.first_child, v.next, v.prev))
    }

    /// TEST HOOK: overwrite the link words (first_child, next, prev) of the header `id`. `false` when it does not read.
    pub fn selfheal_obj_set_links(&mut self, id: u64, first_child: u64, next: u64, prev: u64) -> bool {
        self.o.objs.set_links_raw(&mut self.spaces, id, first_child, next, prev)
    }

    /// TEST HOOK: the O(1) local link check of the header `id`.
    pub fn selfheal_obj_link_bad(&self, id: u64) -> bool {
        self.o.objs.link_bad(&self.spaces, id)
    }

    /// TEST HOOK: hold (true) or release (false) the running object job: while held it takes no step, as a long job that keeps the one job slot busy.
    pub fn selfheal_obj_hold_job(&mut self, on: bool) {
        self.o.contain.hold = on;
    }

    /// TEST HOOK: whether an object containment job runs.
    pub fn selfheal_obj_contain_running(&self) -> bool {
        self.obj_contain_running()
    }

    /// TEST HOOK: whether the object job is waiting on the capability job.
    pub fn selfheal_obj_contain_waits(&self) -> bool {
        self.obj_contain_waits_on_cap()
    }

    /// TEST HOOK: the running job's progress state `(phase rank, depth, scan locator, cursor id, cursor is the target)`; `None` when no job runs. The rank falls as the job moves through its phases.
    pub fn selfheal_obj_contain_state(&self) -> Option<(u8, u32, u64, u64, bool)> {
        self.o.contain.job.map(|j| {
            let rank = match j.phase {
                Phase::Parent => 10,
                Phase::Walk => 9,
                Phase::Mark => 8,
                Phase::CnGo => 7,
                Phase::CnWait => 6,
                Phase::Keepers => 5,
                Phase::Remove => 4,
                Phase::RingPick => 3,
                Phase::RingPlace => 2,
                Phase::RingClose => 1,
                Phase::VCount => 15,
                Phase::VWalk => 14,
                Phase::IdScan => 13,
                Phase::IdFree => 12,
                Phase::CnForget => 11,
                Phase::Done => 0,
            };
            (rank, j.depth, j.scan, j.cur, j.cur_is_target)
        })
    }

    /// TEST HOOK: the old in-call containment of the header `x` (the differential oracle).
    pub fn selfheal_obj_contain_oracle(&mut self, x: u64) {
        let (mut rep, mut log) = (ObjReport::default(), Log::default());
        self.obj_contain_heap(x, &mut rep, &mut log);
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELF-HEAL of the object headers and scheduling contexts: the budgeted scrubber, repair, and CONTAINMENT (L5-PREFREEZE-1, T2.11). The two-copy code is `guardmap.rs`.
//!
//! * A header or scheduling context whose two copies disagree is healed in place when one copy can be proven right; a child list no guard can settle is rebuilt from the
//!   children's own `parent` words.
//! * An UNREPAIRABLE header is CONTAINED: its whole subtree (found by the parent words that still verify) is condemned. Every capability that keeps one of its objects alive is
//!   withdrawn (`drop_born_nodes`, as a revoke does), a CNode object is destroyed through the queued work, its parent's child list stops naming it, and the headers are REMOVED. The
//!   frames they were charged to their region stay charged (the parent's watermark does not fall: a leak until the region itself is revoked, never a reuse of memory whose owner is
//!   unknown), so the region's tiling audit (`untyped_invariants`) reports the gap on purpose. The object's STATE (a task, a notification, mappings) is not destroyed, because
//!   deciding what to destroy would read the corrupt header: stated.
//! * An unrepairable scheduling context is removed and its task is unbound (unthrottled): a fairness loss, never an authority gain.
use super::objguard::{DOM_OBJ, DOM_SC};
use super::*;
use crate::guardmap::RecHeal;
use crate::objhdr::Healed;
use synthyrion_kheal::{Event, FaultLog, Outcome, ScrubStats};

pub(crate) type Log = FaultLog<{ super::super::selfheal::SELFHEAL_LOG }>;

/// Where the object scrubber stands in its two tables. `obj` is the LOCATOR of the header slot last visited (0 = start): the walk follows the chain of header frames, no index (HEAP-C unit 2a).
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct ObjCursor {
    obj: u64,
    sc: u64,
    passes: [u64; 2],
}

impl ObjReport {
    /// A report of nothing found (the scrub's own constructor: no derived `Default` call on the WCET path).
    pub(crate) const fn new() -> ObjReport {
        ObjReport { stats: ScrubStats { checked: 0, repaired: 0, unrepairable: 0 }, contained: 0, job_steps: 0 }
    }
}

impl ObjCursor {
    /// The locator of the header slot last visited (0 = the start of a pass): test hooks read where the walk stands.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn loc(&self) -> u64 {
        self.obj
    }

    /// Completed passes over BOTH tables.
    pub(crate) fn passes(&self) -> u64 {
        self.passes[0].min(self.passes[1])
    }
}

/// What one scrub step found.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct ObjReport {
    pub(crate) stats: ScrubStats,
    pub(crate) contained: u64,
    /// The object job's steps this call took (SCRUB-BUDGET-1: they are charged to the call's units).
    pub(crate) job_steps: usize,
}

/// **The ceiling on an object scrub step** (PREEMPTIBLE-LONG-OPS-1, F29B's B3 constant): each table gets at most `MAX_SCRUB_UNITS` units whatever the caller passes, so both `while left > 0`
/// loops below have a source-constant ceiling. PLANT (feature `plant_scrub_unclamped`): the budget is returned as given.
#[cfg(not(feature = "plant_scrub_unclamped"))]
pub(crate) fn obj_units_clamped(units: [usize; 2]) -> [usize; 2] {
    let [a, b] = units;
    let ceiling = crate::selfheal::MAX_SCRUB_UNITS;
    [a.min(ceiling), b.min(ceiling)]
}
#[cfg(feature = "plant_scrub_unclamped")]
pub(crate) fn obj_units_clamped(units: [usize; 2]) -> [usize; 2] {
    units
}

impl Kernel {
    /// One BUDGETED scrub step: at most `units[0]` object headers and `units[1]` scheduling contexts.
    pub(crate) fn obj_scrub(&mut self, cur: &mut ObjCursor, log: &mut Log, units: [usize; 2], job_allow: usize) -> ObjReport {
        let [h_units, s_units] = obj_units_clamped(units);
        let mut rep = ObjReport::new();
        // SCRUB-BUDGET-1: a job that did not finish goes on (objcontain.rs) FIRST, and its steps are CHARGED to this call's units (header units first, then scheduling-context units): one step = one unit, so a
        // call's total work never exceeds the units it was given and a call with a unit to spend advances either the job or a table.
        let mut spent = self.obj_contain(h_units.saturating_add(s_units).min(job_allow), &mut rep, log);
        rep.job_steps = spent;
        let t0 = spent.min(h_units);
        let h_units = h_units.saturating_sub(t0);
        spent = spent.saturating_sub(t0);
        let s_units = s_units.saturating_sub(spent);
        let mut left = h_units;
        while left > 0 {
            // one unit = one step of the walk over the header frames: constant work (one used-mask word, at most one hop to the next frame), whatever the number of objects
            let before = cur.obj;
            let step = self.o.objs.scrub_next(&self.spaces, &mut cur.obj);
            if matches!(step, super::objtab::Scan::End) {
                cur.passes[0] = cur.passes[0].saturating_add(1);
                break;
            }
            left -= 1;
            // `Idle`: the step moved onto a header frame that holds nothing (its region keeps it): the unit is spent, nothing is checked
            if let super::objtab::Scan::Slot(loc) = step {
                rep.stats.checked += 1;
                // FAIRNESS (SCRUB-WALK-1): the ONE job slot may be busy when this header needs a job (a verification, a containment, an identification). The cursor then STAYS on the header (it is
                // looked at again on the next call, once the running job has been driven to its end), so a header that needs a job is never passed over by the job of the header before it.
                if self.obj_heal_slot(loc, &mut rep, log) {
                    cur.obj = before;
                    break;
                }
                self.obj_orphan_arm(loc);
            }
        }
        let mut left = s_units;
        while left > 0 {
            // the cursor is a POSITION in the chain (a record whose id word is bad is still reached); a record removed behind it shifts the rest down one, so one record can be skipped
            // for a pass (never twice-visited, never lost: the next pass reaches it)
            let Some(addr) = self.o.scs.addr_at(&self.spaces.obj_ram, cur.sc as usize) else {
                cur.sc = 0;
                cur.passes[1] = cur.passes[1].saturating_add(1);
                break;
            };
            left -= 1;
            rep.stats.checked += 1;
            if !self.sc_heal_at(addr, &mut rep, log) {
                cur.sc = cur.sc.saturating_add(1);
            }
        }
        rep
    }

    /// **THE ORPHAN ARM** (CONTAIN-ORPHAN-1, K = 0): the header at `loc` names an object that HAD a keeper (flag set), has none (ring empty) and is not destroyed, not being revoked and not
    /// already queued: its destruction is queued into the fixed deferred ring (no allocation) and the header says so. One header, constant work, so the unit it spends is the unit the walk
    /// already counts; when the ring is full nothing is queued and the cursor moves on (the orphan is met on the next pass), never waits. PLANT (feature `plant_orphan_arm_off`): the arm does nothing,
    /// every orphan leaks.
    fn obj_orphan_arm(&mut self, loc: crate::objhdr::Loc) {
        if cfg!(feature = "plant_orphan_arm_off") || !self.orphan_arm_enabled() {
            return;
        }
        let Some(id) = self.o.objs.slot_id_fast(&self.spaces, loc) else { return };
        let Some(h) = self.o.objs.get(&self.spaces, &id) else { return };
        if !h.is_orphan() {
            return;
        }
        if !self.orphan_defer(id) {
            return;
        }
        // PLANT (feature `plant_orphan_requeue`): the header is not told, so the next pass queues the same orphan again
        if cfg!(feature = "plant_orphan_requeue") {
            return;
        }
        if let Some(mut m) = self.o.objs.get_mut(&mut self.spaces, &id) {
            m.mark_destroy_queued();
        }
    }

    pub(crate) fn olog(log: &mut Log, domain: u64, key: u64, outcome: Outcome) {
        log.record(Event { domain, key, index: 0, outcome });
    }

    /// Heal (or contain) the header in the used slot at `loc` and its child list (the scrubber's unit: it walks by locator). The slot is repaired FIRST, so the id it then gives is a verified
    /// one. A slot that cannot be repaired is contained under the id [`ObjMap::slot_id`] can still give it (its own id word when that word verifies, else what the headers around it call it);
    /// a slot nothing names is freed (no header refers to it, so there is no subtree to condemn).
    /// `true` when the header needs an object job and the one job slot is busy: the scrub's cursor stays on it (see `obj_scrub`).
    pub(crate) fn obj_heal_slot(&mut self, loc: crate::objhdr::Loc, rep: &mut ObjReport, log: &mut Log) -> bool {
        let healed = self.o.objs.heal_at(&mut self.spaces, loc);
        // O(1): the stored id, or the id word when it alone verifies. A slot neither tells is IDENTIFIED by the object job (Ident kind: a scan for a link word that names it, one header a fuel unit; a slot nothing
        // names is freed there): never a whole-table scan in this unit (SCRUB-WALK-1).
        let Some(id) = self.o.objs.slot_id_fast(&self.spaces, loc) else {
            if matches!(healed, Some(Healed::Unrepairable)) {
                return !self.obj_ident_start(loc);
            }
            return false;
        };
        if matches!(healed, Some(Healed::Unrepairable)) {
            return !self.obj_contain_job(id, rep, log);
        }
        let repaired = matches!(healed, Some(Healed::RepairedWord(_)) | Some(Healed::RepairedSum(_)) | Some(Healed::RepairedParity));
        self.obj_heal_rest(id, repaired, rep, log)
    }

    /// Heal (or contain) one object header and its child list, by id.
    pub(crate) fn obj_heal(&mut self, id: u64, rep: &mut ObjReport, log: &mut Log) {
        let mut repaired = false;
        // the header slot carries its own check words and parity (objhdr.rs): one flipped bit or bad word is repaired in place, anything else is Unrepairable and left as found
        match self.o.objs.heal(&mut self.spaces, &id) {
            None | Some(Healed::Clean) | Some(Healed::Empty) => {}
            Some(Healed::RepairedWord(_)) | Some(Healed::RepairedSum(_)) | Some(Healed::RepairedParity) => repaired = true,
            Some(Healed::Unrepairable) => {
                let _ = self.obj_contain_job(id, rep, log);
                return;
            }
        }
        let _ = self.obj_heal_rest(id, repaired, rep, log);
    }

    /// Heal the header `nid` (named by a neighbour's verified link word) in place when it does not read: `true` when a repair was made. A header that reads, a link that names nothing, or a slot that cannot
    /// be repaired changes nothing (the ring check then judges as before).
    #[cfg(not(feature = "plant_objscrub_no_neighbour_heal"))]
    fn obj_heal_neighbour(&mut self, nid: u64, rep: &mut ObjReport, log: &mut Log) -> bool {
        if nid == 0 || self.o.objs.view_of(&self.spaces, nid).is_some() {
            return false;
        }
        match self.o.objs.heal(&mut self.spaces, &nid) {
            Some(Healed::RepairedWord(_)) | Some(Healed::RepairedSum(_)) | Some(Healed::RepairedParity) => {
                rep.stats.repaired = rep.stats.repaired.saturating_add(1);
                Self::olog(log, DOM_OBJ, nid, Outcome::Repaired);
                true
            }
            _ => false,
        }
    }

    /// The part of a header's repair that follows its slot's: the orphan rule, the children ring and the watermark.
    /// `true` when it needs an object job and the one job slot is busy (the scrub's cursor stays on the header).
    fn obj_heal_rest(&mut self, id: u64, mut repaired: bool, rep: &mut ObjReport, log: &mut Log) -> bool {
        // an ORPHAN: a header that is not a root untyped and names no parent was filed by a retype whose ring link the object memory refused part-way (its own undo was refused too). It was never
        // charged to its region (the watermark moves after the links), so taking the header out is all there is to undo.
        if let Some(h) = self.o.objs.get(&self.spaces, &id) {
            if h.parent.is_none() && !h.is_untyped {
                self.o.objs.remove_unchecked(&mut self.spaces, &id);
                rep.stats.repaired = rep.stats.repaired.saturating_add(1);
                Self::olog(log, DOM_OBJ, id, Outcome::Repaired);
                return false;
            }
        }
        // the children ring (header words parent / first_child / next / prev): the LOCAL link check is O(1) (a neighbour that contradicts this header, SCRUB-WALK-1); it is necessary and not sufficient (two
        // disjoint symmetric rings pass it), so every PARENT also has its ring verified by the object job (Verify kind: count the kids by a scan, walk the ring from `first_child`, compare; one header a
        // fuel unit). A ring that does not verify is REBUILT from the children's parent words and frame addresses (the ring is DERIVED data: a link edit cut part-way is repaired, only a ring still bad
        // afterwards condemns the parent). A busy job slot leaves the header for the next pass.
        if let Some(v) = self.o.objs.view_of(&self.spaces, id) {
            // OBJSCRUB-IDFLIP-1: a neighbour that merely does not READ (one flipped word, repairable in place) is not a CONTRADICTION: it is healed FIRST, by the id this header's own verified link words
            // name, and the check looks again. Without this the ring was rebuilt from the children that read at that moment, which dropped the damaged child from its ring and condemned it (with the
            // capabilities that named it) although its slot was repairable from its own parity. PLANT (feature `plant_objscrub_no_neighbour_heal`, tests only, never shipped): the neighbours are not healed first.
            #[cfg(not(feature = "plant_objscrub_no_neighbour_heal"))]
            let mut bad = self.o.objs.link_bad(&self.spaces, id);
            #[cfg(feature = "plant_objscrub_no_neighbour_heal")]
            let bad = self.o.objs.link_bad(&self.spaces, id);
            #[cfg(not(feature = "plant_objscrub_no_neighbour_heal"))]
            if bad {
                let healed = self.obj_heal_neighbour(v.first_child, rep, log) | self.obj_heal_neighbour(v.next, rep, log) | self.obj_heal_neighbour(v.prev, rep, log);
                if healed {
                    bad = self.o.objs.link_bad(&self.spaces, id);
                }
            }
            if bad {
                // a neighbour contradicts this header: the ring is REBUILT without waiting for the closure count (a walk by `next` alone would not see a bad `prev`)
                let ring_owner = if v.parent != 0 { v.parent } else { id };
                if !self.obj_verify_start(ring_owner, true) {
                    return true;
                }
            } else if (v.first_child != 0 || v.flags & 0x40 != 0) && !self.obj_verify_start(id, false) {
                return true;
            }
        }
        // the WATERMARK is derived data: the end of the youngest child less the region's start. A retype whose last write (the watermark's) was refused after its children were filed and linked leaves
        // the watermark behind them; the tiling audit would then name the gap, so the repair makes the watermark what the children say (the children are complete and linked, the capabilities were
        // never installed: the frames are charged, not leaked).
        // SCRUB-WALK-1: a region WITH children has its watermark checked by the object job once the ring has VERIFIED (`objcontain.rs`, `verify_done`): `last_child` reads the ring, and this unit must not
        // trust a ring the job has not verified (it would set the watermark from a damaged ring's end). Here only a region with no child at all (want = 0), which reads no ring.
        if let Some(h) = self.o.objs.get(&self.spaces, &id) {
            if h.is_untyped && self.o.objs.view_of(&self.spaces, id).is_some_and(|v| v.first_child == 0) {
                let want = match self.o.objs.last_child(&self.spaces, &id).and_then(|c| self.o.objs.get(&self.spaces, &c)) {
                    Some(c) => c.first.saturating_add(c.frames).saturating_sub(h.first),
                    None => 0,
                };
                if h.mark != want && !h.revoking {
                    if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &id) {
                        o.mark = want;
                    }
                    repaired = true;
                }
            }
        }
        if repaired {
            rep.stats.repaired = rep.stats.repaired.saturating_add(1);
            Self::olog(log, DOM_OBJ, id, Outcome::Repaired);
        }
        false
    }

    /// Heal (or remove) the scheduling context whose block is at `addr`. Returns whether the record was REMOVED (the cursor then stays on the position the next record slid into).
    pub(crate) fn sc_heal_at(&mut self, addr: u64, rep: &mut ObjReport, log: &mut Log) -> bool {
        let s = self.o.scs.heal_at(&mut self.spaces.obj_ram, addr);
        let key = s.id.unwrap_or(0);
        match s.how {
            RecHeal::Missing | RecHeal::Clean => false,
            RecHeal::RepairedGuard | RecHeal::RestoredWorking | RecHeal::ResealedGuard => {
                rep.stats.repaired = rep.stats.repaired.saturating_add(1);
                Self::olog(log, DOM_SC, key, Outcome::Repaired);
                false
            }
            RecHeal::Conflict => {
                // the block cannot be trusted: its id and its owned frame are read only as far as a repair-by-copy still gives them; none gives them, the frame stays (a leak stated in scstore.rs)
                let ident = self.o.scs.identity_at(&self.spaces.obj_ram, addr);
                // an unreadable block cannot say which frame it owns; its raw owned word is believed ONLY if it names the frame the block itself sits in (a region-charged frame is never freed on a
                // corrupt word: that would be a second owner), so the frame a heap-created context took goes back unless the word itself is damaged (then it stays, a stated leak)
                let raw_owned = self.o.scs.raw_owned_at(&self.spaces.obj_ram, addr);
                let own_frame = if raw_owned != 0 && self.spaces.real_phys(raw_owned) == addr { Some(raw_owned) } else { None };
                self.o.scs.contain_at(&mut self.spaces.obj_ram, addr);
                if let Some((id, owned)) = ident {
                    if let Some(frame) = owned {
                        let _ = self.spaces.free_frame(frame);
                    }
                    self.o.sc_of.retain(|_, s| *s != id);
                } else {
                    if let Some(frame) = own_frame {
                        let _ = self.spaces.free_frame(frame);
                    }
                    // the id is unknown: drop every binding to a context that no longer exists
                    let (scs, ram) = (&self.o.scs, &self.spaces.obj_ram);
                    self.o.sc_of.retain(|_, s| scs.contains_key(ram, s));
                }
                rep.contained = rep.contained.saturating_add(1);
                Self::olog(log, DOM_SC, key, Outcome::Contained);
                true
            }
        }
    }

    /// Heal (or remove) scheduling context `sid`.
    pub(crate) fn sc_heal(&mut self, sid: u64, rep: &mut ObjReport, log: &mut Log) {
        if let Some(a) = self.o.scs.addr_of(&self.spaces.obj_ram, sid) {
            let _ = self.sc_heal_at(a, rep, log);
        }
    }

    /// **THE OBJECT CONTAINMENT STEP** (the F29 entry `objheal::Kernel::obj_contain`): advance the running leaf-first job by at most `OBJ_CONTAIN_FUEL` fuel (`objcontain.rs`). Allocates nothing; never waits.
    pub(crate) fn obj_contain(&mut self, budget: usize, rep: &mut ObjReport, log: &mut Log) -> usize {
        self.obj_contain_run(budget, rep, log)
    }

    /// CONTAIN an object header that cannot be trusted (module doc): start the leaf-first job (`objcontain.rs`) when none runs and give it one step. A job that is already running keeps its place: the
    /// header stays damaged and the scrubber finds it again when the job is done.
    pub(crate) fn obj_contain_job(&mut self, id: u64, rep: &mut ObjReport, log: &mut Log) -> bool {
        if self.obj_contain_start(id) {
            // SCRUB-BUDGET-1: the job is only STARTED here; its steps are taken, charged to the budget, by `obj_scrub`
            let _ = (rep, log);
            return true;
        }
        false
    }

    /// THE OLD IN-CALL VERSION (a whole subtree per call, with `Vec` lists: not preemptible, allocating), kept as the `fault_injection` differential oracle of the restartable job in `objcontain.rs`.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn obj_contain_heap(&mut self, id: u64, rep: &mut ObjReport, log: &mut Log) {
        if cfg!(feature = "plant_obj_no_contain") {
            return;
        }
        let mut queue: Vec<u64> = alloc::vec![id];
        let mut done: alloc::collections::BTreeSet<u64> = alloc::collections::BTreeSet::new();
        while let Some(x) = queue.pop() {
            if !done.insert(x) || !self.o.objs.contains_key(&self.spaces, &x) {
                continue;
            }
            let mut members: Vec<u64> = alloc::vec![x];
            let mut i = 0;
            while i < members.len() {
                let m = members[i];
                // the subtree is found by the PARENT words that still verify (a scan: containment is rare), never by a ring that may be the damaged part
                for c in self.o.objs.members_of_parent(&self.spaces, m) {
                    if !members.contains(&c) {
                        members.push(c);
                    }
                }
                i += 1;
            }
            let mut parents: Vec<u64> = Vec::new();
            for &m in &members {
                done.insert(m);
                // the capabilities that keep it alive go, and a CNode object's slots are emptied by the queued work
                while !self.drop_born_nodes(m) {} // every capability goes (the unit of `drop_born_nodes` repeated: a call that answers false deleted one)
                let hdr = self.o.objs.get(&self.spaces, &m);
                if hdr.as_ref().is_some_and(|h| h.cnode) {
                    self.begin_destroy_cnode(m);
                }
                // an unreadable header cannot name its parent: the parent is found from the siblings and the parent that still point at it
                let parent = match hdr {
                    Some(h) => h.parent,
                    None => self.o.objs.parent_of_unreadable(&self.spaces, m),
                };
                if let Some(p) = parent {
                    if !members.contains(&p) && !parents.contains(&p) {
                        parents.push(p);
                    }
                }
            }
            for &m in &members {
                self.o.objs.remove_unchecked(&mut self.spaces, &m);
            }
            // the parent's ring stops naming them: it is REBUILT from the children whose parent words still verify (a parent that does not check is healed first, and condemned too if it cannot be)
            for p in parents {
                if matches!(self.o.objs.heal(&mut self.spaces, &p), Some(Healed::Unrepairable)) {
                    queue.push(p);
                    continue;
                }
                self.o.objs.rebuild_ring(&mut self.spaces, p);
            }
            rep.contained = rep.contained.saturating_add(1);
            Self::olog(log, DOM_OBJ, x, Outcome::Contained);
        }
    }

    /// The header and scheduling context a reader last found bad, once each (0 when none).
    pub(crate) fn obj_take_bad(&self) -> [u64; 2] {
        [self.o.objs.take_last_bad(), self.o.scs.take_last_bad()]
    }

    pub(crate) fn obj_clear_suspect(&self) {
        self.o.objs.clear_suspect();
        self.o.scs.clear_suspect();
    }

    // ─────────────────────────────────── test hooks and observations ───────────────────────────────────

    /// The ids of every object header (ascending), including quarantined ones.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_obj_ids(&self) -> Vec<u64> {
        self.o.objs.ids(&self.spaces)
    }

    /// The physical addresses of every HEADER FRAME of the object table (HEADER-FRAMES-TOP-1), newest first: the frames whose words are headers, not object state.
    #[cfg(feature = "fault_injection")]
    pub fn object_header_frames(&self) -> Vec<u64> {
        self.o.objs.chain(&self.spaces)
    }

    /// The ids of every scheduling context (ascending).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_sc_ids(&self) -> Vec<u64> {
        let mut v = Vec::new();
        let mut at = 0;
        while let Some(n) = self.o.scs.next_id(&self.spaces.obj_ram, at) {
            v.push(n);
            at = n;
        }
        v
    }

    /// TEST HOOK: write `node` (0 = none) as the revoke descent cursor of the region `region`, as if a revoke had stopped there (a FORGED or stale cursor: the resume must prove it).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_forge_rev_cursor(&mut self, region: u64, node: u64) -> bool {
        self.o.objs.rev_keep(&mut self.spaces, region, if node == 0 { None } else { Some(node) });
        self.o.objs.get(&self.spaces, &region).is_some_and(|r| r.rev_cursor() == node)
    }

    /// TEST HOOK: write `node` (0 = none) as the REMOVAL cursor of the subtree rooted at `root` (a FORGED or stale cursor: the resume must prove it).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_forge_rm_cursor(&mut self, root: u64, node: u64) -> bool {
        if let Some(mut r) = self.o.objs.get_mut(&mut self.spaces, &root) {
            r.set_rm_cursor(node);
        }
        self.o.objs.get(&self.spaces, &root).is_some_and(|r| r.rm_cursor() == node)
    }

    /// Removal cursors rejected on resume (not inside their subtree) since boot.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_rm_rejected(&self) -> u64 {
        self.o.objs.rm_rejected()
    }

    /// Revoke descent cursors rejected on resume (not inside their region) since boot.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_rev_rejected(&self) -> u64 {
        self.o.objs.rev_rejected()
    }

    /// Whether object `id` reads (checks) right now: it exists, is not quarantined and agrees with its guarded copy.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_obj_reads(&self, id: u64) -> bool {
        self.o.objs.get(&self.spaces, &id).is_some()
    }

    /// `(parent, first, frames, pad, mark, children, dead)` of object `id` as the header says (`None` if it does not check): the observation tests compare before and after.
    #[cfg(feature = "fault_injection")]
    #[allow(clippy::type_complexity)]
    pub fn selfheal_obj_view(&self, id: u64) -> Option<(Option<u64>, usize, usize, usize, usize, Vec<u64>, bool)> {
        self.o.objs.get(&self.spaces, &id).map(|o| (o.parent, o.first, o.frames, o.pad, o.mark, self.o.objs.children(&self.spaces, &id), o.dead))
    }

    /// `(budget, period, refill queue as flat words, holder, owner)` of scheduling context `sid` as it reads (`None` if it does not check). The owner (F10 MCS 2/n) is guarded in scalar
    /// word 5, the refill queue (F10 MCS 3/n) in the record's child list (word 8 of the injection hook).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_sc_view(&self, sid: u64) -> Option<(u64, u64, Vec<u64>, Option<u64>, Option<u64>, Option<u64>)> {
        self.o.scs.get(&self.spaces.obj_ram, &sid).map(|s| (s.budget, s.period, s.refill_words().to_vec(), s.task, s.owner, s.notif))
    }

    /// TEST HOOK: flip a bit of the WORKING copy of object header `id`, in packed word `word` (0 parent, 1 flags, 2 payload tag, 3 payload value, 4 first, 5 frames, 6 pad, 7 mark,
    /// 8 a child id). A flip the field cannot hold is refused.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_obj_working(&mut self, id: u64, word: usize, bit: u32) -> bool {
        // the old packed word numbering (0 parent .. 7 mark, 8 a child id) maps onto the slot's data words: parent 1, flags 2, tag/flags 2, value 3, first 4, frames 5, pad 6, mark 7, child 8
        let w = match word {
            0 => 1,
            1 | 2 => 2,
            3 => 3,
            4 => 4,
            5 => 5,
            6 => 6,
            7 => 7,
            8 => 8,
            _ => return false,
        };
        self.o.objs.inject_slot(&mut self.spaces, id, w, bit)
    }

    /// TEST HOOK: flip bit `bit` of ANY of the 32 words of the slot of object header `id` (data, check words, parity word, tail).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_obj_slot(&mut self, id: u64, word: usize, bit: u32) -> bool {
        self.o.objs.inject_slot(&mut self.spaces, id, word, bit)
    }

    /// TEST HOOK: flip a bit of a stored field of the scalar GUARD of object header `id`.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_obj_guard(&mut self, id: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        // the check words of the slot play the old scalar guard: check word k is the low or high half of slot word SUM_BASE + k / 2
        let (w, b) = match t {
            synthyrion_kheal::Target::Word(k) | synthyrion_kheal::Target::Sum(k) => (crate::objhdr::DATA_WORDS + k.min(crate::objhdr::DATA_WORDS) / 2, (k as u32 % 2) * 32 + bit % 32),
            synthyrion_kheal::Target::Parity => (crate::objhdr::DATA_WORDS + (crate::objhdr::DATA_WORDS + 1).div_ceil(2), bit % 64),
            synthyrion_kheal::Target::ParitySum => (crate::objhdr::DATA_WORDS + crate::objhdr::DATA_WORDS / 2, 32 + bit % 32),
        };
        self.o.objs.inject_slot(&mut self.spaces, id, w, b)
    }

    /// TEST HOOK: flip a bit of a stored field of the child-list guard of object header `id`.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_obj_children_guard(&mut self, id: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        // the child list is the ring words of the header (first_child 8, next 9, prev 10): a flip there stands for a damaged child-list guard
        let w = match t {
            synthyrion_kheal::Target::Word(k) | synthyrion_kheal::Target::Sum(k) => 8 + k % 3,
            synthyrion_kheal::Target::Parity | synthyrion_kheal::Target::ParitySum => 8,
        };
        self.o.objs.inject_slot(&mut self.spaces, id, w, bit % 64)
    }

    /// TEST HOOK: flip a bit of the WORKING copy of scheduling context `sid`, in packed word `word` (0 budget, 1 period, 2 remaining, 3 window, 4 task + 1).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_sc_working(&mut self, sid: u64, word: usize, bit: u32) -> bool {
        self.o.scs.inject_working(&mut self.spaces.obj_ram, sid, word, bit)
    }

    /// TEST HOOK: flip a bit of a stored field of the GUARD of scheduling context `sid`.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_sc_guard(&mut self, sid: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        self.o.scs.inject_guard(&mut self.spaces.obj_ram, sid, t, bit)
    }

    /// Reads of an object header or scheduling context that failed their check since boot.
    pub fn selfheal_obj_read_faults(&self) -> u64 {
        self.o.objs.faults.get().saturating_add(self.o.scs.faults.get())
    }
}

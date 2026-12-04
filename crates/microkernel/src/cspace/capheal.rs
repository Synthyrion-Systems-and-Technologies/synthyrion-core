// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELF-HEAL of the capability tables: the budgeted scrubber over the CNode slot arrays, the derivation-tree records, the task roots, the region bookkeeping and the queued
//! destruction work; repair; and CONTAINMENT of what cannot be repaired. The detection and the two-copy code are in `guardmap.rs` and `capguard.rs`; this file decides what to
//! do about a fault.
//!
//! * A record, CNode, root binding, bookkeeping list or work item whose two copies disagree is healed in place when one copy can be proven right. A child list no guard can
//!   settle is rebuilt from the children's own `parent` words; a bookkeeping list no guard can settle is rebuilt from the capability records' own `obj` words.
//! * What cannot be repaired is CONTAINED, never continued on: a capability and its whole SUBTREE are withdrawn (removed from their slots, from their parents' child lists and
//!   from the region bookkeeping; a region object that loses its last capability is destroyed by the queued work exactly as a delete would). An unrepairable CNode withdraws
//!   every capability sitting in it and leaves every CSpace root. An unrepairable root binding is removed (the task has no CSpace). An unrepairable work item is neutralised
//!   and counted: the destruction it stood for does not happen (a leak, never a wrong id). Containment uses only relations that still VERIFY; it is not preemptible (its cost is
//!   the subtree times the table) and only runs on a fault.
//! * Residual, stated: a capability's `kind` is an enum whose stored discriminant a flip can push out of range (the guarded copy catches the disagreement, but a read of the
//!   corrupt enum itself is outside what safe Rust defines); the order of the work stack and the ids `next_node` / `next_cnode` are not guarded.
use super::bornring::BornCellState as BornCell;
#[cfg(feature = "fault_injection")]
use super::bornglue;
use super::bornglue::RingRead;
#[cfg(feature = "fault_injection")]
use super::bornring::Walk;
use super::capguard::{DOM_BORN, DOM_CNODE, DOM_NODE, DOM_PEND};
use super::*;
#[cfg(test)]
use crate::guardmap::RecHeal;
use synthyrion_kheal::{Event, FaultLog, Outcome, ScrubStats};

/// What the O(1) check of one keeper-ring cell found (2b-ii): consistent, inconsistent, or consistent AND the head of its ring (whose closure the cap job verifies).
enum BornCheck {
    Ok,
    Head,
    Bad,
}

pub(crate) type Log = FaultLog<{ super::super::selfheal::SELFHEAL_LOG }>;

/// Where the capability scrubber stands in each of its five tables, and how many times each wrapped.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CapCursor {
    /// The record scrub position: the CNode (by id) and the next slot of it to look at.
    node_cn: u64,
    node_slot: usize,
    cn: u64,
    root: u64,
    /// The born-ring scrub position (HEAP-C unit 2b): the CNode (by id) and the next slot whose record or cell is in use.
    born_cn: u64,
    born_slot: usize,
    #[cfg_attr(not(test), allow(dead_code))]
    pend: usize,
    passes: [u64; 5],
}

impl CapCursor {
    /// The born-ring walk's position (CNode id, next slot): test hooks read where it stands.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn born_pos(&self) -> (u64, usize) {
        (self.born_cn, self.born_slot)
    }

    /// Completed passes over ALL five tables.
    pub(crate) fn passes(&self) -> u64 {
        // a counted pass over the five counters (was `iter().copied().min()`: adaptors the analyser has no rows for)
        let mut least = u64::MAX;
        for i in 0..5 {
            if let Some(p) = self.passes.get(i) {
                if *p < least {
                    least = *p;
                }
            }
        }
        if least == u64::MAX {
            0
        } else {
            least
        }
    }
}

/// What one scrub step of the capability tables found.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CapReport {
    pub(crate) stats: ScrubStats,
    pub(crate) contained: u64,
    /// The capability job's steps this call took (SCRUB-BUDGET-1: they are charged to the call's units).
    pub(crate) job_steps: usize,
}

impl CapReport {
    /// A report of nothing found (the scrub's own constructor: no derived `Default` call on the WCET path).
    pub(crate) const fn new() -> CapReport {
        CapReport { stats: ScrubStats { checked: 0, repaired: 0, unrepairable: 0 }, contained: 0, job_steps: 0 }
    }
}

/// Units of one scrub step given to each table: records, CNode words, root bindings, bookkeeping lists, work items.
pub(crate) type CapUnits = [usize; 5];

/// **The ceiling on a capability scrub step** (PREEMPTIBLE-LONG-OPS-1, F29B's B3 constant): every table gets at most `MAX_SCRUB_UNITS` units whatever the caller passes, so each `while left > 0`
/// loop below has a source-constant ceiling (`selfheal_step` already spends at most that over all tables; `cap_scrub` is `pub(crate)` and must not depend on its caller).
/// PLANT (feature `plant_scrub_unclamped`): the budget is returned as given.
#[cfg(not(feature = "plant_scrub_unclamped"))]
pub(crate) fn cap_units_clamped(units: CapUnits) -> CapUnits {
    let [a, b, c, d, e] = units;
    let ceiling = crate::selfheal::MAX_SCRUB_UNITS;
    [a.min(ceiling), b.min(ceiling), c.min(ceiling), d.min(ceiling), e.min(ceiling)]
}
#[cfg(feature = "plant_scrub_unclamped")]
pub(crate) fn cap_units_clamped(units: CapUnits) -> CapUnits {
    units
}

impl Kernel {
    /// One BUDGETED scrub step over the capability tables: at most `units[k]` units of table `k`, a unit being one record, one word of a CNode's guarded copy, one binding,
    /// one list or one work item. Repairs are counted in `stats.repaired`, a containment in `contained` and in the log.
    pub(crate) fn cap_scrub(&mut self, cur: &mut CapCursor, log: &mut Log, units: CapUnits, job_allow: usize) -> CapReport {
        let [u0, u1, u2, u3, u4] = cap_units_clamped(units);
        let mut rep = CapReport::new();
        // SCRUB-BUDGET-1: a containment that did not finish goes on (capcontain.rs) FIRST, and its steps are CHARGED to this call's units (one step = one unit, taken from the tables' allotments in table order), so a
        // call's total work (table units + job steps) never exceeds the units it was given; a call with a unit to spend advances either the job or a table.
        let total = u0.saturating_add(u1).saturating_add(u2).saturating_add(u3).saturating_add(u4);
        let mut spent = self.cap_contain_members(total.min(job_allow), &mut rep, log);
        rep.job_steps = spent;
        let t0 = spent.min(u0);
        let u0 = u0.saturating_sub(t0);
        spent = spent.saturating_sub(t0);
        let t1 = spent.min(u1);
        let u1 = u1.saturating_sub(t1);
        spent = spent.saturating_sub(t1);
        let t2 = spent.min(u2);
        let _u2 = u2.saturating_sub(t2);
        spent = spent.saturating_sub(t2);
        let t3 = spent.min(u3);
        let u3 = u3.saturating_sub(t3);
        spent = spent.saturating_sub(t3);
        let t4 = spent.min(u4);
        let u4 = u4.saturating_sub(t4);
        // ── the records ──
        let mut left = u0;
        while left > 0 {
            let Some((cn_idx, slot)) = self.next_record(&mut cur.node_cn, &mut cur.node_slot) else {
                cur.passes[0] = cur.passes[0].saturating_add(1);
                break;
            };
            left -= 1;
            rep.stats.checked += 1;
            self.cap_heal_slot(cn_idx, slot, &mut rep, log);
        }
        // ── the CNode headers (their slots are records, scrubbed above) ──
        let mut left = if cfg!(feature = "plant_cap_scrub_skips_cnodes") { 0 } else { u1 };
        while left > 0 {
            let Some(id) = self.next_cnode_id(cur.cn) else {
                cur.cn = 0;
                cur.passes[1] = cur.passes[1].saturating_add(1);
                break;
            };
            cur.cn = id;
            left -= 1;
            rep.stats.checked += 1;
            self.cap_heal_cnode(id, &mut rep, log);
        }
        // ── the task roots ──
        // F6F7: the binding is a word of the task's own sealed core, which the TASK pass of the self-heal step (`selfheal_tasks`: the row's frame, every piece, in id order) already scrubs and repairs, so
        // this table has nothing of its own to visit: its pass is complete at once (as it was while no binding existed), and a task row is never walked twice per pass.
        cur.root = 0;
        cur.passes[2] = cur.passes[2].saturating_add(1);
        // ── the region bookkeeping ──
        let mut left = u3;
        while left > 0 {
            let (before_cn, before_slot) = (cur.born_cn, cur.born_slot);
            let Some((cn_idx, slot)) = self.next_born_slot(&mut cur.born_cn, &mut cur.born_slot) else {
                cur.passes[3] = cur.passes[3].saturating_add(1);
                break;
            };
            left -= 1;
            rep.stats.checked += 1;
            // FAIRNESS (SCRUB-WALK-1): the ONE job slot may be busy when this cell needs a job (a rebuild or a closure verification): the cursor then STAYS on the cell, looked at again once the running job is done
            if self.cap_heal_born_slot(cn_idx, slot, &mut rep, log) {
                cur.born_cn = before_cn;
                cur.born_slot = before_slot;
                break;
            }
        }
        // ── the queued destruction work ──
        #[cfg(not(test))]
        let _ = u4;
        #[cfg(test)]
        let mut left = u4;
        #[cfg(test)]
        while left > 0 {
            if cur.pend >= self.c.pending.len() {
                cur.pend = 0;
                cur.passes[4] = cur.passes[4].saturating_add(1);
                break;
            }
            let at = cur.pend;
            cur.pend += 1;
            left -= 1;
            rep.stats.checked += 1;
            self.cap_heal_pending(at, &mut rep, log);
        }
        // F29 U-B2b: the destruction queue's scalar table (one check per scrub step)
        if self.dq_scrub() {
            rep.stats.repaired += 1;
            Self::log_ev(log, DOM_PEND, 0, Outcome::Repaired);
        }
        // the table is ONE unit checked whole: every scrub step is a complete pass of this stage (the pass count the capability scrub reports is the least over its stages, so a stage that never counts one
        // stalls the whole report). In a test build the old stack's own loop above counts its passes (the oracle).
        #[cfg(not(test))]
        {
            cur.passes[4] = cur.passes[4].saturating_add(1);
        }
        rep
    }

    fn log_ev(log: &mut Log, domain: u64, key: u64, outcome: Outcome) {
        log.record(Event { domain, key, index: 0, outcome });
    }

    /// Heal (or contain) the capability record by ID: the place is decoded from the id (the id a reader asked for is the holder's, so it is right even when the record's own id word is the damaged one).
    pub(crate) fn cap_heal_node(&mut self, id: u64, rep: &mut CapReport, log: &mut Log) {
        let Some(nid) = nodeid::NodeId::from_raw(id) else { return };
        self.cap_heal_slot(nid.cn_idx(), usize::from(nid.slot_no()), rep, log);
    }

    /// Heal (or contain) the record in slot `slot` of CNode `cn_idx`: its check words and parity (`caprec.rs`), found BY PLACE. One bad word is repaired from the parity; two bad words, or a record
    /// whose own id does not name this place, cannot be trusted and are CONTAINED. An empty slot has nothing to heal.
    pub(crate) fn cap_heal_slot(&mut self, cn_idx: u16, slot: usize, rep: &mut CapReport, log: &mut Log) {
        use super::caprec::Healed;
        // PLANT (feature `plant_cap_heal_disabled`): a damaged record is never repaired and never contained
        if cfg!(feature = "plant_cap_heal_disabled") {
            return;
        }
        let key = (u64::from(cn_idx) << 8) | (slot as u64 & 0xFF);
        match self.c.nodes.heal_at(&mut self.spaces.obj_ram, cn_idx, slot) {
            Healed::Empty => return,
            Healed::Clean => {}
            Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity => {
                rep.stats.repaired += 1;
                Self::log_ev(log, DOM_NODE, key, Outcome::Repaired);
            }
            Healed::Unrepairable => {
                self.cap_contain_slot(cn_idx, slot, rep, log);
                return;
            }
        }
        // a record that verifies must also carry an id that names THIS place
        if self.c.nodes.get_at(&self.spaces.obj_ram, cn_idx, slot).is_none() {
            self.cap_contain_slot(cn_idx, slot, rep, log);
        }
    }

    /// Heal (or contain) one CNode: its header block, by its check words and parity (a header that cannot be repaired is contained with everything in the CNode).
    pub(crate) fn cap_heal_cnode(&mut self, id: u64, rep: &mut CapReport, log: &mut Log) {
        use super::caprec::Healed;
        let Some(i) = self.cn_index(id) else { return };
        if cfg!(feature = "plant_cap_heal_disabled") {
            return;
        }
        match self.c.nodes.cn_heal(&mut self.spaces.obj_ram, i) {
            Healed::Clean | Healed::Empty => {}
            Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity => {
                rep.stats.repaired += 1;
                Self::log_ev(log, DOM_CNODE, id, Outcome::Repaired);
            }
            Healed::Unrepairable => self.cap_contain_cnode(id, rep, log),
        }
    }

    /// The next slot after `(cn, slot)` whose record is occupied OR whose sidecar cell is not free (HEAP-C unit 2b), in CNode order; the cursor moves past it. A stale cell (its record is gone)
    /// is visited too, so it cannot keep a slot in a ring that no capability explains. `None` at the end of a pass (the cursor restarts).
    fn next_born_slot(&self, cn: &mut u64, slot: &mut usize) -> Option<(u16, usize)> {
        loop {
            if *cn == 0 {
                *cn = self.next_cnode_id(0)?;
                *slot = 0;
            }
            let Some(i) = self.cn_index(*cn) else {
                *cn = self.next_cnode_id(*cn).unwrap_or(0);
                *slot = 0;
                if *cn == 0 {
                    return None;
                }
                continue;
            };
            let n = match self.c.nodes.cn_slots(&self.spaces.obj_ram, i) {
                Some(n) => n,
                None => self.cn_slot_bound(*cn),
            };
            while *slot < n {
                let at = *slot;
                *slot = at.saturating_add(1);
                let used = matches!(self.c.nodes.slot_word_in(&self.spaces.obj_ram, i, at), Some(Some(_))) || self.c.nodes.born_cell(&self.spaces.obj_ram, i, at) != BornCell::Free;
                if used {
                    return Some((i, at));
                }
            }
            *cn = self.next_cnode_id(*cn).unwrap_or(0);
            *slot = 0;
            if *cn == 0 {
                return None;
            }
        }
    }

    /// The object the capability at `place` keeps alive: its record read and verified, or (a record beyond repair) its `obj` word read on its own check word. `None` when the slot keeps none or says nothing.
    pub(crate) fn object_of_place(&self, place: u32) -> Option<u64> {
        let (cn, slot) = ((place >> 8) as u16, (place & 0xFF) as usize);
        match self.c.nodes.get_at(&self.spaces.obj_ram, cn, slot) {
            Some((_, r)) => r.obj,
            None => self.c.nodes.obj_word_at(&self.spaces.obj_ram, cn, slot),
        }
    }

    /// Whether the cell of the member at `place` (next, prev) agrees with its neighbours, their records and the object's header (O(1), no walk). The HEAD cell is reported as such: the closure of the ring (count and
    /// walk) is the cap job's resumable verification (`contain_start_bverify`), because symmetric neighbours on every cell prove disjoint cycles, not one cycle.
    fn born_slot_consistent(&self, o: u64, place: u32, next: u32, prev: u32) -> BornCheck {
        let r = RingRead { nodes: &self.c.nodes, objs: &self.o.objs, sp: &self.spaces, o };
        let (n_ok, p_ok) = (
            matches!(r.ring_cell(next), BornCell::Member { prev: p, .. } if p == place),
            matches!(r.ring_cell(prev), BornCell::Member { next: n, .. } if n == place),
        );
        if !n_ok || !p_ok {
            return BornCheck::Bad;
        }
        // a neighbour whose record names ANOTHER object is not a member of this ring (a record that says nothing is left to its own pass)
        if matches!(self.object_of_place(next), Some(x) if x != o) || matches!(self.object_of_place(prev), Some(x) if x != o) {
            return BornCheck::Bad;
        }
        match r.ring_head() {
            None => BornCheck::Ok, // the header does not read: the object scrubber's fault, not this ring's
            Some(None) => BornCheck::Bad,
            Some(Some(h)) => {
                if !matches!(r.ring_cell(h), BornCell::Member { .. }) || matches!(self.object_of_place(h), Some(x) if x != o) {
                    return BornCheck::Bad;
                }
                if h != place {
                    BornCheck::Ok
                } else {
                    BornCheck::Head
                }
            }
        }
    }

    /// **Rebuild the ring of object `o` from the capability records' own `obj` words** (the mirror): every slot whose verified record names `o` is linked, the header points at the first. When no record
    /// names it, no capability keeps it alive: the object is going, as when the last capability was deleted. On a fault only (a scan of the records).
    #[cfg(feature = "fault_injection")]
    fn born_rebuild(&mut self, o: u64) {
        let mut ids: Vec<u64> = Vec::new();
        self.records_naming_object(o, &mut ids);
        let places: Vec<u32> = ids.iter().filter_map(|i| bornglue::place_of(*i)).collect();
        if places.is_empty() {
            self.born_clear_head(o);
            self.queue_expand(o);
            return;
        }
        let mut r = bornglue::KRing { nodes: &mut self.c.nodes, objs: &self.o.objs, sp: &mut self.spaces, o };
        let _ = r.ring_rebuild(&places);
    }

    /// Heal (or rebuild) the ring entry of one slot (HEAP-C unit 2b): a slot whose record names an object must be in that object's ring with consistent links; a cell that fails its check words, is
    /// missing, or disagrees with its neighbours, its records or the header is a SEAL FAILURE, never trusted: the object's ring is REBUILT from the records. A cell with no record that explains it is freed
    /// (and the ring it was in rebuilt, when a neighbour says whose it was).
    /// `true` when the cell needs a capability job and the one job slot is busy: the scrub's cursor stays on it (see `cap_scrub`).
    pub(crate) fn cap_heal_born_slot(&mut self, cn_idx: u16, slot: usize, rep: &mut CapReport, log: &mut Log) -> bool {
        if cfg!(feature = "plant_cap_heal_disabled") {
            return false;
        }
        let place = (u32::from(cn_idx) << 8) | (slot as u32 & 0xFF);
        let key = u64::from(place);
        let cell = self.c.nodes.born_cell(&self.spaces.obj_ram, cn_idx, slot);
        let record = self.c.nodes.get_at(&self.spaces.obj_ram, cn_idx, slot);
        let occupied = matches!(self.c.nodes.slot_word_in(&self.spaces.obj_ram, cn_idx, slot), Some(Some(_)));
        match (record.as_ref().and_then(|(_, r)| r.obj), cell) {
            (Some(o), BornCell::Member { next, prev }) => match self.born_slot_consistent(o, place, next, prev) {
                BornCheck::Ok => return false,
                // the closure of the ring: counted and walked by the cap job (a clean ring changes nothing and counts nothing)
                BornCheck::Head => return !self.contain_start_bverify(o),
                // the repair is counted when the job FINISHES (a rebuild-only job reports it at its end)
                BornCheck::Bad => return !self.contain_start_rebuild(o),
            },
            (Some(o), BornCell::Free | BornCell::Bad) => return !self.contain_start_rebuild(o),
            (None, BornCell::Free) => return false,
            (None, c) => {
                if record.is_none() && occupied {
                    return false; // a record that does not verify: the record pass heals or contains it
                }
                // a cell with no capability behind it: freed; the ring it was in is rebuilt when a neighbour says whose it was
                let o = match c {
                    BornCell::Member { next, .. } => self.object_of_place(next),
                    _ => None,
                };
                // the ring is rebuilt by the cap job: when the slot is busy NOTHING is changed here (the cell stays, the cursor stays), so the neighbour that tells whose ring it was is still there next time
                if o.is_some() && self.contain_busy() {
                    return true;
                }
                self.born_wipe_cell_at(cn_idx, slot);
                if let Some(o) = o {
                    let _ = self.contain_start_rebuild(o);
                    return false; // counted when the rebuild job finishes
                }
            }
        }
        rep.stats.repaired = rep.stats.repaired.saturating_add(1);
        Self::log_ev(log, DOM_BORN, key, Outcome::Repaired);
        false
    }

    /// Heal (or neutralise) the queued work item at `at` of the ORACLE stack (cfg(test) only).
    #[cfg(test)]
    pub(crate) fn cap_heal_pending(&mut self, at: usize, rep: &mut CapReport, log: &mut Log) {
        match self.c.pending.heal_at(at) {
            RecHeal::Missing | RecHeal::Clean => {}
            RecHeal::RepairedGuard | RecHeal::RestoredWorking | RecHeal::ResealedGuard => {
                rep.stats.repaired += 1;
                Self::log_ev(log, DOM_PEND, at as u64, Outcome::Repaired);
            }
            RecHeal::Conflict => {
                self.c.pending.neutralise(at);
                rep.contained = rep.contained.saturating_add(1);
                Self::log_ev(log, DOM_PEND, at as u64, Outcome::Contained);
            }
        }
    }

    /// Delete a capability that is GOING (its CNode is being torn down, or the object it keeps alive is going): it cannot wait for the scrubber, so a refused tree edit is healed (the record the
    /// read found bad, a few times) and retried, and a capability that still cannot be deleted is CONTAINED (withdrawn with its subtree, the rings of its surviving parents rebuilt), never left.
    pub(crate) fn delete_node_dying(&mut self, nid: u64) {
        #[cfg(test)]
        self.c.log_deleted.push(nid);
        if self.delete_node(nid) {
            return;
        }
        // R13 (DEFER-HEAL-1): a delete that fails on the DESTROY path does NOT heal inline (up to four heal passes, each a retry of the whole delete: five deletes where one is the work). The slot is CONTAINED at once (withdrawn, fail closed: the capability cannot be used) and the repair is left to the background capability scrub, which visits every record. The destroy goes on.
        let mut rep = CapReport::default();
        let mut log = Log::default();
        // PLANT `plant_defer_heal_skips_containment`: the slot is neither healed nor contained: a corrupted capability survives the destroy of its object
        if cfg!(feature = "plant_defer_heal_skips_containment") {
            return;
        }
        if let Some(n) = nodeid::NodeId::from_raw(nid) {
            self.cap_contain_slot_now(n.cn_idx(), usize::from(n.slot_no()), &mut rep, &mut log);
        }
    }

    /// CONTAIN the record in a slot whose own id word cannot be trusted (it failed its check words beyond repair): the ids it may have are the one its block carries and every id a record that
    /// still verifies holds in a `parent`, `first`, `next` or `prev` word and that decodes to this place; all of them are withdrawn with their subtrees, and the block is wiped by place.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn cap_contain_slot_heap(&mut self, cn_idx: u16, slot: usize, rep: &mut CapReport, log: &mut Log) {
        let mut seeds: Vec<u64> = Vec::new();
        if let Some(Some(w)) = self.c.nodes.slot_word_in(&self.spaces.obj_ram, cn_idx, slot) {
            if w != 0 {
                seeds.push(w);
            }
        }
        self.records_naming_place(cn_idx, slot, &mut seeds);
        // (the region bookkeeping needs no seeds: the slot's ring cell is freed by PLACE below, and the object it kept alive is read from the record's `obj` word on its own check word)
        self.cap_contain_members_heap(seeds, Some((cn_idx, slot)), rep, log);
    }

    /// The withdrawal: the subtree of every seed is found by the `parent` words that still verify (a scan of the records, only on a fault); each member leaves the region bookkeeping and its
    /// record is zeroed (and the slot `wipe`, when given, by place); the sibling ring of every surviving parent is REBUILT from the records that still name it (the lost ring words of the
    /// withdrawn records cannot be relied on).
    #[cfg(feature = "fault_injection")]
    fn cap_contain_members_heap(&mut self, seeds: Vec<u64>, wipe: Option<(u16, usize)>, rep: &mut CapReport, log: &mut Log) {
        if cfg!(feature = "plant_cap_no_contain") {
            return;
        }
        let key = seeds.first().copied().unwrap_or(0);
        let mut members: Vec<u64> = seeds;
        // the subtree, breadth first: `get` (a checked read, no `[]`: the census counts an indexing call as a panicking callee) walks the list as it grows
        let mut i = 0usize;
        while let Some(&m) = members.get(i) {
            let mut kids: Vec<u64> = Vec::new();
            self.records_child_of(m, &mut kids);
            for c in kids {
                if !members.contains(&c) {
                    members.push(c);
                }
            }
            i = i.saturating_add(1);
        }
        let mut survivors_of: Vec<u64> = Vec::new();
        // the records that point at a member (read now, before any is removed)
        let mut referrer_ids: Vec<u64> = Vec::new();
        self.records_pointing_at(&members, &mut referrer_ids);
        let mut referrers: Vec<(u64, super::framenodes::CapRec)> = Vec::new();
        for rid in referrer_ids {
            if let Some(r) = self.c.nodes.get(&self.spaces.obj_ram, rid) {
                referrers.push((rid, r));
            }
        }
        // the region bookkeeping (HEAP-C unit 2b): each member leaves the ring of the object its record names, BEFORE its record is zeroed; an object that loses its last capability is destroyed by the
        // queued work. The object is read from the record, or from its `obj` word alone when the rest of it is beyond repair; a ring edit that cannot be made frees the cell and the object's ring is
        // rebuilt from the records (a member whose object cannot be told leaves its cell freed: the object is NOT destroyed, a leak, never a wrong object).
        let mut rebuild: Vec<u64> = Vec::new();
        for &m in &members {
            self.born_withdraw(m, &mut rebuild);
        }
        if let Some((cn_idx, slot)) = wipe {
            if let Some(o) = self.c.nodes.obj_word_at(&self.spaces.obj_ram, cn_idx, slot) {
                if self.c.nodes.born_cell(&self.spaces.obj_ram, cn_idx, slot) != BornCell::Free {
                    let place = (u32::from(cn_idx) << 8) | (slot as u32 & 0xFF);
                    match (bornglue::KRing { nodes: &mut self.c.nodes, objs: &self.o.objs, sp: &mut self.spaces, o }).ring_remove(place) {
                        Some(true) => self.queue_expand(o),
                        Some(false) => {}
                        None => {
                            self.born_wipe_cell_at(cn_idx, slot);
                            rebuild.push(o);
                        }
                    }
                }
            } else {
                self.born_wipe_cell_at(cn_idx, slot);
            }
        }
        for &m in &members {
            self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, m);
        }
        if let Some((cn_idx, slot)) = wipe {
            self.c.nodes.wipe_slot(&mut self.spaces.obj_ram, cn_idx, slot);
        }
        for o in rebuild {
            self.born_rebuild(o);
        }
        // the parents that lost a child: whoever pointed at a withdrawn record through `first`, `next` or `prev` (read BEFORE the records were zeroed would be better, but a damaged
        // record's own words cannot be trusted: its neighbours' words still verify)
        for (rid, r) in &referrers {
            let p = if members.contains(&r.first) { *rid } else { r.parent };
            if p != 0 && !members.contains(&p) && !survivors_of.contains(&p) {
                survivors_of.push(p);
            }
        }
        // the parents that lost a child: their ring is rebuilt from the records that still name them
        for p in survivors_of {
            let mut kids: Vec<u64> = Vec::new();
            self.records_child_of(p, &mut kids);
            let kids = self.ring_order(p, kids);
            self.rebuild_ring(p, &kids);
        }
        rep.contained = rep.contained.saturating_add(1);
        Self::log_ev(log, DOM_NODE, key, Outcome::Contained);
    }

    /// The surviving children of `p` in the order of the ring they were in (review of sched_2b2d, finding 13): `records_child_of` finds them by place (slot order), which would re-sort the ring. The
    /// order is read back from the survivors' own `next` words: the parent's first child leads when it survived, then every survivor whose `prev` was withdrawn starts a segment (lowest id first),
    /// and each segment is followed by `next` while it stays among the survivors. Counted: each survivor is placed once. PLANT (feature `plant_contain_resorts_ring`): the order is as found (by place).
    #[cfg(feature = "fault_injection")]
    fn ring_order(&self, p: u64, kids: Vec<u64>) -> Vec<u64> {
        if cfg!(feature = "plant_contain_resorts_ring") {
            return kids;
        }
        let first = self.nd(&p).and_then(|n| n.first);
        let mut heads: Vec<u64> = Vec::new();
        for &k in &kids {
            if let Some(n) = self.nd(&k) {
                if n.prev.is_none_or(|q| !kids.contains(&q)) {
                    heads.push(k);
                }
            }
        }
        heads.sort_unstable();
        let mut out: Vec<u64> = Vec::new();
        for start in first.into_iter().chain(heads.iter().copied()).chain(kids.iter().copied()) {
            let mut cur = Some(start);
            let mut steps = 0usize;
            while let Some(c) = cur {
                if steps > kids.len() || out.contains(&c) || !kids.contains(&c) {
                    break;
                }
                out.push(c);
                cur = self.nd(&c).and_then(|n| n.next);
                steps = steps.saturating_add(1);
            }
        }
        out
    }

    /// Rebuild the sibling ring of `p` from `kids` (the records that name it as parent, in the order given): `first`, and each child's `next`/`prev`. A record that does not read is skipped.
    /// Two counted passes over `kids`, no allocation and no indexing (the census: no overflow, division or index assert, no destructor): the first finds the first and last readable child, the
    /// second gives each readable child its `prev` and its predecessor its `next`, and the last readable child's `next` closes the ring.
    #[cfg(feature = "fault_injection")]
    fn rebuild_ring(&mut self, p: u64, kids: &[u64]) {
        let mut first: Option<u64> = None;
        let mut last: Option<u64> = None;
        for &k in kids {
            if self.nd(&k).is_some() {
                if first.is_none() {
                    first = Some(k);
                }
                last = Some(k);
            }
        }
        if let Some(mut pn) = self.nd(&p) {
            pn.first = first;
            let _ = self.nd_put(p, &pn);
        }
        let mut prev = last;
        for &k in kids {
            if let Some(mut kn) = self.nd(&k) {
                kn.prev = prev;
                let _ = self.nd_put(k, &kn);
                if let Some(pk) = prev {
                    if pk != k {
                        if let Some(mut pnode) = self.nd(&pk) {
                            pnode.next = Some(k);
                            let _ = self.nd_put(pk, &pnode);
                        }
                    }
                }
                prev = Some(k);
            }
        }
        if let (Some(l), Some(f)) = (last, first) {
            if let Some(mut ln) = self.nd(&l) {
                ln.next = Some(f);
                let _ = self.nd_put(l, &ln);
            }
        }
    }

    /// The ids of the records (read and verified) whose `parent` word is `p`, appended to the caller's list. A scan of every record through the cursor (at most `MAX_CAP_NODES` records exist):
    /// only to heal and contain, never on a normal path. The list is the caller's, so this function owns nothing that has a destructor.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn records_child_of(&self, p: u64, out: &mut Vec<u64>) {
        let (mut cn, mut slot) = (0u64, 0usize);
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if r.parent == p {
                    out.push(id);
                }
            }
        }
    }

    /// DESTROY-HEAP-1 kind B (U-B3): the NEXT record at or after the cursor `(cn, slot)` whose `obj + 1` word names object `o`, its id, with the cursor moved past it; `None` when the scan reached the end. The cursor is two integers, so a delete between two calls only
    /// removes records the cursor has not yet read. Counted by `MAX_CAP_NODES`, like the scan it replaces. R14 (BORN-STEP-1): the caller (`drop_born_nodes`) deletes what this finds, a bounded number of times a call; the delete is not inside this loop, so the
    /// loop's cost is a read per record and not a delete per record.
    pub(crate) fn next_record_naming_object(&self, o: u64, cn: &mut u64, slot: &mut usize) -> Option<u64> {
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(cn, slot) else { return None };
            if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if r.obj == Some(o) {
                    return Some(id);
                }
            }
        }
        None
    }

    /// Whether the capability record `id` still names object `o` (a delete that could not remove it leaves it so).
    pub(crate) fn node_names_object(&self, id: u64, o: u64) -> bool {
        self.nd(&id).is_some_and(|n| n.obj == Some(o))
    }

    /// The ids of the records whose `obj + 1` word names object `o` (the capabilities that keep it alive), appended to the caller's list. Same scan.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn records_naming_object(&self, o: u64, out: &mut Vec<u64>) {
        let (mut cn, mut slot) = (0u64, 0usize);
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if r.obj == Some(o) {
                    out.push(id);
                }
            }
        }
    }

    /// The ids of the records OUTSIDE `members` whose `first`, `next` or `prev` word names a member, appended to the caller's list (the parents and siblings that lose a link when the members
    /// are withdrawn). Same scan.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn records_pointing_at(&self, members: &[u64], out: &mut Vec<u64>) {
        let (mut cn, mut slot) = (0u64, 0usize);
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            if let Some((id, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if members.contains(&id) {
                    continue;
                }
                if members.contains(&r.first) || members.contains(&r.next) || members.contains(&r.prev) {
                    out.push(id);
                }
            }
        }
    }

    /// The ids that records which still verify hold in a `parent`, `first`, `next` or `prev` word and that decode to the place `(cn_idx, slot)`, appended (no duplicates) to the caller's list:
    /// the id of a record whose own id word is lost, as its neighbours remember it.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn records_naming_place(&self, cn_idx: u16, slot: usize, out: &mut Vec<u64>) {
        let (mut cn, mut at_slot) = (0u64, 0usize);
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut at_slot) else { break };
            if let Some((_, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                for w in [r.parent, r.first, r.next, r.prev] {
                    if let Some(nid) = nodeid::NodeId::from_raw(w) {
                        if nid.cn_idx() == cn_idx && usize::from(nid.slot_no()) == slot && !out.contains(&w) {
                            out.push(w);
                        }
                    }
                }
            }
        }
    }

    /// The next occupied slot after `(cn, slot)` in CNode order (`cn` is a CNode object id, 0 = from the start): its place `(table index, slot)`, and the cursor moved past it. `None` at the end of
    /// a pass (the cursor restarts). The cursor only moves forward by a saturating step (the census: no overflow assert). A slot is occupied when its block is not all zero: a record that does
    /// not verify is still visited, so the scrubber can heal or contain it.
    pub(crate) fn next_record(&self, cn: &mut u64, slot: &mut usize) -> Option<(u16, usize)> {
        loop {
            if *cn == 0 {
                *cn = self.next_cnode_id(0)?;
                *slot = 0;
            }
            let Some(i) = self.cn_index(*cn) else {
                // the CNode was destroyed under the cursor: the next one
                *cn = self.next_cnode_id(*cn).unwrap_or(0);
                *slot = 0;
                if *cn == 0 {
                    return None;
                }
                continue;
            };
            let n = self.cn_slot_bound(*cn);
            while *slot < n {
                let at = *slot;
                *slot = at.saturating_add(1);
                if let Some(Some(_)) = self.c.nodes.slot_word_in(&self.spaces.obj_ram, i, at) {
                    return Some((i, at));
                }
            }
            *cn = self.next_cnode_id(*cn).unwrap_or(0);
            *slot = 0;
            if *cn == 0 {
                return None;
            }
        }
    }

    /// CONTAIN a CNode that cannot be trusted: every capability sitting in it is withdrawn (with its subtree), the CNode leaves every CSpace root, and it is removed. Its header cannot be trusted
    /// to say how many slots it has, so the slots looked at are the most its charged frames can hold (`cn_slot_bound`).
    ///
    /// THIS IS THE OLD IN-CALL VERSION (a full containment per slot, finished before it returns: not preemptible), kept as the `fault_injection` differential oracle of the restartable job
    /// (`cap_contain_cnode` in `capcontain.rs`: marks the CNode dying and enqueues, F29-CONTAIN-PREEMPT-1).
    #[cfg(feature = "fault_injection")]
    pub(crate) fn cap_contain_cnode_in_call(&mut self, id: u64, rep: &mut CapReport, log: &mut Log) {
        let Some(i) = self.cn_index(id) else { return };
        let n = self.cn_slot_bound(id);
        for at in 0..n {
            if let Some(Some(_)) = self.c.nodes.slot_word_in(&self.spaces.obj_ram, i, at) {
                self.cap_contain_slot_finish(i, at, rep, log);
            }
        }
        self.drop_roots_of_cnode(id);
        if let Some(e) = self.c.cn_by_idx.get_mut(usize::from(i)) {
            *e = 0;
        }
        self.c.nodes.unregister_cnode(&mut self.spaces.obj_ram, i);
        let _ = self.c.cn_free.push(i); // O(1), no allocation (CNFREE-1)
        rep.contained = rep.contained.saturating_add(1);
        Self::log_ev(log, DOM_CNODE, id, Outcome::Contained);
    }

    /// The task, region-list and CNode a reader last found bad are healed first: the tables' "last bad" ids, once each.
    pub(crate) fn cap_take_bad(&self) -> [u64; 5] {
        let bad_cn = match self.c.nodes.take_last_bad_cn() {
            Some(i) => self.c.cn_by_idx.get(usize::from(i)).copied().unwrap_or(0),
            None => 0,
        };
        [self.c.nodes.take_last_bad(), bad_cn, 0, self.c.nodes.take_last_bad_cell().map_or(0, |p| u64::from(p).saturating_add(1)), 0]
    }

    // ─────────────────────────────────── test hooks and observations ───────────────────────────────────

    /// The ids of every capability record (CNode order, slot order), for tests and the audit.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_node_ids(&self) -> Vec<u64> {
        let mut v: Vec<u64> = Vec::new();
        let mut at = 0u64;
        while let Some(cn) = self.next_cnode_id(at) {
            at = cn;
            for i in 0..self.cn_slot_bound(cn) {
                if let Ok(Some(nid)) = self.slot(cn, i) {
                    v.push(nid);
                }
            }
        }
        v.sort_unstable();
        v
    }

    /// The ids of every CNode (ascending).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_cnode_ids(&self) -> Vec<u64> {
        let mut v = Vec::new();
        let mut at = 0;
        while let Some(n) = self.next_cnode_id(at) {
            v.push(n);
            at = n;
        }
        v.sort_unstable();
        v
    }

    /// The tasks that have a CSpace root (ascending).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_root_tasks(&self) -> Vec<u64> {
        let mut v = Vec::new();
        for (id, t) in self.tasks.iter() {
            if t.core(&self.spaces.obj_ram).root.is_some() {
                v.push(*id);
            }
        }
        v
    }

    /// TEST HOOK: the places of the members of the keeper ring of `o`, in ring order from its head (empty when the ring does not close).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_born_places(&self, o: u64) -> Vec<u32> {
        let r = RingRead { nodes: &self.c.nodes, objs: &self.o.objs, sp: &self.spaces, o };
        let mut places: Vec<u32> = Vec::new();
        let w = r.ring_walk(&mut |p| {
            places.push(p);
            true
        });
        if matches!(w, Walk::Closed(_)) {
            places
        } else {
            Vec::new()
        }
    }

    /// TEST HOOK: the cell `(next, prev)` of the keeper ring at `place`, when it is a member.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_born_cell_at_place(&self, place: u32) -> Option<(u32, u32)> {
        match self.c.nodes.born_cell(&self.spaces.obj_ram, (place >> 8) as u16, (place & 0xFF) as usize) {
            BornCell::Member { next, prev } => Some((next, prev)),
            _ => None,
        }
    }

    /// TEST HOOK: overwrite the cell at `place` with `(next, prev)`. `false` when the memory refused.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_born_set_cell(&mut self, place: u32, next: u32, prev: u32) -> bool {
        self.c.nodes.born_set(&mut self.spaces.obj_ram, (place >> 8) as u16, (place & 0xFF) as usize, Some((next, prev)))
    }

    /// The objects that have a ring of capabilities (ascending): every object a verified record names.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_born_objects(&self) -> Vec<u64> {
        let mut v: Vec<u64> = Vec::new();
        let (mut cn, mut slot) = (0u64, 0usize);
        for _ in 0..MAX_CAP_NODES {
            let Some((i, at)) = self.next_record(&mut cn, &mut slot) else { break };
            if let Some((_, r)) = self.c.nodes.get_at(&self.spaces.obj_ram, i, at) {
                if let Some(o) = r.obj {
                    if !v.contains(&o) {
                        v.push(o);
                    }
                }
            }
        }
        v.sort_unstable();
        v
    }

    /// The capability ids in the ring of `o`, in ring order from its first member (empty if the ring does not check).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_born_members(&self, o: u64) -> Vec<u64> {
        let r = RingRead { nodes: &self.c.nodes, objs: &self.o.objs, sp: &self.spaces, o };
        let mut places: Vec<u32> = Vec::new();
        let w = r.ring_walk(&mut |p| {
            places.push(p);
            true
        });
        if !matches!(w, Walk::Closed(_)) {
            return Vec::new();
        }
        places.iter().filter_map(|p| self.c.nodes.get_at(&self.spaces.obj_ram, (*p >> 8) as u16, (*p & 0xFF) as usize).map(|(id, _)| id)).collect()
    }

    /// The CNode a task's CSpace is rooted at, as the binding says (`None` if absent or it does not check).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_root_of_task(&self, task: u64) -> Option<u64> {
        self.task_root(task)
    }

    /// TEST HOOK: the link words of capability record `id` as `(parent, first_child, next, prev)` (0 = none), or `None` when `id` names no record that reads (an old id after a Move).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_node_links(&self, id: u64) -> Option<(u64, u64, u64, u64)> {
        self.c.nodes.get(&self.spaces.obj_ram, id).map(|r| (r.parent, r.first, r.next, r.prev))
    }

    /// TEST HOOK: flip bit `bit` of word `word` (0..16) of the record slot of capability `id`, IN ITS FRAME (the data words 0..9, the check words 9..14, the parity word 14, the zero word 15).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_node_frame(&mut self, id: u64, word: usize, bit: u32) -> bool {
        self.c.nodes.flip(&mut self.spaces.obj_ram, id, word, bit)
    }

    /// TEST HOOK: flip bit `bit` of word `word` (0..16) of the HEADER block of CNode `cn`, in its frame (the data words 0..9, the check words 9..14, the parity word 14, the zero word 15).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_cnode_header(&mut self, cn: u64, word: usize, bit: u32) -> bool {
        match self.cn_index(cn) {
            Some(i) => self.c.nodes.flip_header(&mut self.spaces.obj_ram, i, word, bit),
            None => false,
        }
    }

    /// TEST HOOK: flip bit `bit` of word `word` (0..16) of the record block of slot `slot` of CNode `cn`, found by PLACE (so a record whose own id word is the one flipped can be reached).
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_slot_frame(&mut self, cn: u64, slot: usize, word: usize, bit: u32) -> bool {
        let Some(i) = self.cn_index(cn) else { return false };
        let Some(Some(w)) = self.c.nodes.slot_word_in(&self.spaces.obj_ram, i, slot) else { return false };
        match nodeid::NodeId::from_raw(w) {
            // the record names its own place: flip through its id (the common case)
            Some(nid) if nid.cn_idx() == i && usize::from(nid.slot_no()) == slot => self.c.nodes.flip(&mut self.spaces.obj_ram, w, word, bit),
            // its own id word is not usable: build the id of the place with any stamp (the flip is by place)
            _ => match nodeid::NodeId::new(1, i, super::slot_byte(slot)) {
                Some(nid) => self.c.nodes.flip(&mut self.spaces.obj_ram, nid.raw(), word, bit),
                None => false,
            },
        }
    }

    /// TEST HOOK (F6F7): flip bit `bit` of word `word` (0..18) of the sealed CORE block of task `task`, IN ITS FRAME (data words 0..10, word 9 is the root binding; then the check words, the parity
    /// word and the block check). `false` for a task with no frame, a word or a bit out of range.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_task_core(&mut self, task: u64, word: usize, bit: u32) -> bool {
        let Some(mask) = 1u64.checked_shl(bit) else { return false };
        if word >= crate::taskrow::CORE_BLOCK_WORDS {
            return false;
        }
        let Some(pa) = self.tasks.get(&task).and_then(|t| t.frame_pa()) else { return false };
        let Some(at) = u64::try_from(word).ok().and_then(|w| w.checked_mul(8)).and_then(|o| pa.checked_add(o)) else { return false };
        // the word the task's own frame code reads and writes (`HdrMem`, which knows the dense blocks a task object's frames live in), not the sparse emulation behind `read` / `write`
        let Some(v) = crate::objhdr::HdrMem::rd(&self.spaces.obj_ram, at) else { return false };
        crate::objhdr::HdrMem::wr(&mut self.spaces.obj_ram, at, v ^ mask)
    }

    /// TEST HOOK (HEAP-C unit 2b): flip bit `bit` of word `w` (0 or 1) of the sidecar cell of the slot of capability `nid`: the cell fails its check words, a SEAL FAILURE.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_born_cell(&mut self, nid: u64, w: usize, bit: u32) -> bool {
        let Some(n) = nodeid::NodeId::from_raw(nid) else { return false };
        self.c.nodes.flip_cell(&mut self.spaces.obj_ram, n.cn_idx(), usize::from(n.slot_no()), w, bit)
    }

    /// TEST HOOK: the state of the sidecar cell of the slot of capability `nid`, as (member, next place, prev place) or `None` when it is free or fails its check.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_born_cell(&self, nid: u64) -> Option<(u32, u32)> {
        let n = nodeid::NodeId::from_raw(nid)?;
        match self.c.nodes.born_cell(&self.spaces.obj_ram, n.cn_idx(), usize::from(n.slot_no())) {
            BornCell::Member { next, prev } => Some((next, prev)),
            _ => None,
        }
    }

    /// TEST HOOK: the object id of the queued destruction root at position `at` from the head (0 = the head), if any. A root's header slot is what the fault hooks flip.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_dq_root_at(&self, at: usize) -> Option<u64> {
        self.dq_root_at(at)
    }

    /// Queued destruction work items dropped or neutralised because neither copy could be trusted.
    pub fn selfheal_pending_lost(&self) -> u64 {
        self.dq_lost()
    }

    /// TEST HOOK: flip bit `bit` of word `word` (0..7) of the destruction queue's guarded scalar table.
    #[cfg(feature = "fault_injection")]
    pub fn selfheal_inject_dq_table(&mut self, word: usize, bit: u32) -> bool {
        self.c.dq.inject_word(word, bit)
    }

    /// Reads of any capability table that failed their check since boot.
    pub fn selfheal_cap_read_faults(&self) -> u64 {
        self.c.nodes.faults.get()
    }

    /// Whether a capability-table read failed its check since the last scrub pass cleared it.
    pub fn selfheal_cap_suspect(&self) -> bool {
        self.c.nodes.suspect.get()
    }
}

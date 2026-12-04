// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELF-HEAL for the capability tables (L5-PREFREEZE-1, T2.11). The capability RECORDS are a `GMap<CapNode>` (`guardmap.rs`: a working copy and a guarded copy that must agree,
//! the child list's content included); the CNode slot arrays are `CnMap` below, the same two-copy scheme for a table of slots; the task roots, the region bookkeeping and the
//! queued destruction work are `RootMap`, `BornMap` and `PendingStack` below.
//!
//! * CHECK ON EVERY READ: a read compares the working copy with the guarded words first. A flip in either copy shows as a disagreement, and the read FAILS CLOSED (it reads as
//!   absent), never continues on a value that cannot be trusted.
//! * REPAIR and CONTAIN: see `guardmap.rs` and `capheal.rs`.
//!
//! NOT cryptography: equality and CRC-32C detect accidents. The sealed capabilities (`synthyrion_capauth`) are the defence against a deliberate writer.
#[cfg(test)]
use super::Work;
use synthyrion_caps::ObjKind;
#[cfg(test)]
use synthyrion_kheal::Guarded;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::cell::Cell;

/// The `domain` of a CNode's check words ("CNSL").
pub(crate) const DOM_CNODE: u64 = 0x434E_534C;
/// The `domain` of a capability record's check words ("CNOD").
pub(crate) const DOM_NODE: u64 = 0x434E_4F44;
pub(crate) const DOM_ROOT: u64 = 0x5254_4F4F;
pub(crate) const DOM_BORN: u64 = 0x424F_524E;
pub(crate) const DOM_PEND: u64 = 0x5045_4E44;

pub(crate) fn kind_code(k: ObjKind) -> u64 {
    match k {
        ObjKind::Memory => 0,
        ObjKind::Endpoint => 1,
        ObjKind::Device => 2,
        ObjKind::Vault => 3,
        ObjKind::Task => 4,
        ObjKind::Notification => 5,
    }
}

pub(crate) fn kind_of(c: u64) -> Option<ObjKind> {
    Some(match c {
        0 => ObjKind::Memory,
        1 => ObjKind::Endpoint,
        2 => ObjKind::Device,
        3 => ObjKind::Vault,
        4 => ObjKind::Task,
        5 => ObjKind::Notification,
        _ => return None,
    })
}

// ═══════════════════════════════════════════ task roots, region bookkeeping, queued destruction work ═══════════════════════════════════════════

use crate::guardmap::{Dual, RecHeal};

/// Task -> the CNode that is the root of its CSpace: a `BTreeMap<u64, u64>` look-alike, each binding in two copies that must agree. A binding that cannot be repaired is
/// REMOVED (the task has no CSpace root: its authority is withdrawn, fail closed).
///
/// SUPERSEDED (F6F7 task-row family, unit 2, never deleted): the binding is the tenth data word of the task's own sealed core (`TaskCore::root`, `cspace/taskroot.rs`); this heap map has no production
/// user and is kept as the model the earlier tests were stated against.
#[derive(Clone, Debug, Default)]
#[allow(dead_code)]
pub(crate) struct RootMap {
    m: BTreeMap<u64, Dual>,
    pub(crate) faults: Cell<u64>,
    pub(crate) suspect: Cell<bool>,
    last_bad: Cell<u64>,
}

#[allow(dead_code)] // the superseded heap map, see the struct
impl RootMap {
    fn note(&self, id: u64) {
        self.faults.set(self.faults.get().saturating_add(1));
        self.suspect.set(true);
        self.last_bad.set(id);
    }

    pub(crate) fn take_last_bad(&self) -> u64 {
        self.last_bad.replace(0)
    }

    pub(crate) fn clear_suspect(&self) {
        self.suspect.set(false);
    }

    pub(crate) fn insert(&mut self, task: u64, cn: u64) {
        self.m.insert(task, Dual::new(DOM_ROOT, task, alloc::vec![cn]));
    }

    /// CHECK ON READ: the CNode a task's CSpace is rooted at, or `None` (absent, or the binding disagrees with its guarded copy).
    pub(crate) fn get(&self, task: &u64) -> Option<&u64> {
        let e = self.m.get(task)?;
        #[cfg(not(feature = "plant_cap_read_unchecked"))]
        if !e.agrees() {
            self.note(*task);
            return None;
        }
        e.w.first()
    }

    /// Drop every binding whose CNode fails `keep` (a binding that does not check is dropped).
    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&u64, &u64) -> bool) {
        self.m.retain(|task, e| if e.agrees() { e.w.first().is_some_and(|cn| keep(task, cn)) } else { false });
    }

    pub(crate) fn next_id(&self, after: u64) -> Option<u64> {
        self.m.range((core::ops::Bound::Excluded(after), core::ops::Bound::Unbounded)).next().map(|(k, _)| *k)
    }

    pub(crate) fn heal_entry(&mut self, task: u64) -> RecHeal {
        match self.m.get_mut(&task) {
            Some(e) => e.heal(),
            None => RecHeal::Missing,
        }
    }

    pub(crate) fn remove_unchecked(&mut self, task: &u64) -> bool {
        self.m.remove(task).is_some()
    }

    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_working(&mut self, task: u64, bit: u32) -> bool {
        self.m.get_mut(&task).is_some_and(|e| e.inject_working(0, bit))
    }

    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_guard(&mut self, task: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        self.m.get_mut(&task).is_some_and(|e| e.inject_guard(t, bit))
    }
}

/// Object in the untyped tree -> the capabilities that keep it alive (a sorted id list), each list in two copies that must agree. A list that cannot be repaired is rebuilt
/// from the MIRROR: the capability records name their object in their own `obj` word.
#[derive(Clone, Debug, Default)]
#[allow(dead_code)] // HEAP-C unit 2b: the superseded heap map (never deleted): the ring of `bornring.rs` replaces it; kept as the model the differential facts were stated against
pub(crate) struct BornMap {
    m: BTreeMap<u64, Dual>,
    pub(crate) faults: Cell<u64>,
    pub(crate) suspect: Cell<bool>,
    last_bad: Cell<u64>,
}

#[allow(dead_code)] // the superseded heap map, see the struct
impl BornMap {
    fn note(&self, id: u64) {
        self.faults.set(self.faults.get().saturating_add(1));
        self.suspect.set(true);
        self.last_bad.set(id);
    }

    pub(crate) fn take_last_bad(&self) -> u64 {
        self.last_bad.replace(0)
    }

    pub(crate) fn clear_suspect(&self) {
        self.suspect.set(false);
    }

    /// Add capability `nid` to the list of object `o` (creating it).
    pub(crate) fn insert_member(&mut self, o: u64, nid: u64) {
        match self.m.get_mut(&o) {
            Some(e) => {
                if !e.agrees() {
                    self.note(o);
                    return;
                }
                if let Err(at) = e.w.binary_search(&nid) {
                    e.w.insert(at, nid);
                    e.reseal();
                }
            }
            None => {
                self.m.insert(o, Dual::new(DOM_BORN, o, alloc::vec![nid]));
            }
        }
    }

    /// Remove capability `nid` from the list of object `o`: `Some(true)` if the list is now empty, `Some(false)` if not, `None` when there is no (checking) list. The empty list
    /// stays until `remove`.
    pub(crate) fn remove_member(&mut self, o: u64, nid: u64) -> Option<bool> {
        let e = self.m.get_mut(&o)?;
        if !e.agrees() {
            self.note(o);
            return None;
        }
        if let Ok(at) = e.w.binary_search(&nid) {
            e.w.remove(at);
            e.reseal();
        }
        Some(e.w.is_empty())
    }

    /// CHECK ON READ: the capabilities that keep `o` alive, ascending.
    pub(crate) fn get(&self, o: &u64) -> Option<&Vec<u64>> {
        let e = self.m.get(o)?;
        #[cfg(not(feature = "plant_cap_read_unchecked"))]
        if !e.agrees() {
            self.note(*o);
            return None;
        }
        Some(&e.w)
    }

    /// Remove the list of `o` and return it (empty if there was none or it did not check).
    pub(crate) fn remove(&mut self, o: &u64) -> Vec<u64> {
        match self.m.remove(o) {
            Some(e) if e.agrees() => e.w,
            Some(_) => {
                self.note(*o);
                Vec::new()
            }
            None => Vec::new(),
        }
    }

    /// Every object whose (checking) list names capability `m`.
    pub(crate) fn objects_of(&self, m: u64) -> Vec<u64> {
        self.m.iter().filter(|(_, e)| e.agrees() && e.w.binary_search(&m).is_ok()).map(|(o, _)| *o).collect()
    }

    /// The whole map as plain sets (the audit compares it with what the capability records say).
    pub(crate) fn to_map(&self) -> BTreeMap<u64, BTreeSet<u64>> {
        self.m.iter().map(|(o, e)| (*o, e.w.iter().copied().collect())).collect()
    }

    pub(crate) fn next_id(&self, after: u64) -> Option<u64> {
        self.m.range((core::ops::Bound::Excluded(after), core::ops::Bound::Unbounded)).next().map(|(k, _)| *k)
    }

    pub(crate) fn heal_entry(&mut self, o: u64) -> RecHeal {
        match self.m.get_mut(&o) {
            Some(e) => e.heal(),
            None => RecHeal::Missing,
        }
    }

    /// Replace the list of `o` by `ids` (from the mirror) and re-seal it. `false` if there is no entry.
    pub(crate) fn set_from_mirror(&mut self, o: u64, ids: Vec<u64>) -> bool {
        match self.m.get_mut(&o) {
            Some(e) => {
                e.w = ids;
                e.reseal();
                true
            }
            None => false,
        }
    }

    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_working(&mut self, o: u64, idx: usize, bit: u32) -> bool {
        self.m.get_mut(&o).is_some_and(|e| e.inject_working(idx, bit))
    }

    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_guard(&mut self, o: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        self.m.get_mut(&o).is_some_and(|e| e.inject_guard(t, bit))
    }
}

#[cfg(test)]
fn work_words(w: &Work) -> [u64; 3] {
    match *w {
        Work::Expand(o) => [1, o, 0],
        Work::Object(o) => [2, o, 0],
        Work::CnodeSlots { cn, next } => [3, cn, next as u64],
    }
}

#[cfg(test)]
fn work_of(w: &[u64]) -> Option<Work> {
    match (w.first().copied()?, w.get(1).copied()?, w.get(2).copied()?) {
        (1, o, _) => Some(Work::Expand(o)),
        (2, o, _) => Some(Work::Object(o)),
        (3, cn, n) => Some(Work::CnodeSlots { cn, next: n as usize }),
        _ => None,
    }
}

/// The queued destruction work, a stack: each item in two copies that must agree (the guard's key is its position, so an item moved to another place does not verify).
/// A top item that cannot be repaired is DROPPED and counted (`lost`): the destruction it stood for does not happen (a leak, never a use of a wrong object id).
#[cfg(test)]
#[derive(Clone, Debug, Default)]
pub(crate) struct PendingStack {
    v: Vec<(Work, Guarded<3>)>,
    /// Items dropped because neither copy could be trusted.
    pub(crate) lost: u64,
}

/// What `PendingStack::pop` found.
#[cfg(test)]
pub(crate) enum Popped {
    Empty,
    Item(Work),
    /// The top item could not be trusted and was dropped.
    Lost,
}

#[cfg(test)]
impl PendingStack {
    pub(crate) fn push(&mut self, w: Work) {
        let g = Guarded::from_words(DOM_PEND, self.v.len() as u64, work_words(&w));
        self.v.push((w, g));
    }

    pub(crate) fn len(&self) -> usize {
        self.v.len()
    }

    fn agrees(e: &(Work, Guarded<3>)) -> bool {
        let w = work_words(&e.0);
        (0..3).all(|i| e.1.raw(i) == Some(w[i]))
    }

    /// Heal the item at `at` in place: `Clean`, repaired, or `Conflict` (neither copy can be trusted).
    pub(crate) fn heal_at(&mut self, at: usize) -> RecHeal {
        let Some(e) = self.v.get_mut(at) else { return RecHeal::Missing };
        let st = e.1.scrub_all();
        // the three words one after the other (no `Range::all` / `any` / `array::from_fn`: each would be a closure-taking loop the WCET table must bound)
        let g_ok = st.unrepairable == 0 && e.1.word_ok(0) && e.1.word_ok(1) && e.1.word_ok(2) && e.1.parity_ok();
        let w = work_words(&e.0);
        let [w0, w1, w2] = w;
        if g_ok {
            if e.1.raw(0) == Some(w0) && e.1.raw(1) == Some(w1) && e.1.raw(2) == Some(w2) {
                return if st.repaired > 0 { RecHeal::RepairedGuard } else { RecHeal::Clean };
            }
            let gw: [u64; 3] = [e.1.raw(0).unwrap_or(0), e.1.raw(1).unwrap_or(0), e.1.raw(2).unwrap_or(0)];
            return match work_of(&gw) {
                Some(x) => {
                    e.0 = x;
                    RecHeal::RestoredWorking
                }
                None => RecHeal::Conflict,
            };
        }
        if (e.1.word_ok(0) && e.1.raw(0) != Some(w0)) || (e.1.word_ok(1) && e.1.raw(1) != Some(w1)) || (e.1.word_ok(2) && e.1.raw(2) != Some(w2)) {
            return RecHeal::Conflict;
        }
        e.1 = Guarded::from_words(DOM_PEND, at as u64, w);
        RecHeal::ResealedGuard
    }

    /// Replace the item at `at` by a no-op (`Expand(0)`: object 0 does not exist) and count it lost: neither copy of it could be trusted.
    pub(crate) fn neutralise(&mut self, at: usize) {
        if let Some(e) = self.v.get_mut(at) {
            let w = Work::Expand(0);
            e.1 = Guarded::from_words(DOM_PEND, at as u64, work_words(&w));
            e.0 = w;
            self.lost = self.lost.saturating_add(1);
        }
    }

    /// Pop the top item, checking it first: a repairable fault is repaired and the item returned; an unrepairable one is dropped (`Lost`).
    pub(crate) fn pop(&mut self) -> Popped {
        let Some(top) = self.v.len().checked_sub(1) else { return Popped::Empty };
        #[cfg(not(feature = "plant_cap_read_unchecked"))]
        if !self.v.last().is_some_and(Self::agrees) && self.heal_at(top) == RecHeal::Conflict {
            self.v.pop();
            self.lost = self.lost.saturating_add(1);
            return Popped::Lost;
        }
        #[cfg(feature = "plant_cap_read_unchecked")]
        let _ = top;
        match self.v.pop() {
            Some((w, _)) => Popped::Item(w),
            None => Popped::Empty,
        }
    }

}

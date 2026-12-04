// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE ROOT TABLE: ONE BOUNDED, NON-ALLOCATING INDEX OF THE KERNEL'S ADDRESS-SPACE ROOTS** (BYROOT-1 unit 3/3).
//!
//! Three `BTreeMap`s used to describe one thing, an address-space root, in three phases of its life: `born` (how it was or will be born, declared by `charge_root` before the tree exists), `win.pending` (its root
//! table frame once the root pair was staged into the window, until the tree is born) and `by_root` (root to the frame of its root table once the tree exists). Every insert into a `BTreeMap` allocates, so the
//! map_frame path was PENDING in the WCET table (the allocating `entry`/`or_insert`/`insert`/`remove` of `space_mut` and `legacy_window_prepare`). A root occupies ONE record here from its first declaration to
//! its disposal: the three phases are the three states of the SAME record, so ONE capacity bounds all three (see [`root_capacity`]).
//!
//! The records live in a boxed slice reserved ONCE, when the kernel is built (a heap the kernel holds from boot, counted by `mk_node_partition_budget`), kept sorted by root so the ordered walks the self-heal
//! scrub and the census need (`keys`, `range(cursor..)`, `next_back`) are the same walks as before. An insert or a remove is a binary search plus ONE counted shift over at most [`RootTable::cap`] records;
//! there is no `Vec::push`, no `Vec::insert` and no growth: a record past the capacity is REFUSED (`false`), never made room for.
use crate::space::SpaceBirth;
use alloc::boxed::Box;
use alloc::vec;

/// The state of a root's record: declared only (`born` knows it, nothing is staged yet), staged (the root pair is in the window, the tree is not born) or born (the tree exists: `by_root`).
const S_DECLARED: u8 = 0;
const S_PENDING: u8 = 1;
const S_BORN: u8 = 2;

/// A root's record flags (SELFHEAL-STEP-PLAN-1 (2)): the space was found POISONED (an unrepairable table), and its tasks have all been retired. The mark is a byte of the record, not a collection.
const F_POISONED: u8 = 1;
const F_CONTAINED: u8 = 2;
/// The birth classes as the byte stored in a record (`B_NONE`: nobody declared the root and it is not yet born).
const B_NONE: u8 = 0;
const B_KERNEL: u8 = 1;
const B_CHARGED: u8 = 2;
const B_LEGACY: u8 = 3;

fn birth_byte(b: SpaceBirth) -> u8 {
    match b {
        SpaceBirth::Kernel => B_KERNEL,
        SpaceBirth::Charged => B_CHARGED,
        SpaceBirth::Legacy => B_LEGACY,
    }
}

fn birth_of_byte(b: u8) -> Option<SpaceBirth> {
    match b {
        B_KERNEL => Some(SpaceBirth::Kernel),
        B_CHARGED => Some(SpaceBirth::Charged),
        B_LEGACY => Some(SpaceBirth::Legacy),
        _ => None,
    }
}

/// How many roots a kernel over `frames` arena frames can hold records for: ONE per task (a tree is made on behalf of a task's `aspace_root`, and a task is an object of the arena, so there are at most
/// `min(MAX_TASKS, frames)` of them) plus the kernel's own root ([`crate::space::KERNEL_ASPACE_ROOT`]). One record holds a root's three phases, so this one number bounds `by_root`, `born` and `pending`.
/// A birth past it is refused where it is made (`stage_root`, the legacy map's window prepare), with the refusal those already have.
pub(crate) fn root_capacity(frames: usize) -> usize {
    crate::limits::MAX_TASKS.min(frames).saturating_add(1)
}

/// The most records any root table holds: `MAX_TASKS + 1` (the largest [`root_capacity`]). Every loop of this module runs over at most this many records, so every bound below is a formula in it (the WCET
/// constants row `ROOT_MAX_RECORDS`); [`RootTable::with_capacity`] clamps to it, so the bound is structural, not a promise made by the callers.
pub(crate) const ROOT_MAX_RECORDS: usize = 4097;
const _: () = assert!(ROOT_MAX_RECORDS == crate::limits::MAX_TASKS + 1);

/// The binary search's probes: `floor(log2 ROOT_MAX_RECORDS) + 1` halvings (the WCET constants row `ROOT_FIND_PROBES`), the same construction as `BTab::MAX_PROBES`. A search that fails to halve runs out of
/// iterations and answers "not found" instead of looping.
pub(crate) const ROOT_FIND_PROBES: usize = 13;
const _: () = assert!(ROOT_FIND_PROBES == (usize::BITS - ROOT_MAX_RECORDS.leading_zeros()) as usize);

/// ONE root's record.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RootRec {
    root: u64,
    /// The frame of the root table: meaningful in the PENDING and BORN states.
    rf: u64,
    birth: u8,
    state: u8,
    flags: u8,
}

impl RootRec {
    const EMPTY: RootRec = RootRec { root: 0, rf: 0, birth: B_NONE, state: S_DECLARED, flags: 0 };
}

pub(crate) struct RootTable {
    recs: Box<[RootRec]>,
    /// The records in use: `recs[..n]`, sorted by `root`, no two the same.
    n: usize,
}

impl RootTable {
    /// A table with room for `cap` roots (at most [`ROOT_MAX_RECORDS`]), reserved now and never grown.
    pub(crate) fn with_capacity(cap: usize) -> Self {
        RootTable { recs: vec![RootRec::EMPTY; cap.min(ROOT_MAX_RECORDS)].into_boxed_slice(), n: 0 }
    }

    /// The most roots this table holds records for.
    pub(crate) fn cap(&self) -> usize {
        self.recs.len()
    }

    /// The position of `root`'s record, or where it would go: a binary search, at most [`ROOT_FIND_PROBES`] halvings.
    fn find(&self, root: u64) -> Result<usize, usize> {
        let mut lo = 0usize;
        let mut hi = self.n;
        for _ in 0..ROOT_FIND_PROBES {
            if lo >= hi {
                break;
            }
            let mid = lo.saturating_add(hi.saturating_sub(lo) / 2);
            match self.recs.get(mid) {
                Some(r) if r.root == root => return Ok(mid),
                Some(r) if r.root < root => lo = mid.saturating_add(1),
                Some(_) => hi = mid,
                None => break,
            }
        }
        Err(lo)
    }

    fn rec(&self, root: u64) -> Option<&RootRec> {
        let i = self.find(root).ok()?;
        self.recs.get(i)
    }

    /// Make `root`'s record (if it has none) at its sorted place. `None` when the table is full: nothing changed. ONE counted shift over at most `cap` records.
    fn slot(&mut self, root: u64) -> Option<usize> {
        let pos = match self.find(root) {
            Ok(i) => return Some(i),
            Err(p) => p,
        };
        if self.n >= self.recs.len() {
            // PLANT `plant_root_cap_unchecked`: a full table aliases the newcomer onto the LAST record (an existing root silently vanishes)
            #[cfg(feature = "plant_root_cap_unchecked")]
            return self.n.checked_sub(1);
            #[cfg(not(feature = "plant_root_cap_unchecked"))]
            return None;
        }
        // shift `recs[pos..n]` up by one: at most `cap` steps
        for k in 0..self.n.saturating_sub(pos) {
            let i = self.n.saturating_sub(k);
            let prev = self.recs.get(i.saturating_sub(1)).copied().unwrap_or(RootRec::EMPTY);
            if let Some(dst) = self.recs.get_mut(i) {
                *dst = prev;
            }
        }
        if let Some(dst) = self.recs.get_mut(pos) {
            *dst = RootRec { root, rf: 0, birth: B_NONE, state: S_DECLARED, flags: 0 };
        }
        self.n = self.n.saturating_add(1);
        Some(pos)
    }

    /// Drop the record at `pos` (shift `recs[pos + 1..n]` down by one: at most `cap` steps).
    fn unslot(&mut self, pos: usize) {
        for i in pos..self.n.saturating_sub(1) {
            let next = self.recs.get(i.saturating_add(1)).copied().unwrap_or(RootRec::EMPTY);
            if let Some(dst) = self.recs.get_mut(i) {
                *dst = next;
            }
        }
        self.n = self.n.saturating_sub(1);
        if let Some(last) = self.recs.get_mut(self.n) {
            *last = RootRec::EMPTY;
        }
    }

    /// Whether `root` has a record, or one could be made for it (the room check of a birth).
    pub(crate) fn has_room_for(&self, root: u64) -> bool {
        self.n < self.cap() || self.find(root).is_ok()
    }

    // ---- by_root: the TREES THAT EXIST ------------------------------------------------------------------------------------------------------------------------------------------------------------------
    /// The frame of `root`'s root table when its tree exists (what `by_root.get` answered).
    pub(crate) fn born_rf(&self, root: u64) -> Option<u64> {
        self.rec(root).filter(|r| r.state == S_BORN).map(|r| r.rf)
    }

    /// Whether the tree for `root` exists (`by_root.contains_key`).
    pub(crate) fn has_born(&self, root: u64) -> bool {
        self.rec(root).is_some_and(|r| r.state == S_BORN)
    }

    /// The root of the record at index `i` when that record is a tree that exists; `None` past the records in use or for a record that is not a tree yet. The accessor of the counted loops that walk the
    /// trees (`for i in 0..ROOT_MAX_RECORDS`, stopping at [`RootTable::records`]): no iterator adaptors.
    pub(crate) fn born_root_at(&self, i: usize) -> Option<u64> {
        if i >= self.n {
            return None;
        }
        self.recs.get(i).filter(|r| r.state == S_BORN).map(|r| r.root)
    }

    /// Mark `root`'s record POISONED (O(log n): the binary search, one byte). `true` when the record exists and was not marked before.
    pub(crate) fn mark_poisoned(&mut self, root: u64) -> bool {
        let Ok(i) = self.find(root) else { return false };
        match self.recs.get_mut(i) {
            Some(r) if r.flags & F_POISONED == 0 => {
                r.flags |= F_POISONED;
                true
            }
            _ => false,
        }
    }

    /// Whether `root` is poisoned and its tasks are not all retired yet (the scheduler's and the syscall entry's question while a retirement is in flight).
    pub(crate) fn poisoned_pending(&self, root: u64) -> bool {
        self.rec(root).is_some_and(|r| r.flags & F_POISONED != 0 && r.flags & F_CONTAINED == 0)
    }

    /// Mark `root`'s retirement DONE (every task of the space retired).
    pub(crate) fn mark_contained(&mut self, root: u64) {
        if let Ok(i) = self.find(root) {
            if let Some(r) = self.recs.get_mut(i) {
                r.flags |= F_CONTAINED;
            }
        }
    }

    /// The records in use (`recs[..n]`): the counted loops' stop.
    pub(crate) fn records(&self) -> usize {
        self.n
    }

    /// The trees that exist, by root, ascending (`by_root.keys()`).
    pub(crate) fn born_roots(&self) -> impl DoubleEndedIterator<Item = u64> + '_ {
        self.recs.iter().take(self.n).filter(|r| r.state == S_BORN).map(|r| r.root)
    }

    /// The first tree whose root is `>= from` (`by_root.range(from..).next()`): a binary search, then the walk over records that are not trees yet (at most the records declared or staged).
    pub(crate) fn first_born_from(&self, from: u64) -> Option<u64> {
        let start = match self.find(from) {
            Ok(i) | Err(i) => i,
        };
        // ONE counted pass over `recs[start..n]`, at most ROOT_MAX_RECORDS records
        for i in start..self.n {
            if let Some(r) = self.recs.get(i) {
                if r.state == S_BORN {
                    return Some(r.root);
                }
            }
        }
        None
    }

    /// The trees that exist (`by_root.len()`).
    pub(crate) fn born_len(&self) -> usize {
        // ONE counted pass over `recs[..n]`, at most ROOT_MAX_RECORDS records
        let mut c = 0usize;
        for i in 0..self.n {
            if self.recs.get(i).is_some_and(|r| r.state == S_BORN) {
                c = c.saturating_add(1);
            }
        }
        c
    }

    /// The tree for `root` is born over the root table frame `rf` (`by_root.insert`). `false` when the table is full (nothing changed).
    pub(crate) fn set_born(&mut self, root: u64, rf: u64) -> bool {
        let Some(i) = self.slot(root) else { return false };
        if let Some(r) = self.recs.get_mut(i) {
            r.rf = rf;
            r.state = S_BORN;
        }
        true
    }

    // ---- born: HOW EACH ROOT WAS (OR WILL BE) BORN ---------------------------------------------------------------------------------------------------------------------------------------------------------
    /// How `root` was born or was declared (`born.get`).
    pub(crate) fn birth_of(&self, root: u64) -> Option<SpaceBirth> {
        self.rec(root).and_then(|r| birth_of_byte(r.birth))
    }

    /// Declare `root`'s birth, replacing any earlier declaration (`born.insert`). `false` when the table is full.
    pub(crate) fn declare(&mut self, root: u64, birth: SpaceBirth) -> bool {
        let Some(i) = self.slot(root) else { return false };
        if let Some(r) = self.recs.get_mut(i) {
            r.birth = birth_byte(birth);
        }
        true
    }

    /// Declare `root`'s birth only when nobody did (`born.entry(root).or_insert`). `false` when the table is full.
    pub(crate) fn declare_if_absent(&mut self, root: u64, birth: SpaceBirth) -> bool {
        let Some(i) = self.slot(root) else { return false };
        if let Some(r) = self.recs.get_mut(i) {
            if r.birth == B_NONE {
                r.birth = birth_byte(birth);
            }
        }
        true
    }

    /// The roots with a recorded birth, ascending, with it (`born.iter()`).
    pub(crate) fn births(&self) -> impl Iterator<Item = (u64, SpaceBirth)> + '_ {
        self.recs.iter().take(self.n).filter_map(|r| birth_of_byte(r.birth).map(|b| (r.root, b)))
    }

    // ---- win.pending: A STAGED ROOT WAITING FOR ITS TREE ---------------------------------------------------------------------------------------------------------------------------------------------------
    /// Whether `root`'s root pair is staged and its tree is not born (`pending.contains_key`).
    pub(crate) fn has_pending(&self, root: u64) -> bool {
        self.rec(root).is_some_and(|r| r.state == S_PENDING)
    }

    /// Stage `root` over the root table frame `rf`: with `overwrite` false an existing staging is kept (`pending.entry(root).or_insert(rf)`), with it true it is replaced (`pending.insert`). `false` when the table is
    /// full. A root whose tree is already born is left as it is.
    pub(crate) fn stage(&mut self, root: u64, rf: u64, overwrite: bool) -> bool {
        let Some(i) = self.slot(root) else { return false };
        if let Some(r) = self.recs.get_mut(i) {
            if r.state == S_DECLARED || (r.state == S_PENDING && overwrite) {
                r.rf = rf;
                r.state = S_PENDING;
            }
        }
        true
    }

    /// The staged frame for `root`, taken: the root is declared-only again (`pending.remove`).
    pub(crate) fn take_pending(&mut self, root: u64) -> Option<u64> {
        let i = self.find(root).ok()?;
        let r = self.recs.get_mut(i)?;
        if r.state != S_PENDING {
            return None;
        }
        r.state = S_DECLARED;
        let rf = r.rf;
        let empty = r.birth == B_NONE;
        if empty {
            self.unslot(i);
        }
        Some(rf)
    }

    /// The root is gone for good: its record leaves the table. Answers what `born.remove` and `by_root.remove` answered (its declared birth, the frame of its tree's root table when the tree existed); a staged
    /// frame is dropped with it (`pending.remove`).
    pub(crate) fn remove(&mut self, root: u64) -> (Option<SpaceBirth>, Option<u64>) {
        let Ok(i) = self.find(root) else { return (None, None) };
        let (birth, born) = match self.recs.get(i) {
            Some(r) => (birth_of_byte(r.birth), (r.state == S_BORN).then_some(r.rf)),
            None => (None, None),
        };
        self.unslot(i);
        (birth, born)
    }

    /// The records in use.
    pub(crate) fn len(&self) -> usize {
        self.n
    }
}

#[cfg(test)]
#[path = "rootidx_tests.rs"]
mod tests;

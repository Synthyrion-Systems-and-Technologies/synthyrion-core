// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A TASK'S FILE GRANTS AS A SEALED RECORD** (F6/F7 FILE-GRANTS-STATE-1). `FsBinding.grants` was a kernel `BTreeMap<(task, file), SealedCap>`: the capability the attached store minted for a task over
//! a file, installed by the trusted bootstrap (`Kernel::install_file_grant`) and looked up when the task maps the file. A grant belongs to ONE task and dies with it, so it is one more sealed piece of
//! the task's own frame (piece 5, journal tag 5), and a boot task homed on the heap keeps the same bounded list in its `TaskX`. The list is BOUNDED: [`MAX_FILE_GRANTS`] files per task, an
//! install that would need a fifth distinct file is REFUSED (`install_file_grant` answers `false`, exactly as it does with no store attached); an install for a file the task already holds replaces that
//! grant. The bound is measured: over every scene and every test of the tree a task holds at most TWO distinct files (the two-file case is `tests/file_door.rs`); 4 is twice that.
//!
//! 37 data words sealed with `rowseal`: 0 flags (bit `i` of 0..4: slot `i` holds a grant; every other bit zero), then four slots of nine words: the file id and the capability (`SEALED_CAP_WORDS`
//! words). An empty slot is nine zero words. A word that breaks a rule, a capability that is no capability or is the inert filler, a file id of 0 in a used slot decodes to `None`: a corrupted row is
//! refused, never ignored. (A capability whose object is NOT the file it is filed under is stored as it is: the kernel's own `cap.object() != file` refusal at map time is part of the file door's
//! contract and has its own test.)
use crate::rowseal::{block_words, Block, Seal};
use synthyrion_capauth::{SealedCap, SEALED_CAP_WORDS};

/// Files a task may hold a grant over (see the module comment: the measured maximum is 2).
pub(crate) const MAX_FILE_GRANTS: usize = 4;
pub(crate) const GRANTS_DATA_WORDS: usize = 37;
/// 37 data words, 20 check words, the parity word and the block check: `rowseal::block_words(37)`.
pub(crate) const GRANTS_BLOCK_WORDS: usize = 59;
const _: () = assert!(GRANTS_BLOCK_WORDS == block_words(GRANTS_DATA_WORDS), "the grants block's width is rowseal::block_words of its data words");
const SLOT_WORDS: usize = 1 + SEALED_CAP_WORDS;
const _: () = assert!(1 + MAX_FILE_GRANTS * SLOT_WORDS == GRANTS_DATA_WORDS, "the layout fills the record exactly: flags, then four slots of a file id and a capability");
/// The domain of the record's check words ("TSKF").
const DOM_TASKGRANTS: u64 = 0x5453_4B46;

/// The data word of slot `i`'s file id, for `i < MAX_FILE_GRANTS` (inside the record, asserted above: the wrapping forms never wrap).
fn file_w(i: usize) -> usize {
    1usize.wrapping_add(i.wrapping_mul(SLOT_WORDS))
}
/// The data word of slot `i`'s capability word `k`, for `i < MAX_FILE_GRANTS`, `k < SEALED_CAP_WORDS`.
fn cap_w(i: usize, k: usize) -> usize {
    file_w(i).wrapping_add(1).wrapping_add(k)
}

fn seal() -> Seal<GRANTS_DATA_WORDS, GRANTS_BLOCK_WORDS> {
    Seal { dom: DOM_TASKGRANTS }
}

/// The record sealed from its data words (the journal re-seals a piece from the words it logged).
pub(crate) fn seal_words(w: &[u64; GRANTS_DATA_WORDS], loc: u64) -> Block<GRANTS_BLOCK_WORDS> {
    seal().seal(w, loc)
}

/// The file grants of a task.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct TaskXGrants {
    pub(crate) slots: [Option<(u64, SealedCap)>; MAX_FILE_GRANTS],
}

impl TaskXGrants {
    /// A task that holds no grant: `of(&TaskX::default())` as a constant (what a damaged piece of a framed row reads as; a test holds the two equal).
    pub(crate) const IDLE: TaskXGrants = TaskXGrants { slots: [None; MAX_FILE_GRANTS] };

    #[cfg(test)] // HEAPROW-INBOX unit 6: the heap row is deleted; the monolithic `TaskX` bridge is the tests' reference shape
    pub(crate) fn of(x: &super::TaskX) -> TaskXGrants {
        x.grants
    }

    /// Write the list into a `TaskX` (its other fields are left as they are).
    #[cfg(test)]
    pub(crate) fn apply(&self, x: &mut super::TaskX) {
        x.grants = *self;
    }

    /// The capability granted over `file`, if any. At most one slot names a file (`insert` replaces).
    #[cfg(any(test, feature = "file-host"))]
    pub(crate) fn find(&self, file: u64) -> Option<SealedCap> {
        match self.slots {
            [Some((f, c)), ..] if f == file => Some(c),
            [_, Some((f, c)), ..] if f == file => Some(c),
            [_, _, Some((f, c)), ..] if f == file => Some(c),
            [_, _, _, Some((f, c))] if f == file => Some(c),
            _ => None,
        }
    }

    /// Grant `cap` over `file`: replaces the grant the task already holds over that file, else takes the first free slot; `false` (nothing changed) when all [`MAX_FILE_GRANTS`] slots hold other
    /// files. A file id of 0 is never a file (ids start at 1) and is refused.
    #[cfg(any(test, feature = "file-host"))]
    pub(crate) fn insert(&mut self, file: u64, cap: SealedCap) -> bool {
        if file == 0 {
            return false;
        }
        let at = match self.slots {
            [Some((f, _)), ..] if f == file => 0,
            [_, Some((f, _)), ..] if f == file => 1,
            [_, _, Some((f, _)), ..] if f == file => 2,
            [_, _, _, Some((f, _))] if f == file => 3,
            [None, ..] => 0,
            [_, None, ..] => 1,
            [_, _, None, _] => 2,
            [_, _, _, None] => 3,
            _ => return false,
        };
        match self.slots.get_mut(at) {
            Some(s) => {
                *s = Some((file, cap));
                true
            }
            None => false,
        }
    }

    /// Equality for tests (`SealedCap` is compared through its words).
    #[cfg(test)]
    pub(crate) fn same(&self, o: &TaskXGrants) -> bool {
        let w = |g: &TaskXGrants| g.slots.map(|s| s.map(|(f, c)| (f, c.to_words())));
        w(self) == w(o)
    }

    /// The 37 data words. PLANT (feature `plant_taskxgrants_file_dropped`): a slot's file id is left out of the layout (the flag still says the slot is used).
    pub(crate) fn words(&self) -> [u64; GRANTS_DATA_WORDS] {
        let mut w = [0u64; GRANTS_DATA_WORDS];
        let mut put = |i: usize, v: u64| {
            if let Some(s) = w.get_mut(i) {
                *s = v;
            }
        };
        let mut flags = 0u64;
        for i in 0..MAX_FILE_GRANTS {
            if let Some(Some((file, cap))) = self.slots.get(i) {
                flags |= 1u64 << (i & 3);
                #[cfg(not(feature = "plant_taskxgrants_file_dropped"))]
                put(file_w(i), *file);
                #[cfg(feature = "plant_taskxgrants_file_dropped")]
                let _ = file;
                let cw = cap.to_words();
                for k in 0..SEALED_CAP_WORDS {
                    put(cap_w(i, k), cw.get(k).copied().unwrap_or(0));
                }
            }
        }
        put(0, flags);
        w
    }

    #[cfg(test)]
    pub(crate) fn seal_at(&self, loc: u64) -> Block<GRANTS_BLOCK_WORDS> {
        seal().seal(&self.words(), loc)
    }

    /// Repair what one bad word can be repaired from, in place (`rowseal`'s rules); the caller writes the block back.
    pub(crate) fn heal_block(b: &mut Block<GRANTS_BLOCK_WORDS>, loc: u64) -> crate::cspace::caprec::Healed {
        seal().heal(b, loc)
    }

    /// The grants of a block that verifies at `loc` and obeys the layout rules, else `None`.
    pub(crate) fn from_block(b: &Block<GRANTS_BLOCK_WORDS>, loc: u64) -> Option<TaskXGrants> {
        let Some(w) = seal().data_of(b, loc) else { return None };
        let at = |i: usize| w.get(i).copied().unwrap_or(0);
        let flags = at(0);
        if flags & !0xF != 0 {
            return None;
        }
        let mut out = TaskXGrants::IDLE;
        for i in 0..MAX_FILE_GRANTS {
            let file = at(file_w(i));
            let mut words = [0u64; SEALED_CAP_WORDS];
            let mut all_zero = file == 0;
            for k in 0..SEALED_CAP_WORDS {
                let v = at(cap_w(i, k));
                if v != 0 {
                    all_zero = false;
                }
                if let Some(s) = words.get_mut(k) {
                    *s = v;
                }
            }
            let used = flags & (1u64 << (i & 3)) != 0;
            let slot = if used {
                match SealedCap::from_words(&words) {
                    Some(c) if !c.is_filler() && file != 0 => Some((file, c)),
                    _ => return None,
                }
            } else {
                if !all_zero {
                    return None;
                }
                None
            };
            if let Some(s) = out.slots.get_mut(i) {
                *s = slot;
            }
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cspace::caprec::Healed;
    use synthyrion_capauth::CapAuthority;
    use synthyrion_caps::{ObjKind, Rights};

    fn next(x: &mut u64) -> u64 {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x >> 17
    }

    fn random_grants(a: &CapAuthority, s: &mut u64) -> TaskXGrants {
        let mut g = TaskXGrants::IDLE;
        for _ in 0..(next(s) % 5) {
            let max = Rights::from_bits_truncate(next(s) as u32 | 1);
            let file = next(s) % 9 + 1;
            let cap = a.mint(ObjKind::Memory, file, max).attenuate(Rights::from_bits_truncate(next(s) as u32));
            let _ = g.insert(file, cap);
        }
        g
    }

    /// **Round trip.** 6,000 random lists (0 to 4 grants over files drawn from nine, so replacements and refusals happen) seal and come back equal, and the block verifies only at its own place.
    /// Planted fault (feature `plant_taskxgrants_file_dropped`): a slot's file id is not stored -> RED.
    #[test]
    fn the_grants_round_trip_and_only_at_their_own_place() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.grts.k001");
        let mut s = 0x2545_F491_4F6C_DD1Du64;
        for i in 0..6_000u64 {
            let g = random_grants(&a, &mut s);
            let b = g.seal_at(0x100 + i);
            let back = TaskXGrants::from_block(&b, 0x100 + i).unwrap_or_else(|| panic!("case {i} did not decode"));
            assert!(back.same(&g), "case {i}: {back:?} vs {g:?}");
            assert!(TaskXGrants::from_block(&b, 0x101 + i).is_none());
        }
    }

    /// **The list is bounded and replaces by file.** Four distinct files fit, a fifth is REFUSED and changes nothing, a second grant over a held file replaces it (even when the list is full), file 0 is
    /// refused, and `find` answers exactly the capability filed under each file.
    #[test]
    fn the_list_holds_four_files_refuses_a_fifth_and_replaces_by_file() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.grts.k002");
        let cap = |file: u64, r: Rights| a.mint(ObjKind::Memory, file, r);
        let mut g = TaskXGrants::IDLE;
        for f in 1..=4u64 {
            assert!(g.insert(f, cap(f, Rights::READ)), "file {f} fits");
        }
        let before = g;
        assert!(!g.insert(5, cap(5, Rights::READ)), "a fifth distinct file is refused");
        assert!(g.same(&before), "and changes nothing");
        assert!(g.insert(3, cap(3, Rights::READ.union(Rights::WRITE))), "a held file is replaced even when the list is full");
        assert_eq!(g.find(3).map(|c| c.rights()), Some(Rights::READ.union(Rights::WRITE)));
        assert_eq!(g.find(1).map(|c| c.object()), Some(1));
        assert!(g.find(5).is_none() && g.find(0).is_none());
        assert!(!TaskXGrants::IDLE.clone().insert(0, cap(0, Rights::READ)), "file 0 is never a file");
    }

    /// **Differential against the real `TaskX`.** `of` then `apply` leave every other field as it was.
    #[test]
    fn apply_sets_the_list_and_leaves_every_other_field_alone() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.grts.k003");
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..1_000 {
            let g = random_grants(&a, &mut s);
            let mut x = super::super::TaskX::default();
            x.bound = Some(5);
            x.mcp = 9;
            g.apply(&mut x);
            assert!(TaskXGrants::of(&x).same(&g));
            assert_eq!((x.bound, x.mcp), (Some(5), 9), "other fields untouched");
        }
        assert!(TaskXGrants::of(&super::super::TaskX::default()).same(&TaskXGrants::IDLE), "IDLE is the grant list of a default task");
    }

    /// **Guarded like a capability record, and strict about the layout.** Every single-bit flip of every word of 2 random blocks is repaired to the ORIGINAL list; words in a slot the flags call empty,
    /// an unknown flag bit, a used slot with file 0 and the inert filler as a capability are each refused when correctly sealed.
    #[test]
    fn every_single_flip_is_repaired_and_a_malformed_layout_is_refused() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.grts.k004");
        let mut s = 0xDEAD_BEEF_1234_5678u64;
        for _ in 0..2 {
            let g = random_grants(&a, &mut s);
            let loc = next(&mut s) & 0xFFFF;
            let good = g.seal_at(loc);
            for word in 0..GRANTS_BLOCK_WORDS {
                for bit in 0..64 {
                    let mut x = good;
                    x[word] ^= 1u64 << bit;
                    let how = seal().heal(&mut x, loc);
                    assert!(!matches!(how, Healed::Unrepairable | Healed::Empty), "word {word} bit {bit}: {how:?}");
                    let back = TaskXGrants::from_block(&x, loc).unwrap_or_else(|| panic!("word {word} bit {bit}: not readable after repair"));
                    assert!(back.same(&g), "word {word} bit {bit}");
                }
            }
        }
        let base = TaskXGrants::IDLE.words();
        let try_w = |w: [u64; GRANTS_DATA_WORDS]| TaskXGrants::from_block(&seal().seal(&w, 5), 5);
        assert!(try_w(base).is_some());
        let mut w = base;
        w[file_w(1)] = 7;
        assert!(try_w(w).is_none(), "a file id in a slot the flags call empty");
        let mut w = base;
        w[cap_w(2, 3)] = 7;
        assert!(try_w(w).is_none(), "capability words in a slot the flags call empty");
        let mut w = base;
        w[0] |= 1 << 5;
        assert!(try_w(w).is_none(), "an unknown flag bit");
        let mut w = base;
        w[0] |= 1;
        let fill = SealedCap::FILLER.to_words();
        w[file_w(0)] = 3;
        for k in 0..SEALED_CAP_WORDS {
            w[cap_w(0, k)] = fill[k];
        }
        assert!(try_w(w).is_none(), "the inert filler is no grant");
        let c = a.mint(ObjKind::Memory, 3, Rights::READ);
        let mut w = base;
        w[0] |= 1;
        for (k, v) in c.to_words().iter().enumerate() {
            w[cap_w(0, k)] = *v;
        }
        assert!(try_w(w).is_none(), "a used slot with file 0");
    }
}

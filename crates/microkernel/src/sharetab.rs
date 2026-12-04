// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE SHARE TABLE IN ITS OWN FRAMES** (F6/F7, lane SCHED-STATE, 2026-10-30; owner-coordinator decision (a)). The table of published-but-not-yet-attached shares used to be an
//! inline `synthyrion_btab::BTab<u64, Share, MAX_SHARES>` INSIDE `Kernel`: 1024 slots of 40 bytes, 40,960 B of a 57 KB struct, so every move of a `Kernel` (the builder's
//! `init_in*` temporary, 57,160 / 57,464 B against a 57,344 B budget) carried it. It is now words in frames the kernel reserves ONCE, at construction, out of its own arena
//! ([`SHARE_TABLE_FRAMES`] of them), read and written through the same [`ObjRam`] seam notifications use (`objmem.rs`). A fixed table reserved at construction is fixed kernel state,
//! not a runtime heap allocation; it adds no allocation and no new refusal to a publish.
//!
//! **Same behaviour as `BTab`, by construction and by a differential test** (`tests` below, an operation sequence run against both): a sorted array of entries, the first `len`
//! slots occupied, the same binary search (a counted loop of at most `floor(log2 MAX_SHARES) + 1` probes), an existing key REPLACED, a NEW key into a full table REFUSED with the
//! table unchanged, `remove` and `insert` shifting the tail by one slot, `retain` compacting in place in key order, iteration in key order. An entry is five words
//! `[key, owner_root, owner_virt, len, peer]`; a slot whose `peer` word is zero is empty (a task id is never 0: the same niche the inline table used). Only the COUNT lives in `Kernel`.
//!
//! A vacated slot is ZEROED, so a frame never holds a record of a share that is gone (and the host emulation, which keeps only non-zero words, holds nothing for an empty table).
//! A window that refuses an access reads as zero (counted by `ObjRam`): the table then reads as absent entries, never a panic.
use crate::bindings::Share;
use crate::limits::MAX_SHARES;
use crate::objmem::ObjRam;
use core::num::NonZeroU64;

/// The rule a share-table prune keeps entries by (F29-HEAL 2b-iii part B, U2): a closed set, one variant per kernel caller.
pub(crate) enum ShareKeep<'a> {
    /// A disposed box: drop the offers it made (`owner_root == root`) and the offers naming a peer that no longer exists (`!tasks.contains_key(peer)`).
    DeadBox { root: u64, tasks: &'a crate::tasktable::TaskTable },
    /// A region unmapped: drop the offers of `(root, virt)`.
    Mapping { root: u64, virt: u64 },
    /// A task retired: drop the offers naming it as their peer.
    Peer(NonZeroU64),
}

impl ShareKeep<'_> {
    /// Does the rule keep this entry?
    pub(crate) fn keeps(&self, s: &Share) -> bool {
        match self {
            ShareKeep::DeadBox { root, tasks } => s.owner_root != *root && tasks.contains_key(&s.peer.get()),
            ShareKeep::Mapping { root, virt } => !(s.owner_root == *root && s.owner_virt == *virt),
            ShareKeep::Peer(peer) => s.peer != *peer,
        }
    }
}

/// Words of one entry: key, owner_root, owner_virt, len, peer.
pub(crate) const SHARE_ENTRY_WORDS: usize = 5;
/// Bytes of one entry (40: the size the inline table's slot had).
pub(crate) const SHARE_ENTRY_BYTES: usize = SHARE_ENTRY_WORDS * 8;
/// **The frames the kernel reserves for the share table**, derived from the capacity and the entry size, never typed: `ceil(MAX_SHARES * 40 / 4096)` (10 at 1024 shares). Reserved from the
/// END of the kernel's own arena when it is built (so every address at the start of the arena is what it was), so a fresh kernel has `frames_in_use() == SHARE_TABLE_FRAMES` and `frames_free() == frames_total() - SHARE_TABLE_FRAMES`; a test that pins a frame count states it with this constant.
pub const RESERVED_TABLE_FRAMES: usize = SHARE_ENTRY_FRAMES + crate::epochtab::EPOCH_TABLE_FRAMES;

/// **The old name of [`RESERVED_TABLE_FRAMES`], kept as an alias** (EPOCHS-WIRE-1): the block the kernel reserves at the END of its arena holds the share table's [`SHARE_ENTRY_FRAMES`] frames
/// FIRST and the revocation-epoch table's [`crate::EPOCH_TABLE_FRAMES`] frames right after them. Every use of this name means "the kernel's own reserved tables" (frame accounting, the boot
/// region chooser, the smallest legal arena), which is what it always meant for the one table that existed; it no longer means the share table alone.
pub const SHARE_TABLE_FRAMES: usize = RESERVED_TABLE_FRAMES;

/// The frames of the share table's own entries (`ceil(MAX_SHARES * 40 / 4096)`, 10 at 1024 shares). Since F6/F7 gap 1 the scheduling contexts no longer have a reserved block, so
/// [`SHARE_TABLE_FRAMES`] (the frames the kernel reserves for its fixed tables) is this and nothing else.
pub const SHARE_ENTRY_FRAMES: usize = (MAX_SHARES * SHARE_ENTRY_BYTES).div_ceil(crate::space::FRAME_SIZE as usize);

/// The most probes a search makes: `floor(log2 MAX_SHARES) + 1`, as `BTab::MAX_PROBES`. Written as a LITERAL (11) so `synthyrion_wcetan check` can match `const SHARE_PROBES: usize = <n>;` in this file against `wcet_constants.tsv`
/// (the epoch table's EPOCH_PROBES is the precedent); the assertion below keeps it equal to the formula.
const SHARE_PROBES: usize = 11;
const _: () = assert!(SHARE_PROBES == (usize::BITS - MAX_SHARES.leading_zeros()) as usize, "SHARE_PROBES must be floor(log2 MAX_SHARES) + 1");

/// The refusal of a NEW key into a full table: nothing was written (`synthyrion_btab::Full` also handed the value back; the caller here keeps its own copy).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Full;

/// The share table: the count, and where its first slot is (the physical address of the first reserved frame).
pub(crate) struct ShareTab {
    len: usize,
    base: u64,
}

impl ShareTab {
    pub(crate) const fn new(base: u64) -> Self {
        ShareTab { len: 0, base }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The address of word `w` of slot `i`, or `None` for a slot past the capacity or an address that wraps.
    fn word_pa(&self, i: usize, w: usize) -> Option<u64> {
        if i >= MAX_SHARES || w >= SHARE_ENTRY_WORDS {
            return None;
        }
        let off = (i as u64).checked_mul(SHARE_ENTRY_BYTES as u64)?.checked_add((w as u64).checked_mul(8)?)?;
        self.base.checked_add(off)
    }

    fn rd(&self, ram: &ObjRam, i: usize, w: usize) -> u64 {
        match self.word_pa(i, w) {
            Some(pa) => ram.peek(pa),
            None => 0,
        }
    }

    fn wr(&self, ram: &mut ObjRam, i: usize, w: usize, v: u64) {
        if let Some(pa) = self.word_pa(i, w) {
            ram.write(pa, v);
        }
    }

    /// The key in slot `i`, or `None` for an empty slot (its `peer` word is zero).
    fn key_at(&self, ram: &ObjRam, i: usize) -> Option<u64> {
        if self.rd(ram, i, 4) == 0 {
            return None;
        }
        Some(self.rd(ram, i, 0))
    }

    fn read_entry(&self, ram: &ObjRam, i: usize) -> Option<(u64, Share)> {
        let peer = NonZeroU64::new(self.rd(ram, i, 4))?;
        Some((self.rd(ram, i, 0), Share { owner_root: self.rd(ram, i, 1), owner_virt: self.rd(ram, i, 2), len: self.rd(ram, i, 3), peer }))
    }

    fn write_entry(&self, ram: &mut ObjRam, i: usize, e: Option<(u64, Share)>) {
        let (k, r, v, l, p) = match e {
            Some((k, s)) => (k, s.owner_root, s.owner_virt, s.len, s.peer.get()),
            None => (0, 0, 0, 0, 0),
        };
        self.wr(ram, i, 0, k);
        self.wr(ram, i, 1, r);
        self.wr(ram, i, 2, v);
        self.wr(ram, i, 3, l);
        self.wr(ram, i, 4, p);
    }

    fn copy_entry(&self, ram: &mut ObjRam, from: usize, to: usize) {
        let e = self.read_entry(ram, from);
        self.write_entry(ram, to, e);
    }

    /// **Binary search**, as `BTab::find`: `Ok(i)` the key is in slot `i`; `Err(i)` it would go in slot `i`. A counted loop of at most [`MAX_PROBES`] iterations.
    pub(crate) fn find(&self, ram: &ObjRam, key: u64) -> Result<usize, usize> {
        let (mut lo, mut hi) = (0usize, self.len);
        for _ in 0..SHARE_PROBES {
            if lo >= hi {
                break;
            }
            let mid = lo + (hi - lo) / 2;
            match self.key_at(ram, mid) {
                Some(k) => {
                    if k < key {
                        lo = mid + 1;
                    } else if k > key {
                        hi = mid;
                    } else {
                        return Ok(mid);
                    }
                }
                // an empty slot inside `len` cannot happen; stop rather than loop
                None => return Err(lo),
            }
        }
        Err(lo)
    }

    pub(crate) fn get(&self, ram: &ObjRam, key: u64) -> Option<Share> {
        let i = self.find(ram, key).ok()?;
        self.read_entry(ram, i).map(|(_, s)| s)
    }

    /// **Insert**, as `BTab::insert`: an existing key has its value replaced and the old value returned; a new key goes in sorted position; a NEW key into a FULL table is refused with the
    /// table unchanged. BOUND: the search plus a shift of at most `MAX_SHARES - 1` entries.
    pub(crate) fn insert(&mut self, ram: &mut ObjRam, key: u64, value: Share) -> Result<Option<Share>, Full> {
        match self.find(ram, key) {
            Ok(i) => {
                let old = self.read_entry(ram, i).map(|(_, s)| s);
                self.write_entry(ram, i, Some((key, value)));
                Ok(old)
            }
            Err(pos) => {
                #[cfg(not(feature = "plant_sharetab_no_full_refusal"))]
                if self.len >= MAX_SHARES {
                    return Err(Full);
                }
                #[cfg(feature = "plant_sharetab_no_full_refusal")]
                if self.len > MAX_SHARES {
                    return Err(Full); // the plant: the last slot is overwritten instead of refused
                }
                #[cfg(feature = "plant_sharetab_unsorted")]
                let pos = self.len; // the plant: a new key is appended, the table is no longer sorted
                // shift the tail up by one slot, last first (at most MAX_SHARES - 1 moves)
                let mut i = self.len.min(MAX_SHARES.saturating_sub(1));
                // a COUNTED pass (F29-HEAL 2b-iii part B): at most MAX_SHARES iterations, a `pos` break
                for _ in 0..MAX_SHARES {
                    if i <= pos {
                        break;
                    }
                    self.copy_entry(ram, i - 1, i);
                    i -= 1;
                    // PLANT (`plant_sharetab_shift_stops_early`): the tail shift stops after one move, so entries are lost
                    #[cfg(feature = "plant_sharetab_shift_stops_early")]
                    {
                        break;
                    }
                }
                self.write_entry(ram, pos, Some((key, value)));
                self.len = self.len.saturating_add(1).min(MAX_SHARES); // `len < MAX_SHARES` here: never saturates
                Ok(None)
            }
        }
    }

    /// **Remove**, as `BTab::remove`: the value of the key, or `None`; the tail shifts down by one and the vacated last slot is zeroed.
    pub(crate) fn remove(&mut self, ram: &mut ObjRam, key: u64) -> Option<Share> {
        let pos = self.find(ram, key).ok()?;
        let taken = self.read_entry(ram, pos).map(|(_, s)| s);
        let mut i = pos;
        // `i < len <= MAX_SHARES`, so `saturating_add(1)` is `+ 1` (it can never saturate); spelled so no overflow check exists
        // a COUNTED pass (F29-HEAL 2b-iii part B): at most MAX_SHARES iterations, a `len` break
        for _ in 0..MAX_SHARES {
            if i.saturating_add(1) >= self.len {
                break;
            }
            self.copy_entry(ram, i.saturating_add(1), i);
            i = i.saturating_add(1);
            // PLANT (`plant_sharetab_shift_stops_early`): the tail shift stops after one move, so entries are lost
            #[cfg(feature = "plant_sharetab_shift_stops_early")]
            {
                break;
            }
        }
        self.write_entry(ram, i, None);
        self.len = self.len.saturating_sub(1);
        taken
    }

    /// **Retain by a named rule** (F29-HEAL 2b-iii part B, U2): keep the entries `keep` accepts (in key order), compacting in place; the slots past the new count are zeroed. The three kernel callers
    /// pass a [`ShareKeep`] (a closed set of rules, no `dyn`/generic closure whose call the analyser cannot cost). BOUND: two COUNTED passes over at most `MAX_SHARES` slots
    /// (`for r in 0..MAX_SHARES`, a `len` break; `for z in w..MAX_SHARES`, a `len` break).
    pub(crate) fn retain_by(&mut self, ram: &mut ObjRam, keep: &ShareKeep<'_>) {
        let mut w = 0usize;
        for r in 0..MAX_SHARES {
            if r >= self.len {
                break;
            }
            if let Some((k, s)) = self.read_entry(ram, r) {
                // PLANT (`plant_share_keep_keeps_all`): the rule is never applied, every offer is kept.
                if keep.keeps(&s) || cfg!(feature = "plant_share_keep_keeps_all") {
                    self.write_entry(ram, w, Some((k, s)));
                    w = w.saturating_add(1); // `w <= r < len <= MAX_SHARES`: never saturates
                }
            }
        }
        for z in w..MAX_SHARES {
            if z >= self.len {
                break;
            }
            self.write_entry(ram, z, None);
        }
        self.len = w;
    }

    /// **Retain**, as `BTab::retain`: keep the entries `f` accepts (in key order, `f` may change the value), compacting in place; the slots past the new count are zeroed. TEST-ONLY since U2: the kernel
    /// retains through [`ShareTab::retain_by`] (a closure call has no cost the analyser can name).
    /// BOUND: one pass over at most `MAX_SHARES` slots.
    #[cfg(test)]
    pub(crate) fn retain<F: FnMut(u64, &mut Share) -> bool>(&mut self, ram: &mut ObjRam, f: &mut F) {
        let mut w = 0usize;
        let mut r = 0usize;
        while r < self.len {
            let keep = match self.read_entry(ram, r) {
                Some((k, mut s)) => {
                    if f(k, &mut s) {
                        self.write_entry(ram, w, Some((k, s)));
                        true
                    } else {
                        false
                    }
                }
                None => false,
            };
            if keep {
                w = w.saturating_add(1); // `w <= r < len <= MAX_SHARES`: never saturates
            }
            r = r.saturating_add(1);
        }
        let mut z = w;
        while z < self.len {
            self.write_entry(ram, z, None);
            z = z.saturating_add(1);
        }
        self.len = w;
    }

    /// The entry in slot `i` in key order (for iteration), or `None` past the count.
    pub(crate) fn nth(&self, ram: &ObjRam, i: usize) -> Option<(u64, Share)> {
        if i >= self.len {
            return None;
        }
        self.read_entry(ram, i)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use synthyrion_btab::BTab;

    fn sh(n: u64) -> Share {
        Share { owner_root: n.wrapping_mul(3), owner_virt: n.wrapping_mul(5), len: 4096 * (1 + n % 7), peer: NonZeroU64::new(1 + n % 40).expect("nonzero") }
    }

    /// xorshift: a fixed pseudo-random stream, so a failure replays.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    fn same(model: &BTab<u64, Share, MAX_SHARES>, t: &ShareTab, ram: &ObjRam, step: usize) {
        assert_eq!(model.len(), t.len(), "len diverged at step {step}");
        let a: alloc::vec::Vec<(u64, u64, u64, u64, u64)> = model.iter().map(|(&k, s)| (k, s.owner_root, s.owner_virt, s.len, s.peer.get())).collect();
        let b: alloc::vec::Vec<(u64, u64, u64, u64, u64)> = (0..t.len()).filter_map(|i| t.nth(ram, i)).map(|(k, s)| (k, s.owner_root, s.owner_virt, s.len, s.peer.get())).collect();
        assert_eq!(a, b, "the table (order and content) diverged at step {step}");
    }

    /// DIFFERENTIAL: the same random operation stream against the old inline `BTab` and the frame table; every result and the whole table (in order) must agree after every step.
    /// A key range of 1.5 x MAX_SHARES keeps the table crossing its capacity, so the full refusal is exercised as well as insert, replace, remove, retain and iteration.
    #[test]
    fn the_frame_table_behaves_exactly_like_the_inline_table() {
        let mut ram = ObjRam::new();
        let mut t = ShareTab::new(0x1000_0000);
        let mut model: BTab<u64, Share, MAX_SHARES> = BTab::new();
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let range = (MAX_SHARES as u64) * 3 / 2;
        for step in 0..30_000usize {
            let key = 1 + rng.next() % range;
            match rng.next() % 16 {
                0..=8 => {
                    let v = sh(rng.next() % 1000);
                    let a = model.insert(key, v).map_err(|_| ());
                    let b = t.insert(&mut ram, key, v).map_err(|_| ());
                    assert_eq!(a.map(|o| o.map(|s| s.owner_root)), b.map(|o| o.map(|s| s.owner_root)), "insert result diverged at step {step}");
                }
                9..=12 => {
                    let a = model.remove(&key).map(|s| s.owner_root);
                    let b = t.remove(&mut ram, key).map(|s| s.owner_root);
                    assert_eq!(a, b, "remove result diverged at step {step}");
                }
                13 => {
                    let m = 2 + rng.next() % 5;
                    let drop_peer = rng.next() % 40;
                    model.retain(|k, v| {
                        v.owner_virt = v.owner_virt.wrapping_add(1); // retain may change a kept value
                        k % m != 0 && v.peer.get() != 1 + drop_peer
                    });
                    t.retain(&mut ram, &mut |k, v| {
                        v.owner_virt = v.owner_virt.wrapping_add(1);
                        k % m != 0 && v.peer.get() != 1 + drop_peer
                    });
                }
                _ => {
                    let a = model.get(&key).map(|s| (s.owner_root, s.owner_virt, s.len, s.peer.get()));
                    let b = t.get(&ram, key).map(|s| (s.owner_root, s.owner_virt, s.len, s.peer.get()));
                    assert_eq!(a, b, "get diverged at step {step}");
                }
            }
            if step % 97 == 0 || step < 200 {
                same(&model, &t, &ram, step);
            }
        }
        same(&model, &t, &ram, usize::MAX);
        assert!(model.len() > 0, "the stream left the table empty: the comparison compared nothing");
    }

    /// The stream must actually reach the capacity (otherwise the full-refusal branch is never compared).
    #[test]
    fn the_differential_stream_reaches_the_full_refusal() {
        let mut ram = ObjRam::new();
        let mut t = ShareTab::new(0x1000_0000);
        for i in 0..MAX_SHARES as u64 {
            assert!(t.insert(&mut ram, 1 + i, sh(i)).is_ok());
        }
        assert_eq!(t.len(), MAX_SHARES);
        assert!(t.insert(&mut ram, 1_000_000, sh(1)).is_err(), "a new key into a full table is refused");
        assert_eq!(t.len(), MAX_SHARES, "a refused insert changes nothing");
        assert!(t.insert(&mut ram, 5, sh(9)).is_ok(), "an existing key is replaced even when full");
    }

    /// A removed or compacted-away entry leaves no word behind (the host emulation holds only non-zero words).
    #[test]
    fn a_vacated_slot_is_zero() {
        let mut ram = ObjRam::new();
        let mut t = ShareTab::new(0x1000_0000);
        for i in 0..10u64 {
            let _ = t.insert(&mut ram, 1 + i, sh(i));
        }
        t.retain(&mut ram, &mut |k, _| k % 2 == 0);
        for i in 5..10 {
            assert_eq!(t.rd(&ram, i, 4), 0, "slot {i} past the count must be empty");
        }
        while t.len() > 0 {
            let k = t.nth(&ram, 0).map(|(k, _)| k).unwrap_or(0);
            let _ = t.remove(&mut ram, k);
        }
        for i in 0..10 {
            for w in 0..SHARE_ENTRY_WORDS {
                assert_eq!(t.rd(&ram, i, w), 0, "slot {i} word {w} must be zero once the table is empty");
            }
        }
    }

    #[test]
    fn the_reservation_is_derived_from_the_capacity() {
        assert!(SHARE_ENTRY_FRAMES * 4096 >= MAX_SHARES * SHARE_ENTRY_BYTES);
        assert!((SHARE_ENTRY_FRAMES - 1) * 4096 < MAX_SHARES * SHARE_ENTRY_BYTES, "one frame fewer would not hold the table");
        assert_eq!(SHARE_TABLE_FRAMES, RESERVED_TABLE_FRAMES, "the alias is the whole reserved block");
        assert_eq!(RESERVED_TABLE_FRAMES, SHARE_ENTRY_FRAMES + crate::epochtab::EPOCH_TABLE_FRAMES, "the share table's frames then the epoch table's");
    }
}

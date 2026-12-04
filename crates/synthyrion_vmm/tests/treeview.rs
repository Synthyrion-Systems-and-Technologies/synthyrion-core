// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! BYROOT-1 unit 2: a tree whose scalars live in the root table's sidecar record (`AddressSpace::attach` / `commit`) is the SAME machine as the stored space it replaces.
//!
//! The ORACLE is `AddressSpace<ChargedTables<VecMem>>` kept as an object (the shape `Spaces.by_root` held). The SUBJECT is a space rebuilt from the record before EVERY operation over one shared memory, used, and
//! committed after it (nothing is kept between operations). A long random sequence (map, map_large, unmap, unmap_large, inject a fault, scrub, heal, range occupancy) is applied to both; every result, the translation,
//! the poison and suspect flags, the table list and the integrity counters are compared. READERS (`translate`, `range_occupancy`) run on the subject through `attach_ro`, which cannot write: what they
//! observed comes back as a `ReadHealth`, applied at the next `&mut` attach, and the counters must still equal the oracle's.
//!
//! `plant_health_dropped` (a reader's delta is dropped by the caller) turns the counter comparison RED.
#![forbid(unsafe_code)]

use synthyrion_kheal::Target;
use synthyrion_vmm::bigpage::PageSize;
use synthyrion_vmm_host::{LentMem, LentRo, VecMem};
use synthyrion_vmm::{AddressSpace, ChargedTables, ReadHealth, TableBackend, TableMem, PRESENT, USER, WRITABLE};
use std::cell::Cell;

const ROOT: u64 = 0x1_0000;
const RW: u64 = PRESENT | WRITABLE | USER;
const M2: u64 = 2 << 20;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

type Oracle = AddressSpace<ChargedTables<VecMem>>;
type View<'a> = AddressSpace<TableBackend<LentMem<'a>>>;
type ViewRo<'a> = AddressSpace<TableBackend<LentRo<'a>>>;

fn oracle() -> Oracle {
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 600);
    match AddressSpace::new_in(ROOT, ChargedTables::new(mem)) {
        Ok(s) => s,
        Err(_) => panic!("the root frame is provided"),
    }
}

fn va_of(r: &mut Rng, size: PageSize) -> u64 {
    let (i4, i3, i2, i1) = (r.next() % 3, r.next() % 3, r.next() % 6, r.next() % 12);
    match size {
        PageSize::K4 => (i4 << 39) | (i3 << 30) | (i2 << 21) | (i1 << 12),
        PageSize::M2 => (i4 << 39) | (i3 << 30) | (i2 << 21),
        PageSize::G1 => (i4 << 39) | (i3 << 30),
    }
}

/// Attach (mutable), run `f`, commit: the whole life of the subject between two operations.
fn with_view<R>(mem: &mut VecMem, pending: &mut ReadHealth, f: impl FnOnce(&mut View<'_>) -> R) -> R {
    let mut v = View::attach(ROOT, LentMem(Some(mem)));
    assert!(v.record_trusted(), "the record read back is trusted");
    v.apply_health(core::mem::take(pending));
    let r = f(&mut v);
    assert!(v.commit(), "the commit writes back");
    r
}

#[test]
fn a_space_rebuilt_from_its_record_before_every_operation_equals_the_stored_space() {
    let mut h = oracle();
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 600);
    let mut pending = ReadHealth::NONE;
    {
        let mut v = View::attach_new(ROOT, LentMem(Some(&mut mem)));
        assert!(v.commit());
    }
    let mut r = Rng(0x0123_4567_89ab_cdef);
    let (mut maps_ok, mut large_ok, mut faults, mut repaired, mut reads, mut observed) = (0u32, 0u32, 0u32, 0u64, 0u32, 0u32);
    const STEPS: u32 = 12000;
    for step in 0..STEPS {
        let op = r.next() % 12;
        let pa = (r.next() % 0x4000) << 12;
        match op {
            0..=3 => {
                let va = va_of(&mut r, PageSize::K4);
                let a = h.map(va, pa, RW);
                let b = with_view(&mut mem, &mut pending, |v| v.map(va, pa, RW));
                assert_eq!(a, b, "map at step {step}");
                maps_ok += u32::from(a.is_ok());
            }
            4 => {
                let va = va_of(&mut r, PageSize::M2);
                let pa = (r.next() % 64) * M2;
                let a = h.map_large(va, pa, RW, PageSize::M2);
                let b = with_view(&mut mem, &mut pending, |v| v.map_large(va, pa, RW, PageSize::M2));
                assert_eq!(a, b, "map_large 2M at step {step}");
                large_ok += u32::from(a.is_ok());
            }
            5 => {
                let va = va_of(&mut r, PageSize::G1);
                let pa = (r.next() % 4) << 30;
                let a = h.map_large(va, pa, RW, PageSize::G1);
                let b = with_view(&mut mem, &mut pending, |v| v.map_large(va, pa, RW, PageSize::G1));
                assert_eq!(a, b, "map_large 1G at step {step}");
            }
            6 => {
                let va = va_of(&mut r, PageSize::K4);
                let a = h.unmap(va);
                let b = with_view(&mut mem, &mut pending, |v| v.unmap(va));
                assert_eq!(a, b, "unmap at step {step}");
            }
            7 => {
                let va = va_of(&mut r, PageSize::M2);
                let a = h.unmap_large(va, PageSize::M2);
                let b = with_view(&mut mem, &mut pending, |v| v.unmap_large(va, PageSize::M2));
                assert_eq!(a, b, "unmap_large at step {step}");
            }
            8 => {
                let frames = h.table_frames();
                let vf = with_view(&mut mem, &mut pending, |v| v.table_frames());
                assert_eq!(frames, vf, "the table lists at step {step}");
                let k = (r.next() as usize) % frames.len();
                let t = match r.next() % 4 {
                    0 => Target::Word((r.next() % 512) as usize),
                    1 => Target::Sum((r.next() % 512) as usize),
                    2 => Target::Parity,
                    _ => Target::ParitySum,
                };
                let bit = (r.next() % 64) as u32;
                let a = h.inject(frames[k], t, bit);
                let b = with_view(&mut mem, &mut pending, |v| v.inject(frames[k], t, bit));
                assert_eq!(a, b, "inject at step {step}");
                faults += u32::from(a);
            }
            9 => {
                let n = (r.next() % 700) as usize;
                let from = (r.next() % 3000) as usize;
                let a = h.scrub(from, n).stats;
                let b = with_view(&mut mem, &mut pending, |v| v.scrub(from, n).stats);
                assert_eq!(a, b, "scrub at step {step}");
            }
            10 => {
                let a = h.heal();
                let b = with_view(&mut mem, &mut pending, |v| v.heal());
                assert_eq!(a, b, "heal at step {step}");
                repaired += a.repaired;
            }
            _ => {
                // a READER: the oracle's `&self` method, and the subject's through a view that cannot write
                let va = va_of(&mut r, PageSize::M2);
                let sz = [PageSize::K4, PageSize::M2][(r.next() % 2) as usize];
                let a = h.range_occupancy(va, sz);
                let (b, hl) = {
                    let v = ViewRo::attach_ro(ROOT, LentRo(Some(&mem)));
                    let res = v.range_occupancy(va, sz);
                    (res, v.health())
                };
                assert_eq!(a, b, "occupancy at step {step}");
                observed += u32::from(!hl.is_none());
                pending = pending.merge(hl);
                reads += 1;
            }
        }
        let probe = va_of(&mut r, PageSize::K4) + (r.next() & 0xFFF);
        let a = h.translate(probe);
        let (b, hl) = {
            let v = ViewRo::attach_ro(ROOT, LentRo(Some(&mem)));
            (v.translate(probe), v.health())
        };
        assert_eq!(a, b, "translate at step {step}");
        observed += u32::from(!hl.is_none());
        pending = pending.merge(hl);
        if step % 50 == 0 {
            // the counters, after the readers' observations are applied by a &mut caller
            let (poisoned, suspect, ig, tf) = with_view(&mut mem, &mut pending, |v| (v.is_poisoned(), v.needs_heal(), v.integrity(), v.table_frames()));
            assert_eq!((h.is_poisoned(), h.needs_heal()), (poisoned, suspect), "poison / suspect at step {step}");
            assert_eq!((h.integrity().read_faults, h.integrity().repaired, h.integrity().contained), (ig.read_faults, ig.repaired, ig.contained), "integrity at step {step}");
            assert_eq!(h.table_frames(), tf, "the table list at step {step}");
        }
    }
    // the sequence was not vacuous: it mapped, mapped large, injected faults, repaired, read, and a reader observed a fault that a later &mut caller applied
    assert!(maps_ok > 100 && large_ok > 20 && faults > 100 && repaired > 10 && reads > 100 && observed > 5, "maps {maps_ok}, large {large_ok}, faults {faults}, repaired {repaired}, reads {reads}, observed {observed}");
    eprintln!("treeview differential: {STEPS} steps, {maps_ok} maps, {large_ok} large maps, {faults} injected faults, {repaired} repaired, {reads} occupancy reads, {observed} reads that observed a fault");
}

#[test]
fn a_view_over_a_blank_or_damaged_record_is_contained_never_trusted() {
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 8);
    // a root the memory does not hold: poisoned, nothing committed
    let mut absent = View::attach(0x9_9000, LentMem(Some(&mut mem)));
    assert!(!absent.is_poisoned() && !absent.record_trusted() && !absent.commit(), "a root the memory does not hold is INERT: refused, not poisoned, nothing written");
    {
        let mut v = View::attach_new(ROOT, LentMem(Some(&mut mem)));
        assert_eq!(v.map(0x1000, 0x7000, RW), Ok(()));
        assert!(v.commit());
    }
    // both copies of one field bad: the view attaches POISONED, refuses every write and commits nothing
    {
        let sd = mem.sidecar_mut(ROOT).expect("sidecar");
        assert!(synthyrion_vmm::treerec::corrupt(sd, 2 * synthyrion_vmm::treerec::NEXT_FRAME, 3));
        assert!(synthyrion_vmm::treerec::corrupt(sd, synthyrion_vmm::treerec::COPY_U32S + 2 * synthyrion_vmm::treerec::NEXT_FRAME, 17));
    }
    let mut bad = View::attach(ROOT, LentMem(Some(&mut mem)));
    assert!(bad.is_poisoned() && !bad.record_trusted());
    assert!(!bad.commit(), "a record that cannot be trusted is never written back");
}

#[test]
fn a_reader_view_cannot_write_the_memory() {
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 8);
    {
        let mut v = View::attach_new(ROOT, LentMem(Some(&mut mem)));
        assert_eq!(v.map(0x1000, 0x7000, RW), Ok(()));
        assert!(v.commit());
    }
    let before: Vec<u32> = mem.sidecar_mut(ROOT).expect("sidecar").to_vec();
    let words: Vec<u64> = mem.words_mut(ROOT).expect("words").to_vec();
    // damage one record copy: a reader answers from the good copy and must NOT heal it
    {
        let sd = mem.sidecar_mut(ROOT).expect("sidecar");
        assert!(synthyrion_vmm::treerec::corrupt(sd, 2 * synthyrion_vmm::treerec::NEXT_FRAME, 5));
    }
    let damaged: Vec<u32> = mem.sidecar_mut(ROOT).expect("sidecar").to_vec();
    assert_ne!(before, damaged);
    {
        let v = ViewRo::attach_ro(ROOT, LentRo(Some(&mem)));
        assert!(v.record_trusted());
        assert_eq!(v.translate(0x1000).map(|x| x.0), Some(0x7000));
    }
    assert_eq!(mem.sidecar_mut(ROOT).expect("sidecar").to_vec(), damaged, "a reader view healed (wrote) the sidecar");
    assert_eq!(mem.words_mut(ROOT).expect("words").to_vec(), words, "a reader view wrote a table word");
    // a mutable attach heals it
    {
        let v = View::attach(ROOT, LentMem(Some(&mut mem)));
        assert!(v.record_trusted());
    }
    assert_eq!(mem.sidecar_mut(ROOT).expect("sidecar").to_vec(), before, "attach heals a bad copy from the good one");
}

/// **Two trees on ONE memory cannot reach each other's table frames** (BYROOT-UNIT3-SHAPE-1 condition (b), at the table store): a view of tree A asked for a table frame of tree B reads nothing and writes
/// nothing, and B is exactly as it was. `plant_tree_owner_unchecked` (the owner of a table frame is not checked) turns it RED.
#[test]
fn a_view_of_one_tree_cannot_reach_a_table_frame_of_another_on_one_memory() {
    const ROOT2: u64 = 0x9_0000;
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 8);
    mem.provide_run(ROOT2, 8);
    for (root, va, pa) in [(ROOT, 0x1000u64, 0x7000u64), (ROOT2, 0x2000, 0x8000)] {
        let mut v = View::attach_new(root, LentMem(Some(&mut mem)));
        assert_eq!(v.map(va, pa, RW), Ok(()));
        assert!(v.commit());
    }
    let b_frames = View::attach(ROOT2, LentMem(Some(&mut mem))).table_frames();
    assert!(!b_frames.is_empty());
    let b_words: Vec<Vec<u64>> = b_frames.iter().map(|f| mem.words_mut(*f).expect("B's frame").to_vec()).collect();
    let mut a = View::attach(ROOT, LentMem(Some(&mut mem)));
    for f in &b_frames {
        assert_eq!(a.hardware_word(*f, 0), None, "A's view read a table word of B");
        assert!(a.table_present_entries(*f).is_empty(), "A's view listed B's entries");
        assert!(!a.holds_table_frame(*f), "A's view claims B's table frame");
        assert!(!a.inject(*f, Target::Word(0), 5), "A's view wrote a table word of B");
        assert!(!a.set_hardware_entry(*f, 3, 0xDEAD_B000 | PRESENT), "A's view wrote an entry of B");
    }
    assert!(!a.table_frames().iter().any(|f| b_frames.contains(f)), "B's frame is on A's table chain");
    assert!(a.commit());
    drop(a);
    for (f, w) in b_frames.iter().zip(b_words.iter()) {
        assert_eq!(mem.words_mut(*f).expect("B's frame").to_vec(), *w, "B's table frame changed under A's view");
    }
    // and B still translates its own page
    let b = View::attach(ROOT2, LentMem(Some(&mut mem)));
    assert_eq!(b.translate(0x2000).map(|x| x.0), Some(0x8000));
}

/// A memory that counts how many times a frame is asked for (reading and writing), over a shared `VecMem`.
struct CountingMem<'a> {
    inner: &'a mut VecMem,
    asked: &'a Cell<u64>,
}

impl TableMem for CountingMem<'_> {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        self.asked.set(self.asked.get() + 1);
        self.inner.tables(base)
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        self.asked.set(self.asked.get() + 1);
        self.inner.tables_mut(base)
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        TableMem::provide(&mut *self.inner, table, sidecar)
    }
    fn clone_box(&self) -> Box<dyn TableMem> {
        Box::new(synthyrion_vmm::NoMem)
    }
    fn frames(&self) -> usize {
        self.inner.frames()
    }
}

impl Default for CountingMem<'_> {
    fn default() -> Self {
        panic!("a CountingMem is built over a memory")
    }
}

/// **BYROOT-UNIT3-SHAPE-1 condition (a): building the view is O(1).** `attach` asks the memory for exactly ONE frame (the root table's sidecar: no chain is walked, no map is rebuilt) and `commit` for exactly ONE,
/// whatever the tree holds. Measured on a tree of one table and on trees of 40 and 200 tables: the same count, every time. (The record's 16 fields are 16 verified reads of that one frame: a counted loop, no
/// loop depends on a value read from memory.)
#[test]
fn building_and_committing_a_view_asks_for_one_frame_whatever_the_tree_holds() {
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 600);
    {
        let mut v = View::attach_new(ROOT, LentMem(Some(&mut mem)));
        assert!(v.commit());
    }
    let mut seen = Vec::new();
    for round in 0..3u64 {
        // grow the tree: round 0 adds nothing (one table), round 1 maps across 40 distinct tables' worth of address space, round 2 across 200
        let want_tables = [0usize, 40, 200][round as usize];
        let mut v = View::attach(ROOT, LentMem(Some(&mut mem)));
        let mut made = 0usize;
        let mut va = 0u64;
        while made < want_tables && va < (1 << 47) {
            if v.map(va, 0x7000, RW).is_ok() {
                made += 1;
            }
            va += 1 << 30; // one PD per gigabyte: a new directory (and table) each time
        }
        assert!(v.commit());
        drop(v);
        let tables = View::attach(ROOT, LentMem(Some(&mut mem))).table_frames().len();
        let asked = Cell::new(0u64);
        let at = AddressSpace::<TableBackend<CountingMem<'_>>>::attach(ROOT, CountingMem { inner: &mut mem, asked: &asked });
        let build = asked.get();
        asked.set(0);
        let mut at = at;
        let _ = at.commit();
        let commit = asked.get();
        seen.push((tables, build, commit));
    }
    assert!(seen[0].0 < seen[1].0 && seen[1].0 < seen[2].0, "the tree grew between the rounds: {seen:?}");
    assert!(seen.iter().all(|s| s.1 == seen[0].1 && s.2 == seen[0].2), "the number of frames the memory is asked for must not depend on the tree: {seen:?}");
    assert_eq!(seen[0].1, 1, "attach asks the memory for exactly one frame");
    assert!(seen[0].2 <= 1, "an unchanged commit asks for at most one frame (it writes nothing)");
}

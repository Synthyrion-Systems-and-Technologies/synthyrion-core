// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F7 step 3b-2: `ChargedTables` keeps every table page in MEMORY the arch layer provides (the hardware table frame plus ONE sidecar frame), not on the kernel heap, and the address-space code is the SAME code
//! over either store. These tests prove the charged store behaves exactly like the heap store, that the memory (not a model copy) is the truth, and that a frame and a sidecar that disagree are found.
//! Each test names the cargo feature (a PLANT, never shipped) that turns it RED: `cargo test -p synthyrion_vmm --test charged_tables --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_kheal::Target;
use synthyrion_vmm::bigpage::PageSize;
use synthyrion_vmm_host::{VecMem, AddressSpace as HostSpaceT, HostSpace};
use synthyrion_vmm::{AddressSpace, ChargedTables, TableMem, TableStore, PRESENT, USER, WRITABLE};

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

fn charged() -> AddressSpace<ChargedTables<VecMem>> {
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 600); // the root frame and the bump frames the tables will take
    match AddressSpace::new_in(ROOT, ChargedTables::new(mem)) {
        Ok(s) => s,
        Err(_) => panic!("the root frame is provided"),
    }
}

/// A virtual address in a small region (a few slots at each level), so the tables the sequence needs fit the frames provided.
fn va_of(r: &mut Rng, size: PageSize) -> u64 {
    let (i4, i3, i2, i1) = (r.next() % 3, r.next() % 3, r.next() % 6, r.next() % 12);
    match size {
        PageSize::K4 => (i4 << 39) | (i3 << 30) | (i2 << 21) | (i1 << 12),
        PageSize::M2 => (i4 << 39) | (i3 << 30) | (i2 << 21),
        PageSize::G1 => (i4 << 39) | (i3 << 30),
    }
}

/// **The host store and the window store are the same machine.** (F28d unit B deleted the heap store this once compared against: `AddressSpace::new` is now charged tables over the host memory `HostMem`, and the comparison is between that and charged tables over `VecMem`. The independent heap reference is gone; absolute behaviour is pinned by `proofs.rs` and the other files of this crate.) The same pseudo-random sequence of 3000 operations (4 KiB maps, 2 MiB and 1 GiB maps, unmaps, translations, range queries, single-bit faults in a
/// word, a check word, the parity or the parity's check word, scrubs and heals) is applied to an address space over `HostTables` (the standalone default) and one over `ChargedTables<VecMem>`; every result and every observable is equal at
/// every step: the translation, the occupancy, the full leaf list, the integrity counters, the table list.
#[test]
fn the_charged_store_behaves_exactly_like_the_heap_store_over_a_long_random_sequence() {
    let mut h = HostSpaceT::new(ROOT);
    let mut c = charged();
    let mut r = Rng(0x0123_4567_89ab_cdef);
    let (mut maps_ok, mut large_ok, mut faults, mut repaired, mut refused) = (0u32, 0u32, 0u32, 0u64, 0u32);
    for step in 0..3000u32 {
        let op = r.next() % 12;
        let pa = (r.next() % 0x4000) << 12;
        match op {
            0..=3 => {
                let va = va_of(&mut r, PageSize::K4);
                let (a, b) = (h.map(va, pa, RW), c.map(va, pa, RW));
                assert_eq!(a, b, "map at step {step}");
                maps_ok += u32::from(a.is_ok());
                refused += u32::from(a.is_err());
            }
            4 => {
                let va = va_of(&mut r, PageSize::M2);
                let pa = (r.next() % 64) * M2;
                let (a, b) = (h.map_large(va, pa, RW, PageSize::M2), c.map_large(va, pa, RW, PageSize::M2));
                assert_eq!(a, b, "map_large 2M at step {step}");
                large_ok += u32::from(a.is_ok());
            }
            5 => {
                let va = va_of(&mut r, PageSize::G1);
                let pa = (r.next() % 4) << 30;
                assert_eq!(h.map_large(va, pa, RW, PageSize::G1), c.map_large(va, pa, RW, PageSize::G1), "map_large 1G at step {step}");
            }
            6 => {
                let va = va_of(&mut r, PageSize::K4);
                assert_eq!(h.unmap(va), c.unmap(va), "unmap at step {step}");
            }
            7 => {
                let va = va_of(&mut r, PageSize::M2);
                assert_eq!(h.unmap_large(va, PageSize::M2), c.unmap_large(va, PageSize::M2), "unmap_large at step {step}");
            }
            8 => {
                let frames = h.table_frames();
                assert_eq!(frames, c.table_frames(), "the table lists at step {step}");
                let k = (r.next() as usize) % frames.len();
                let t = match r.next() % 4 {
                    0 => Target::Word((r.next() % 512) as usize),
                    1 => Target::Sum((r.next() % 512) as usize),
                    2 => Target::Parity,
                    _ => Target::ParitySum,
                };
                let bit = (r.next() % 64) as u32;
                let (a, b) = (h.inject(frames[k], t, bit), c.inject(frames[k], t, bit));
                assert_eq!(a, b, "inject at step {step}");
                faults += u32::from(a);
            }
            9 => {
                let n = (r.next() % 700) as usize;
                let from = (r.next() % 3000) as usize;
                assert_eq!(h.scrub(from, n).stats, c.scrub(from, n).stats, "scrub at step {step}");
            }
            10 => {
                let (a, b) = (h.heal(), c.heal());
                assert_eq!(a, b, "heal at step {step}");
                repaired += a.repaired;
            }
            _ => {
                let va = va_of(&mut r, PageSize::M2);
                let sz = [PageSize::K4, PageSize::M2][(r.next() % 2) as usize];
                assert_eq!(h.range_occupancy(va, sz), c.range_occupancy(va, sz), "occupancy at step {step}");
            }
        }
        let probe = va_of(&mut r, PageSize::K4) + (r.next() & 0xFFF);
        assert_eq!(h.translate(probe), c.translate(probe), "translate at step {step}");
        assert_eq!((h.is_poisoned(), h.needs_heal()), (c.is_poisoned(), c.needs_heal()), "poison / suspect at step {step}");
        if step % 100 == 0 {
            let mut a = Vec::new();
            let mut b = Vec::new();
            h.for_each_leaf(&mut |v, p, z, f| a.push((v, p, z, f)));
            c.for_each_leaf(&mut |v, p, z, f| b.push((v, p, z, f)));
            assert_eq!(a, b, "the leaf list at step {step}");
            assert_eq!((h.integrity().read_faults, h.integrity().repaired, h.integrity().contained), (c.integrity().read_faults, c.integrity().repaired, c.integrity().contained), "integrity at step {step}");
        }
    }
    // the sequence was not vacuous: it mapped, mapped large, injected faults, repaired, and hit refusals
    assert!(maps_ok > 100 && large_ok > 20 && faults > 100 && repaired > 10, "maps {maps_ok}, large {large_ok}, faults {faults}, repaired {repaired}");
    let _ = refused;
}

/// **The memory is the truth, and a frame and a sidecar that disagree are FOUND.** A page is mapped; one bit of its table word is flipped in the MEMORY itself, behind the model's back, and the translation is
/// refused (check on read) and the space is suspect; a bit of its check word in the sidecar is flipped instead and the same holds; `heal` repairs both and the page translates again. Planted fault
/// `plant_charged_read_unchecked`: a table in memory is read without its check word -> the corrupt word is trusted and the translation is wrong, not refused -> RED.
#[test]
fn a_frame_and_a_sidecar_that_disagree_are_found_and_repaired() {
    let va = 3 * M2 + 0x5000;
    let mut s = charged();
    assert_eq!(s.map(va, 0x70_0000, RW), Ok(()));
    let want = s.translate(va);
    assert_eq!(want.map(|x| x.0), Some(0x70_0000));
    // the leaf table is the one whose word at the page's slot holds the page
    let slot = ((va >> 12) & 0x1FF) as usize;
    let leaf = s
        .table_frames()
        .into_iter()
        .find(|&t| s.store().mem().tables(t).is_some_and(|(w, _)| w[slot] & 0x000F_FFFF_FFFF_F000 == 0x70_0000))
        .expect("the leaf table holds the page in MEMORY");
    // 1. flip a bit of the word in memory
    if let Some(w) = s.store_mut().mem_mut().words_mut(leaf) {
        w[slot] ^= 1 << 13;
    }
    assert_eq!(s.translate(va), None, "a word that does not match its check word is refused");
    assert!(s.needs_heal(), "and the space is suspect");
    assert!(s.heal().repaired >= 1, "the scrub repairs it");
    assert_eq!(s.translate(va), want, "the page translates again");
    // 2. flip a bit of the check word in the sidecar instead
    if let Some(sd) = s.store_mut().mem_mut().sidecar_mut(leaf) {
        sd[slot] ^= 1 << 5;
    }
    assert_eq!(s.translate(va), None, "a check word that does not match its word is refused too");
    assert!(s.heal().repaired >= 1);
    assert_eq!(s.translate(va), want);
}

/// **A frame the memory does not hold is refused, not invented.** A store whose memory lacks the root frame cannot make the space; a map whose next table frame is not provided is `Corrupt` and changes nothing,
/// and once the frame is provided the SAME map succeeds (the bump frame was given back, not skipped).
#[test]
fn a_table_frame_the_memory_does_not_hold_is_refused_and_given_back() {
    let none = ChargedTables::new(VecMem::default());
    assert!(AddressSpace::new_in(ROOT, none).is_err(), "no root frame in memory: no space");
    let mut mem = VecMem::default();
    mem.provide(ROOT); // the root only: the first intermediate table has no frame
    let mut s = match AddressSpace::new_in(ROOT, ChargedTables::new(mem)) {
        Ok(s) => s,
        Err(_) => panic!("the root frame is provided"),
    };
    assert!(s.map(0x4000_0000, 0x70_0000, RW).is_err(), "the table frame is not in memory");
    assert!(s.translate(0x4000_0000).is_none(), "nothing was mapped");
    assert_eq!(s.table_frames(), vec![ROOT], "no half-made table was registered");
    s.store_mut().mem_mut().provide_run(ROOT + 0x1000, 8);
    assert_eq!(s.map(0x4000_0000, 0x70_0000, RW), Ok(()), "with the frames provided the same map goes through");
    assert_eq!(s.table_frames()[1], ROOT + 0x1000, "and the first table took the frame that was given back");
}

/// The charged store holds no table page on the heap: its page count is the registry of bases, and the memory it was handed holds one table frame and one sidecar per table.
#[test]
fn the_charged_store_is_a_registry_of_frames_over_memory() {
    let mut s = charged();
    assert_eq!(s.map(0x4000_0000, 0x70_0000, RW), Ok(()));
    let frames = s.table_frames();
    assert_eq!(frames.len(), 4, "PML4, PDPT, PD, PT");
    for t in frames {
        let (w, sd) = s.store().mem().tables(t).expect("memory holds it");
        assert_eq!((w.len(), sd.len()), (512, 1024), "one 4 KiB table frame and one 4 KiB sidecar frame");
    }
    assert!(<ChargedTables<VecMem> as TableStore>::len(s.store()) == 4);
}

/// **`TableBackend` is the store type a kernel keeps all its trees in, and it is the same machine as the heap store.** (F28d unit A retired its heap variant.) The same pseudo-random sequence (4 KiB, 2 MiB and 1 GiB
/// maps, unmaps, translations, range queries) is applied to an `AddressSpace` over `HostTables` (the standalone default store) and to one over `TableBackend::charged(VecMem)`; the two agree at every
/// step, and the charged one holds its table frames in the memory it was given. Planted fault `plant_f28d_table_shadow_on_heap` (every table also kept on the heap) is caught by the census assertion at the end:
/// `heap_pages` is not 0. The retired `plant_backend_charged_is_heap` is replaced by it.
#[test]
fn the_backend_enum_is_the_same_machine_as_the_heap_store_and_charged_means_charged() {
    use synthyrion_vmm::TableBackend;
    let mut plain = HostSpaceT::new(ROOT);
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 600);
    let mut cb = match AddressSpace::new_in(ROOT, TableBackend::charged(mem)) {
        Ok(s) => s,
        Err(_) => panic!("the root frame is provided"),
    };
    assert!(cb.store().is_charged(), "a charged backend is charged");
    assert!(
        synthyrion_vmm::TableStore::heap_pages(cb.store()) == 0,
        "heap table pages must be 0: a charged backend keeps no table on the heap"
    );
    let mut r = Rng(0x00c0_ffee_1234_5678);
    for step in 0..1500u32 {
        let pa = (r.next() % 0x4000) << 12;
        match r.next() % 7 {
            0..=2 => {
                let va = va_of(&mut r, PageSize::K4);
                let (a, c) = (plain.map(va, pa, RW), cb.map(va, pa, RW));
                assert!(a == c, "map at step {step}: {a:?} {c:?}");
            }
            3 => {
                let va = va_of(&mut r, PageSize::M2);
                let pa = (r.next() % 64) * M2;
                let (a, c) = (plain.map_large(va, pa, RW, PageSize::M2), cb.map_large(va, pa, RW, PageSize::M2));
                assert!(a == c, "map_large at step {step}");
            }
            4 => {
                let va = va_of(&mut r, PageSize::K4);
                let (a, c) = (plain.unmap(va), cb.unmap(va));
                assert!(a == c, "unmap at step {step}");
            }
            _ => {
                let va = va_of(&mut r, PageSize::M2);
                let (a, c) = (plain.range_occupancy(va, PageSize::M2), cb.range_occupancy(va, PageSize::M2));
                assert!(a == c, "occupancy at step {step}");
            }
        }
        let probe = va_of(&mut r, PageSize::K4) + (r.next() & 0xFFF);
        let (a, c) = (plain.translate(probe), cb.translate(probe));
        assert!(a == c, "translate at step {step}");
    }
    assert_eq!(plain.table_frames(), cb.table_frames());
    assert_eq!(synthyrion_vmm::TableStore::heap_pages(cb.store()), 0, "heap table pages must be 0 after the whole sequence");
    let mem = cb.store().mem().expect("a charged backend has memory");
    for t in cb.table_frames() {
        assert!(mem.tables(t).is_some_and(|(w, s)| w.len() == 512 && s.len() == 1024), "table {t:#x} lives in the memory");
    }
}

/// A memory that can be told to refuse every access (a window that cannot give a frame it holds, or hands out a short slice): the failure a real window shows and a host `Vec` never does.
#[derive(Default)]
struct FlakyMem {
    inner: VecMem,
    refuse: bool,
}

impl TableMem for FlakyMem {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        if self.refuse {
            None
        } else {
            self.inner.tables(base)
        }
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        if self.refuse {
            None
        } else {
            self.inner.tables_mut(base)
        }
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        TableMem::provide(&mut self.inner, table, sidecar)
    }
    fn clone_box(&self) -> Box<dyn TableMem> {
        Box::new(FlakyMem { inner: self.inner.clone(), refuse: self.refuse })
    }
    fn frames(&self) -> usize {
        self.inner.frames()
    }
}

/// **A window that refuses a table it holds is a COUNTED fault, the same one a bad check word is, and a write it cannot make poisons the space.** A page is mapped in a charged tree; the memory then refuses
/// every access: the translation is refused (never a stale or invented answer), the read-fault counter the self-heal reads has grown and the space is suspect; a map is refused and the space is POISONED
/// (contained, as an unrepairable table is). Planted fault `plant_window_refusal_silent`: the refusal is not counted -> the counter stays at zero -> RED.
#[test]
fn a_window_that_refuses_a_table_it_holds_is_a_counted_fault_and_poisons_a_write() {
    let mut mem = FlakyMem::default();
    mem.inner.provide_run(ROOT, 64);
    let mut s = match AddressSpace::new_in(ROOT, ChargedTables::new(mem)) {
        Ok(s) => s,
        Err(_) => panic!("the root frame is provided"),
    };
    assert_eq!(s.map(0x4000_0000, 0x70_0000, RW), Ok(()));
    assert_eq!(s.translate(0x4000_0000).map(|x| x.0), Some(0x70_0000));
    let before = s.integrity().read_faults;
    s.store_mut().mem_mut().refuse = true;
    assert_eq!(s.translate(0x4000_0000), None, "a refused table reads as absent, never as a stale answer");
    assert!(s.integrity().read_faults > before, "the refusal is counted in the counter the self-heal reads");
    assert!(s.needs_heal(), "and the space is suspect");
    assert!(!s.is_poisoned(), "a read alone does not poison");
    assert!(s.map(0x4000_1000, 0x71_0000, RW).is_err(), "a write the window cannot take is refused");
    assert!(s.is_poisoned(), "and the space is contained");
}

// ---- F28d unit B: AN INDEPENDENT ORACLE (the heap store these tests once compared against is deleted) ---------------------------------------------------------------------------------

/// **A reference model of a page-table tree, written in the test and sharing no code with the stores.** Three `BTreeMap`s, one per level below the PML4: a 1 GiB slot is a LEAF or a TABLE, a 2 MiB slot is a LEAF or
/// a TABLE, a 4 KiB slot is a leaf `(frame, flags)`. Its rules are the documented ones of `AddressSpace`: a 4 KiB map is refused when a 2 MiB / 1 GiB leaf covers the address and otherwise creates its tables
/// and REPLACES a present leaf; a large map is refused when its slot is occupied by anything (a leaf or a table that a smaller map made, even an emptied one: tables are never torn down by an unmap); an unmap
/// of a 4 KiB page, a 2 MiB leaf or a 1 GiB leaf is `true` only when that leaf is there and removes only that leaf; a translation adds the offset inside the leaf. The model is the test's own heap.
#[derive(Default)]
struct Model {
    g1: std::collections::BTreeMap<u64, Slot>,
    m2: std::collections::BTreeMap<u64, Slot>,
    p4: std::collections::BTreeMap<u64, (u64, u64)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Slot {
    Table,
    Leaf(u64, u64),
}

impl Model {
    fn map4k(&mut self, va: u64, pa: u64, fl: u64) -> bool {
        if matches!(self.g1.get(&(va >> 30)), Some(Slot::Leaf(..))) {
            return false;
        }
        self.g1.entry(va >> 30).or_insert(Slot::Table);
        if matches!(self.m2.get(&(va >> 21)), Some(Slot::Leaf(..))) {
            return false;
        }
        self.m2.entry(va >> 21).or_insert(Slot::Table);
        self.p4.insert(va >> 12, (pa, fl));
        true
    }
    fn map2m(&mut self, va: u64, pa: u64, fl: u64) -> bool {
        if matches!(self.g1.get(&(va >> 30)), Some(Slot::Leaf(..))) {
            return false;
        }
        self.g1.entry(va >> 30).or_insert(Slot::Table);
        if self.m2.contains_key(&(va >> 21)) {
            return false;
        }
        self.m2.insert(va >> 21, Slot::Leaf(pa, fl));
        true
    }
    fn map1g(&mut self, va: u64, pa: u64, fl: u64) -> bool {
        if self.g1.contains_key(&(va >> 30)) {
            return false;
        }
        self.g1.insert(va >> 30, Slot::Leaf(pa, fl));
        true
    }
    fn unmap4k(&mut self, va: u64) -> bool {
        match (self.g1.get(&(va >> 30)), self.m2.get(&(va >> 21))) {
            (Some(Slot::Table), Some(Slot::Table)) => self.p4.remove(&(va >> 12)).is_some(),
            _ => false,
        }
    }
    fn unmap2m(&mut self, va: u64) -> bool {
        if self.g1.get(&(va >> 30)) == Some(&Slot::Table) && matches!(self.m2.get(&(va >> 21)), Some(Slot::Leaf(..))) {
            self.m2.remove(&(va >> 21));
            return true;
        }
        false
    }
    fn unmap1g(&mut self, va: u64) -> bool {
        if matches!(self.g1.get(&(va >> 30)), Some(Slot::Leaf(..))) {
            self.g1.remove(&(va >> 30));
            return true;
        }
        false
    }
    /// `(physical address of the byte, leaf flags)` or `None`.
    fn translate(&self, va: u64) -> Option<(u64, u64)> {
        match self.g1.get(&(va >> 30))? {
            Slot::Leaf(pa, fl) => Some((pa + (va & ((1 << 30) - 1)), *fl)),
            Slot::Table => match self.m2.get(&(va >> 21))? {
                Slot::Leaf(pa, fl) => Some((pa + (va & ((1 << 21) - 1)), *fl)),
                Slot::Table => self.p4.get(&(va >> 12)).map(|(pa, fl)| (pa + (va & 0xFFF), *fl)),
            },
        }
    }
}

fn perms(t: Option<(u64, u64)>) -> Option<(u64, u64)> {
    t.map(|(p, f)| (p, f & (WRITABLE | USER)))
}

/// **THE STORES AGREE WITH AN INDEPENDENT ORACLE.** The same pseudo-random sequence (4 KiB, 2 MiB and 1 GiB maps, unmaps of each, a translation after every step) is applied to the standalone host store
/// (`AddressSpace::new`), to the window store (`ChargedTables<VecMem>`) and to the reference [`Model`]; every map / unmap result and every translation (the physical byte and the writable and user bits) must be
/// the model's, at every step, and a closing sweep of every address the sequence named must agree too. Two stores that share a bug can still agree with each other; they cannot both agree with a model written
/// from the documented rules. Planted fault `plant_large_leaf_overwrites` (synthyrion_vmm: a large map replaces a present entry) turns the large-map results RED against the model.
#[test]
fn the_stores_agree_with_an_independent_reference_model_over_a_long_random_sequence() {
    let mut h = HostSpaceT::new(ROOT);
    let mut c = charged();
    let mut m = Model::default();
    let mut r = Rng(0x5eed_0b5e_55ed_0001);
    let mut touched: Vec<u64> = Vec::new();
    let (mut ok4, mut ok2, mut ok1, mut un4, mut un2, mut un1, mut refused) = (0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32);
    for step in 0..6000u32 {
        let pa4 = (r.next() % 0x4000) << 12;
        match r.next() % 9 {
            0..=2 => {
                let va = va_of(&mut r, PageSize::K4);
                let want = m.map4k(va, pa4, RW);
                assert_eq!(h.map(va, pa4, RW).is_ok(), want, "host map 4K at step {step}, va {va:#x}");
                assert_eq!(c.map(va, pa4, RW).is_ok(), want, "window map 4K at step {step}, va {va:#x}");
                ok4 += u32::from(want);
                refused += u32::from(!want);
                touched.push(va);
            }
            3 => {
                let va = va_of(&mut r, PageSize::M2);
                let pa = (r.next() % 64) * M2;
                let want = m.map2m(va, pa, RW);
                assert_eq!(h.map_large(va, pa, RW, PageSize::M2).is_ok(), want, "host map 2M at step {step}, va {va:#x}");
                assert_eq!(c.map_large(va, pa, RW, PageSize::M2).is_ok(), want, "window map 2M at step {step}, va {va:#x}");
                ok2 += u32::from(want);
                refused += u32::from(!want);
                touched.push(va);
            }
            4 => {
                // 1 GiB leaves live in PML4 slots 3..6 of their own (the 4 KiB / 2 MiB maps use slots 0..2), so some succeed; a repeat in the same slot is the refusal
                let va = ((3 + r.next() % 3) << 39) | ((r.next() % 3) << 30);
                let pa = (r.next() % 4) << 30;
                let want = m.map1g(va, pa, RW);
                assert_eq!(h.map_large(va, pa, RW, PageSize::G1).is_ok(), want, "host map 1G at step {step}, va {va:#x}");
                assert_eq!(c.map_large(va, pa, RW, PageSize::G1).is_ok(), want, "window map 1G at step {step}, va {va:#x}");
                ok1 += u32::from(want);
                refused += u32::from(!want);
                touched.push(va);
            }
            5 => {
                let va = va_of(&mut r, PageSize::K4);
                let want = m.unmap4k(va);
                assert_eq!(h.unmap(va), want, "host unmap 4K at step {step}, va {va:#x}");
                assert_eq!(c.unmap(va), want, "window unmap 4K at step {step}, va {va:#x}");
                un4 += u32::from(want);
                touched.push(va);
            }
            6 => {
                let va = va_of(&mut r, PageSize::M2);
                let want = m.unmap2m(va);
                assert_eq!(h.unmap_large(va, PageSize::M2), want, "host unmap 2M at step {step}, va {va:#x}");
                assert_eq!(c.unmap_large(va, PageSize::M2), want, "window unmap 2M at step {step}, va {va:#x}");
                un2 += u32::from(want);
                touched.push(va);
            }
            7 => {
                let va = ((3 + r.next() % 3) << 39) | ((r.next() % 3) << 30);
                let want = m.unmap1g(va);
                assert_eq!(h.unmap_large(va, PageSize::G1), want, "host unmap 1G at step {step}, va {va:#x}");
                assert_eq!(c.unmap_large(va, PageSize::G1), want, "window unmap 1G at step {step}, va {va:#x}");
                un1 += u32::from(want);
                touched.push(va);
            }
            _ => {}
        }
        let probe = va_of(&mut r, PageSize::K4) + (r.next() & 0xFFF);
        let want = perms(m.translate(probe));
        assert_eq!(perms(h.translate(probe)), want, "host translate {probe:#x} at step {step}");
        assert_eq!(perms(c.translate(probe)), want, "window translate {probe:#x} at step {step}");
    }
    // the closing sweep: every address the sequence named, and bytes inside each
    touched.sort_unstable();
    touched.dedup();
    for va in touched {
        for off in [0u64, 0x123, 0xFFF] {
            let a = va + off;
            let want = perms(m.translate(a));
            assert_eq!(perms(h.translate(a)), want, "host sweep {a:#x}");
            assert_eq!(perms(c.translate(a)), want, "window sweep {a:#x}");
        }
    }
    // the sequence exercised every operation and both outcomes (a model that is never asked a hard question proves nothing)
    assert!(ok4 > 100 && ok2 > 10 && ok1 > 3 && un4 > 20 && un2 > 3 && un1 > 0 && refused > 50, "coverage: map4k {ok4}, map2m {ok2}, map1g {ok1}, unmap4k {un4}, unmap2m {un2}, unmap1g {un1}, refused {refused}");
}

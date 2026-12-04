// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F7 step 3b-3b-1: the TRANSLATING store. A charged table frame is the HARDWARE table, so its entries hold REAL addresses, while the tree code works in MODEL addresses (the arena is laid out from a
//! base that is not where the memory really is). `ChargedTables::with_map` stores every entry through a model-to-real map and reads it back through the inverse: get, raw, scan and every write.
//! These tests prove it behaves exactly like the model view, that what lies in the frame IS the hardware format, and that the self-heal protects THAT word. Each test names the cargo feature (a PLANT,
//! never shipped) that turns it RED: `cargo test -p synthyrion_vmm --test translated_tables --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_kheal::Target;
use synthyrion_vmm::bigpage::PageSize;
use synthyrion_vmm_host::{VecMem, AddressSpace as HostSpaceT, HostSpace};
use synthyrion_vmm::{AddressSpace, TableBackend, TableMem, PRESENT, USER, WRITABLE};

const ROOT: u64 = 0x1000_0000; // a model address inside the arena below
const RW: u64 = PRESENT | WRITABLE | USER;
const ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;
/// The arena: model addresses [0x1000_0000, 0x1000_0000 + 64 MiB) are really at [0x4000_0000, +64 MiB): the real base is NOT the model base, and the offset is not zero.
const MODEL: u64 = 0x1000_0000;
const REAL: u64 = 0x4000_0000;
const LEN: u64 = 64 << 20;
const M2: u64 = 2 << 20;

fn map() -> Vec<(u64, u64, u64)> {
    vec![(MODEL, REAL, LEN)]
}

/// The expected hardware form of a model entry: a present entry whose address is in the arena moves to the real region; anything else is left alone.
fn hw(e: u64) -> u64 {
    if e & PRESENT == 0 {
        return e;
    }
    let a = e & ADDR_MASK;
    if a >= MODEL && a - MODEL < LEN {
        (e & !ADDR_MASK) | ((a - MODEL + REAL) & ADDR_MASK)
    } else {
        e
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn mapped() -> AddressSpace<TableBackend<VecMem>> {
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 300);
    match AddressSpace::new_in(ROOT, TableBackend::charged_mapped(mem, map())) {
        Ok(s) => s,
        Err(_) => panic!("the root frame is provided"),
    }
}

fn va_of(r: &mut Rng, size: PageSize) -> u64 {
    let (i4, i3, i2, i1) = (r.next() % 2, r.next() % 2, r.next() % 5, r.next() % 10);
    match size {
        PageSize::K4 => (i4 << 39) | (i3 << 30) | (i2 << 21) | (i1 << 12),
        _ => (i4 << 39) | (i3 << 30) | (i2 << 21),
    }
}

/// **The translated store IS the model view, and its frames ARE the hardware format.** The same pseudo-random sequence (4 KiB and 2 MiB maps, unmaps, translations, range queries) runs on a heap-table
/// space and on one whose tables are stored through the model-to-real map; the translations, the occupancies and the full leaf list are equal at every step, with leaf frames both inside and outside
/// the arena. After the sequence, EVERY present word of EVERY table frame in the memory equals the hardware form (`hw`) of the entry the model view holds at that slot, and no stored word points into the
/// model range. Planted faults: `plant_xlate_off_by_one` (every translated address lands one page too high) and `plant_xlate_raw_untranslated` (the raw read hands the tree code the stored word) turn the
/// differential RED; `plant_check_over_model_words` (the check word covers the model word while the frame holds the hardware word) turns it RED by making every entry read as corrupt.
#[test]
fn the_translated_store_is_the_model_view_and_its_frames_are_hardware_format() {
    let mut h = HostSpaceT::new(ROOT);
    let mut c = mapped();
    let mut r = Rng(0x7a11_5eed_0123_4567);
    let mut ok_maps = 0u32;
    for step in 0..2500u32 {
        // a leaf frame inside the arena (translated) most of the time, outside it (left alone) sometimes
        let pa = if r.next() % 4 == 0 { 0x8000_0000 + ((r.next() % 0x1000) << 12) } else { MODEL + ((r.next() % 0x4000) << 12) };
        match r.next() % 8 {
            0..=3 => {
                let va = va_of(&mut r, PageSize::K4);
                let (a, b) = (h.map(va, pa, RW), c.map(va, pa, RW));
                assert_eq!(a, b, "map at step {step}");
                ok_maps += u32::from(a.is_ok());
            }
            4 => {
                let va = va_of(&mut r, PageSize::M2);
                let pa = MODEL + (r.next() % 16) * M2;
                assert_eq!(h.map_large(va, pa, RW, PageSize::M2), c.map_large(va, pa, RW, PageSize::M2), "map_large at step {step}");
            }
            5 => {
                let va = va_of(&mut r, PageSize::K4);
                assert_eq!(h.unmap(va), c.unmap(va), "unmap at step {step}");
            }
            _ => {
                let va = va_of(&mut r, PageSize::M2);
                let sz = [PageSize::K4, PageSize::M2][(r.next() % 2) as usize];
                assert_eq!(h.range_occupancy(va, sz), c.range_occupancy(va, sz), "occupancy at step {step}");
            }
        }
        let probe = va_of(&mut r, PageSize::K4) + (r.next() & 0xFFF);
        assert_eq!(h.translate(probe), c.translate(probe), "translate at step {step}");
    }
    assert!(ok_maps > 150, "the sequence mapped {ok_maps} pages: not vacuous");
    let (mut a, mut b) = (Vec::new(), Vec::new());
    h.for_each_leaf(&mut |v, p, z, f| a.push((v, p, z, f)));
    c.for_each_leaf(&mut |v, p, z, f| b.push((v, p, z, f)));
    assert_eq!(a, b, "the leaf lists are equal");
    assert!(a.iter().any(|l| l.1 >= MODEL && l.1 < MODEL + LEN) && a.iter().any(|l| l.1 >= 0x8000_0000), "leaves inside AND outside the arena were exercised");
    // the frames hold the hardware format
    assert_eq!(h.table_frames(), c.table_frames());
    let mem = c.store().mem().expect("a charged backend has memory");
    let mut present = 0usize;
    for t in c.table_frames() {
        let model_entries = h.table_present_entries(t);
        let (words, _) = mem.tables(t).expect("memory holds the table");
        let stored: Vec<(usize, u64)> = words.iter().enumerate().filter(|(_, w)| **w & PRESENT != 0).map(|(i, w)| (i, *w)).collect();
        let want: Vec<(usize, u64)> = model_entries.iter().map(|&(i, e)| (i, hw(e))).collect();
        assert_eq!(stored, want, "table {t:#x}: the frame holds the hardware form of every entry the model view holds");
        for (_, w) in &stored {
            let a = w & ADDR_MASK;
            assert!(!(a >= MODEL && a < MODEL + LEN), "table {t:#x}: a stored word {w:#x} still points into the MODEL range");
        }
        present += stored.len();
    }
    assert!(present > 50, "{present} present words compared");
}

/// **The self-heal protects the word the CPU walks.** A page is mapped through the translated store; one bit of its HARDWARE word is flipped in the frame behind the model's back: the translation is refused
/// (the check word covers the stored word), the space is suspect, `heal` rebuilds exactly the hardware word that was there, and the page translates again to the same model address. Planted fault
/// `plant_check_over_model_words` (the check covers the model word, not the hardware one) -> RED.
#[test]
fn the_check_word_covers_the_hardware_word_and_the_self_heal_repairs_it() {
    let va = 3 * M2 + 0x5000;
    let pa = MODEL + 0x70_0000;
    let mut s = mapped();
    assert_eq!(s.map(va, pa, RW), Ok(()));
    assert_eq!(s.translate(va).map(|x| x.0), Some(pa), "the model view of the page");
    let slot = ((va >> 12) & 0x1FF) as usize;
    let leaf = s
        .table_frames()
        .into_iter()
        .find(|&t| s.store().mem().is_some_and(|m| m.tables(t).is_some_and(|(w, _)| w[slot] & ADDR_MASK == hw(pa | RW) & ADDR_MASK)))
        .expect("the leaf table holds the HARDWARE address of the page in its frame");
    let before = s.store().mem().and_then(|m| m.tables(leaf).map(|(w, _)| w[slot])).expect("the word");
    assert_eq!(before & ADDR_MASK, (pa - MODEL + REAL) & ADDR_MASK, "the frame holds the real address");
    // flip one bit of the hardware word, behind the model's back
    assert!(s.inject(leaf, Target::Word(slot), 13));
    assert_eq!(s.translate(va), None, "a hardware word that does not match its check word is refused");
    assert!(s.needs_heal());
    assert!(s.heal().repaired >= 1, "the scrub repairs it");
    let after = s.store().mem().and_then(|m| m.tables(leaf).map(|(w, _)| w[slot])).expect("the word");
    assert_eq!(after, before, "the repaired word is exactly the hardware word that was there");
    assert_eq!(s.translate(va).map(|x| x.0), Some(pa), "and the page translates again to the same model address");
}

/// An address outside every region is stored and read back unchanged, an entry that is not present is never translated, and a map with no region is the identity (the host model).
#[test]
fn an_address_in_no_region_and_a_missing_map_are_the_identity() {
    let mut s = mapped();
    assert_eq!(s.map(0x4000, 0xC000_0000, RW), Ok(()), "a leaf frame in no region");
    assert_eq!(s.translate(0x4000).map(|x| x.0), Some(0xC000_0000));
    let leaf = s.table_frames().into_iter().find(|&t| s.store().mem().is_some_and(|m| m.tables(t).is_some_and(|(w, _)| w[4] == (0xC000_0000 | RW)))).expect("stored unchanged");
    assert_eq!(leaf & !0xFFF, leaf);
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 20);
    let mut plain = match AddressSpace::new_in(ROOT, TableBackend::charged(mem)) {
        Ok(s) => s,
        Err(_) => panic!("root provided"),
    };
    assert_eq!(plain.map(0x4000, MODEL + 0x9000, RW), Ok(()));
    let t = plain.table_frames().into_iter().find(|&t| plain.store().mem().is_some_and(|m| m.tables(t).is_some_and(|(w, _)| w[4] & ADDR_MASK == MODEL + 0x9000))).expect("no map: the model address is stored as it is");
    assert!(t >= ROOT);
}

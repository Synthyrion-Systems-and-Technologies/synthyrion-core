// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F7 step 3a (MAPFRAME-NO-CAPS-1): `AddressSpace::range_occupancy` answers what one range holds in AT MOST 4 table levels plus one scan of 512 entries of ONE child table, however many
//! mappings the space has. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p synthyrion_vmm --test range_occupancy --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_vmm::bigpage::PageSize;
use synthyrion_vmm_host::{AddressSpace, HostSpace};
use synthyrion_vmm::{Occupancy, PRESENT, USER, WRITABLE};

const M2: u64 = 2 << 20;
const G1: u64 = 1 << 30;
const RW: u64 = PRESENT | WRITABLE | USER;

/// **A mapped page is found where the walk really goes, level by level.** A 4 KiB page, a 2 MiB leaf and a 1 GiB leaf each answer `Leaf` with their own base, physical base and size, for a query
/// at the page's own size AND for a smaller query inside a larger leaf; an unmapped range answers `Free`. Planted fault `plant_vmm_walk_skips_level`: the 4 KiB walk skips the PD -> PT step
/// and reads the slot in the PD itself -> the mapped page is reported `Free` -> RED.
#[test]
fn a_leaf_is_found_at_every_level_and_an_empty_range_is_free() {
    let mut s = AddressSpace::new(0x1_0000);
    assert_eq!(s.range_occupancy(8 * M2, PageSize::K4), Occupancy::Free, "an empty space holds nothing");
    assert_eq!(s.map(8 * M2 + 0x3000, 0x70_0000, RW), Ok(()));
    match s.range_occupancy(8 * M2 + 0x3000, PageSize::K4) {
        Occupancy::Leaf { va, pa, size, .. } => assert_eq!((va, pa, size), (8 * M2 + 0x3000, 0x70_0000, PageSize::K4)),
        o => panic!("the mapped 4 KiB page must be found, got {o:?}"),
    }
    assert_eq!(s.range_occupancy(8 * M2 + 0x4000, PageSize::K4), Occupancy::Free, "the next page is not mapped");
    assert_eq!(s.map_large(40 * M2, 64 * M2, RW, PageSize::M2), Ok(()));
    match s.range_occupancy(40 * M2 + 0x5000, PageSize::K4) {
        Occupancy::Leaf { va, pa, size, .. } => assert_eq!((va, pa, size), (40 * M2, 64 * M2, PageSize::M2), "a page inside a 2 MiB leaf meets that leaf"),
        o => panic!("{o:?}"),
    }
    assert_eq!(s.map_large(8 * G1, 4 * G1, RW, PageSize::G1), Ok(()));
    match s.range_occupancy(8 * G1 + 3 * M2, PageSize::M2) {
        Occupancy::Leaf { va, size, .. } => assert_eq!((va, size), (8 * G1, PageSize::G1), "a 2 MiB range inside a 1 GiB leaf meets that leaf"),
        o => panic!("{o:?}"),
    }
}

/// **A whole-entry range reports the child table it points at, with an exact count, and only THAT range's table.** A 2 MiB range with three 4 KiB pages in it is `Children(3)`; the 2 MiB range NEXT
/// to it, empty, is `Free` even though its neighbour is occupied; a 1 GiB range over it is `Children(1)` (one present PD entry). Unmapping the pages empties the table: `Free` again. Planted fault
/// `plant_vmm_range_reads_neighbour`: the 2 MiB query reads the NEXT slot -> the occupied range reads `Free` and the empty neighbour reads `Children` -> RED.
#[test]
fn a_whole_entry_range_counts_its_own_children_and_not_its_neighbours() {
    let mut s = AddressSpace::new(0x1_0000);
    let base = 16 * M2;
    for i in 0..3u64 {
        assert_eq!(s.map(base + i * 0x1000, 0x80_0000 + i * 0x1000, RW), Ok(()));
    }
    assert_eq!(s.range_occupancy(base, PageSize::M2), Occupancy::Children(3));
    assert_eq!(s.range_occupancy(base + M2, PageSize::M2), Occupancy::Free, "the neighbouring 2 MiB range is empty");
    assert_eq!(s.range_occupancy(base - M2, PageSize::M2), Occupancy::Free, "and so is the one before");
    assert_eq!(s.range_occupancy(base & !(G1 - 1), PageSize::G1), Occupancy::Children(1), "one present PD entry under the 1 GiB range");
    for i in 0..3u64 {
        assert!(s.unmap(base + i * 0x1000));
    }
    assert_eq!(s.range_occupancy(base, PageSize::M2), Occupancy::Free, "a child table with no present entry holds nothing");
}

/// **The cost does not depend on how many mappings exist.** A 4 KiB query reads at most 4 entries and a 2 MiB query at most 4 + 512, with the space empty AND with thousands of mappings elsewhere;
/// the number of reads is the same in both. There is no cap on the mapping count here: the space is filled well past 512 pages.
#[test]
fn the_query_costs_the_same_with_one_mapping_or_thousands() {
    let mut s = AddressSpace::new(0x1_0000);
    assert_eq!(s.map(4 * G1, 0x90_0000, RW), Ok(()));
    let cost = |s: &AddressSpace, va: u64, z: PageSize| {
        let before = s.table_reads();
        let _ = s.range_occupancy(va, z);
        s.table_reads() - before
    };
    let (k_few, m_few) = (cost(&s, 4 * G1, PageSize::K4), cost(&s, 4 * G1, PageSize::M2));
    for i in 0..3000u64 {
        assert_eq!(s.map(32 * G1 + i * 0x1000, 0xA0_0000 + i * 0x1000, RW), Ok(()));
    }
    let (k_many, m_many) = (cost(&s, 4 * G1, PageSize::K4), cost(&s, 4 * G1, PageSize::M2));
    assert_eq!((k_few, m_few), (k_many, m_many), "3000 more mappings elsewhere changed the cost of the query");
    assert!(k_many <= 4, "a 4 KiB query is at most 4 level reads, read {k_many}");
    assert!(m_many <= 4 + 512, "a 2 MiB query is at most 4 level reads and one 512-entry scan, read {m_many}");
}

/// **The query refuses a question that is not valid, by itself** (review F2): an address that is not a multiple of the size (a 2 MiB range that starts mid-slot would straddle two slots, only one of which
/// the walk reads) and a non-canonical address (its high bits would be masked away and alias a lower-half address) both answer `Invalid`, never `Free`. The top 2 MiB and 1 GiB of the address
/// space are VALID questions. RED before the fix: the unaligned and non-canonical questions were answered from the slot the low bits happen to select.
#[test]
fn the_query_refuses_an_unaligned_or_non_canonical_range_itself() {
    let mut s = AddressSpace::new(0x1_0000);
    assert_eq!(s.map_large(9 * M2, 64 * M2, RW, PageSize::M2), Ok(()), "the SECOND slot is occupied");
    assert_eq!(s.range_occupancy(8 * M2 + 0x1000, PageSize::M2), Occupancy::Invalid, "a 2 MiB range starting inside slot 8 straddles slot 9");
    assert_eq!(s.range_occupancy(0x1001, PageSize::K4), Occupancy::Invalid, "a 4 KiB range at an odd address");
    assert_eq!(s.range_occupancy(G1 + M2, PageSize::G1), Occupancy::Invalid, "a 1 GiB range that is not 1 GiB aligned");
    assert_eq!(s.range_occupancy(0x0000_8000_0000_0000, PageSize::K4), Occupancy::Invalid, "the first address of the hole");
    assert_eq!(s.range_occupancy(0x0001_0000_0000_0000, PageSize::M2), Occupancy::Invalid, "bit 48 set, bit 47 clear: not a sign extension");
    assert_ne!(s.range_occupancy(0xFFFF_FFFF_FFE0_0000, PageSize::M2), Occupancy::Invalid, "the top 2 MiB of the address space is a valid question");
    assert_ne!(s.range_occupancy(0xFFFF_FFFF_C000_0000, PageSize::G1), Occupancy::Invalid, "and so is the top 1 GiB");
    assert_eq!(s.child_table(8 * M2 + 0x1000, PageSize::M2), None, "the child-table lookup refuses it too");
}

fn frames_of(s: &AddressSpace) -> Vec<u64> {
    s.table_frames()
}

/// **A repairable bad entry on the walk path is healed and the range asked again ONCE; an unrepairable one stays `Unreadable`** (review F3). One flipped bit in the PD entry of a range makes the plain
/// query `Unreadable` (fail closed). `range_occupancy_healing` repairs the entry and answers what the tables hold; two bad words in one table cannot be repaired and the answer stays
/// `Unreadable`. RED before the fix: the healing query was the plain one and stayed `Unreadable` for the repairable flip.
#[test]
fn a_repairable_bad_entry_is_healed_and_asked_again_once() {
    use synthyrion_kheal::Target;
    let base = 16 * M2;
    let build = || {
        let mut s = AddressSpace::new(0x1_0000);
        assert_eq!(s.map(base, 0x80_0000, RW), Ok(()));
        s
    };
    let mut s = build();
    let pd = frames_of(&s)[2]; // root, PDPT, PD, PT: tables are taken in walk order
    let slot = ((base >> 21) & 0x1FF) as usize;
    assert!(s.inject(pd, Target::Word(slot), 12));
    assert_eq!(s.range_occupancy(base, PageSize::M2), Occupancy::Unreadable, "the plain query fails closed on a bad entry");
    assert_eq!(s.range_occupancy_healing(base, PageSize::M2), Occupancy::Children(1), "one flipped bit is repaired and the range is asked again");
    assert_eq!(s.range_occupancy(base, PageSize::M2), Occupancy::Children(1), "and it stays repaired");

    let mut t = build();
    assert!(t.inject(pd, Target::Word(slot), 12));
    assert!(t.inject(pd, Target::Word((slot + 1) & 511), 12));
    assert_eq!(t.range_occupancy_healing(base, PageSize::M2), Occupancy::Unreadable, "two bad words in one table cannot be repaired: the answer stays Unreadable");
}

/// **The healing query answers a READABLE first answer as it is** (F29-MAP B2: `first` is tested with `!matches!(first, Occupancy::Unreadable)`, the rewrite of `first != Occupancy::Unreadable`): a free range, a
/// leaf and a child table are each returned unchanged, with no repair. The other arm (a repairable bad entry is healed and asked again) is `a_repairable_bad_entry_is_healed_and_asked_again_once`; an inverted test
/// (a bare `matches!`) turns THAT one red, because an unreadable first answer would then be returned as it is.
#[test]
fn a_readable_first_answer_is_returned_as_it_is() {
    let base = 16 * M2;
    let mut s = AddressSpace::new(0x1_0000);
    assert_eq!(s.range_occupancy_healing(base, PageSize::M2), Occupancy::Free, "nothing mapped: Free");
    assert_eq!(s.map(base, 0x80_0000, RW), Ok(()));
    let plain = s.range_occupancy(base, PageSize::M2);
    assert_eq!(plain, Occupancy::Children(1));
    assert_eq!(s.range_occupancy_healing(base, PageSize::M2), plain, "a readable range: the same answer");
    assert_eq!(s.integrity().repaired, 0, "and nothing was repaired");
}

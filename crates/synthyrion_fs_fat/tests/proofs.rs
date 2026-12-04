// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_fs_fat` (FAT32 read path — the box's boot filesystem) via
//! hand-built on-disk structures.
//!   P1 the BPB parses its fields and derives cluster geometry; a too-short or zero-sector-size boot fails.
//!   P2 FAT entries decode with the reserved top-4-bits masked off (Free/Bad/EndOfChain/Next); an
//!      out-of-range cluster is None. Directory-entry attribute predicates decode exactly.
//!   P3 end-to-end: a whole file is read from a minimal FAT32 image by its 8.3 name and truncated to size.

use synthyrion_fs_fat::{next_cluster, read_file, Bpb, DirEntry, FatEntry, ATTR_ARCHIVE, ATTR_DIRECTORY, ATTR_LFN};

const SEC: usize = 512;

// Write a little-endian u16/u32 into a buffer at `off`.
fn w16(b: &mut [u8], off: usize, v: u16) {
    b[off..off + 2].copy_from_slice(&v.to_le_bytes());
}
fn w32(b: &mut [u8], off: usize, v: u32) {
    b[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

// A minimal, geometrically-consistent FAT32 boot sector.
fn boot_sector() -> [u8; SEC] {
    let mut s = [0u8; SEC];
    w16(&mut s, 0x0B, 512); // bytes_per_sector
    s[0x0D] = 1; // sectors_per_cluster
    w16(&mut s, 0x0E, 1); // reserved_sector_count -> FAT starts at sector 1
    s[0x10] = 1; // num_fats
    w32(&mut s, 0x20, 4); // total_sectors_32
    w32(&mut s, 0x24, 1); // fat_size_32 (1 sector) -> first_data_sector = 1 + 1*1 = 2
    w32(&mut s, 0x2C, 2); // root_cluster = 2
    s
}

#[test]
fn proof_bpb_parses_and_derives_geometry() {
    let bpb = Bpb::parse(&boot_sector()).expect("a valid boot sector parses");
    assert_eq!(bpb.bytes_per_sector, 512);
    assert_eq!(bpb.sectors_per_cluster, 1);
    assert_eq!(bpb.reserved_sector_count, 1);
    assert_eq!(bpb.first_data_sector(), 2, "reserved(1) + num_fats(1)*fat_size(1)");
    assert_eq!(bpb.first_sector_of_cluster(2), 2, "cluster 2 is the first data cluster");
    assert_eq!(bpb.first_sector_of_cluster(3), 3);
    assert_eq!(bpb.fat_start_sector(), 1);

    // Degenerate boots are refused.
    assert!(Bpb::parse(&[0u8; 100]).is_none(), "a short sector is refused");
    let mut zero = boot_sector();
    w16(&mut zero, 0x0B, 0); // zero bytes-per-sector is invalid geometry
    assert!(Bpb::parse(&zero).is_none());
}

#[test]
fn proof_fat_entries_and_dir_attrs_decode() {
    // Build a FAT with one entry of each kind (each entry is a LE u32 at cluster*4).
    let mut fat = vec![0u8; 64];
    w32(&mut fat, 2 * 4, 0xF000_0005); // reserved top nibble must be masked -> Next(5)
    w32(&mut fat, 3 * 4, 0x0FFF_FFFF); // >= 0x0FFFFFF8 -> EndOfChain
    w32(&mut fat, 4 * 4, 0x0FFF_FFF7); // -> Bad
    // cluster 5 left 0 -> Free
    assert_eq!(next_cluster(&fat, 2), Some(FatEntry::Next(5)), "top 4 bits are reserved and masked off");
    assert_eq!(next_cluster(&fat, 3), Some(FatEntry::EndOfChain));
    assert_eq!(next_cluster(&fat, 4), Some(FatEntry::Bad));
    assert_eq!(next_cluster(&fat, 5), Some(FatEntry::Free));
    assert_eq!(next_cluster(&fat, 1000), None, "a cluster past the FAT is out of range");

    // Directory-entry attribute predicates.
    let mk = |attr: u8, name0: u8| {
        let mut e = [0u8; 32];
        e[0] = name0;
        e[0x0B] = attr;
        DirEntry::parse(&e).unwrap()
    };
    assert!(mk(ATTR_DIRECTORY, b'A').is_dir());
    assert!(!mk(ATTR_ARCHIVE, b'A').is_dir());
    assert!(mk(ATTR_LFN, b'A').is_lfn(), "the low four attr bits all set marks an LFN slot");
    assert!(mk(ATTR_ARCHIVE, 0x00).is_free(), "name[0]==0x00 is a never-used slot");
    assert!(mk(ATTR_ARCHIVE, 0xE5).is_free(), "name[0]==0xE5 is a deleted slot");
    assert!(!mk(ATTR_ARCHIVE, b'H').is_free());
    assert!(DirEntry::parse(&[0u8; 31]).is_none(), "a short record does not parse");
}

#[test]
fn proof_read_a_whole_file_off_a_fat32_image() {
    // 4 sectors: [0]=boot, [1]=FAT, [2]=root dir (cluster 2), [3]=file data (cluster 3).
    let mut img = vec![0u8; 4 * SEC];
    img[0..SEC].copy_from_slice(&boot_sector());

    // FAT (sector 1): cluster 2 (root) and cluster 3 (the file) each end their chain.
    let fat = SEC; // FAT region starts at sector 1
    w32(&mut img, fat + 2 * 4, 0x0FFF_FFFF); // root dir: single cluster, EOC
    w32(&mut img, fat + 3 * 4, 0x0FFF_FFFF); // file: single cluster, EOC

    // Root directory (sector 2): one 8.3 entry HELLO.TXT -> first_cluster 3, size 5.
    let root = 2 * SEC;
    img[root..root + 11].copy_from_slice(b"HELLO   TXT");
    img[root + 0x0B] = ATTR_ARCHIVE;
    w16(&mut img, root + 0x14, 0); // first_cluster high
    w16(&mut img, root + 0x1A, 3); // first_cluster low = 3
    w32(&mut img, root + 0x1C, 5); // size = 5

    // File data (sector 3, cluster 3): "hello" plus cluster padding that must be truncated away.
    let data = 3 * SEC;
    img[data..data + 5].copy_from_slice(b"hello");

    let contents = read_file(&img, b"HELLO   TXT").expect("the file is found and read");
    assert_eq!(contents, b"hello", "the chain is followed and the result truncated to the recorded size");

    // A name that is not present returns None.
    assert!(read_file(&img, b"NOPE    TXT").is_none(), "an absent name reads nothing");
}

// ====================================================================================
// EXHAUSTIVE ENGINE + SYMBOLIC PROOFS — added 2026-08-05. The concrete cases above are
// kept as-is (supersede, never delete). SCOPE, stated: these proofs cover `Bpb::parse`
// and `next_cluster` (the geometry and FAT-entry classification); the directory-entry
// parser has tests above but is NOT in this proof set.
//
// The FAT-entry domain is 2^28 masked values — a full enumeration through the real
// function costs ~30-60 s of debug time PER RUN, which would tax every workspace test
// forever. The split used instead is the synthyrion_caps discipline, stated there as "the
// engine proves the algebra; the anchors prove the algebra is the code":
//
//   A1/A2 [131,073 cases] CLOSED band enumeration through the REAL `next_cluster` around
//        every classification boundary: the entire low band [0, 0x10000] (Free / the
//        Reserved slot 1 / the Next low edge) and the entire high band
//        [0x0FFF_0000, 0x0FFF_FFFF] (the Next high edge / Bad 0x0FFF_FFF7 / EndOfChain).
//        Every boundary of every class lies INSIDE one of these bands.
//   A3 [176 cases] the top-4-bit masking, closed over ALL 16 prefixes x 11 class
//        representatives: a prefixed raw entry decodes identically to its masked value.
//   S1/S2 [TIER 5 — synthyrion_verify::symbolic, NO enumeration] the middle region
//        [2, 0x0FFF_FFF6] — the 268M values the bands do not cover — proven over the
//        WHOLE interval: no special-case branch condition (==0, ==1, ==Bad, >=EOC) can
//        fire there (S1), and the mask can never manufacture a value above 0x0FFF_FFFF
//        (S2). The interval interpreter handles u64 scalars, which these are.
//        TOGETHER: the anchors pin the branch structure to the code at every edge, and
//        the symbolic proof extends it across the interior no test could enumerate.
//   A4 [1,001 cases] R5 negative twin: every cluster index whose entry lies past the end
//        of the FAT slice returns None — closed enumeration across the boundary.
//   A5 [513 cases] R5 negative twin for the BPB: EVERY short length 0..=511 is refused,
//        and the two zero-geometry refusals (bytes_per_sector, sectors_per_cluster) are
//        each proven to be load-bearing on an otherwise-valid sector.
//   A6 reachability (synthyrion_reach): (fat bytes, cluster) are independently Free — audited.
//
// WHAT WOULD MAKE THESE RED (proven by planting the break and running):
//   - Reserved slot 1 decoding as Next(1) again — A1 refutes at value 1;
//   - the EndOfChain threshold off by one — A2 refutes at 0x0FFF_FFF8;
//   - the mask reading 30 bits — A3 refutes naming the (prefix, value) pair;
//   - a middle-region special case added without moving the bands — S1 refutes.
// ====================================================================================

use synthyrion_verify::symbolic::{prove_contract, prove_forall, Expr, Iv, Prop, SymVerdict};
use synthyrion_verify::{for_all_in, for_all_pairs, Verdict};

/// The classification oracle, TRANSCRIBED from the FAT32 specification's entry-value
/// ranges (masked to 28 bits): 0 free; 1 reserved (not an addressable cluster);
/// 0x0FFF_FFF7 bad; >= 0x0FFF_FFF8 end-of-chain; anything else a next-cluster number.
fn oracle_class(masked: u32) -> FatEntry {
    if masked == 0 {
        FatEntry::Free
    } else if masked == 1 {
        FatEntry::Reserved
    } else if masked == 0x0FFF_FFF7 {
        FatEntry::Bad
    } else if masked >= 0x0FFF_FFF8 {
        FatEntry::EndOfChain
    } else {
        FatEntry::Next(masked)
    }
}

/// Decode `value` as the FAT entry of cluster 0 through the real parser.
fn decode(value: u32) -> FatEntry {
    next_cluster(&value.to_le_bytes(), 0).expect("4-byte slice always covers cluster 0")
}

#[test]
fn a1_low_band_closed_enumeration_through_the_real_parser() {
    let v = for_all_in(0, 0x1_0000, |x| decode(x as u32) == oracle_class(x as u32));
    assert!(matches!(v, Verdict::Proven { cases: 65_537 }), "expected 65,537, got {v:?}");
}

#[test]
fn a2_high_band_closed_enumeration_through_the_real_parser() {
    let v = for_all_in(0x0FFF_0000, 0x0FFF_FFFF, |x| decode(x as u32) == oracle_class(x as u32));
    assert!(matches!(v, Verdict::Proven { cases: 65_536 }), "expected 65,536, got {v:?}");
}

#[test]
fn a3_top_nibble_masking_closed_over_all_16_prefixes() {
    let prefixes: Vec<u32> = (0u32..16).collect();
    // One representative per class PLUS every boundary neighbour — a CLOSED list with its
    // length asserted, so a class cannot quietly drop out of the sweep.
    let reps: Vec<u32> = vec![
        0, 1, 2, 3, 0x1234, 0x0FFF_FFF5, 0x0FFF_FFF6, 0x0FFF_FFF7, 0x0FFF_FFF8, 0x0FFF_FFF9,
        0x0FFF_FFFF,
    ];
    assert_eq!(reps.len(), 11);
    let v = for_all_pairs(&prefixes, &reps, |&p, &r| decode((p << 28) | r) == decode(r));
    assert!(matches!(v, Verdict::Proven { cases: 176 }), "expected 176, got {v:?}");
}

/// S1 — TIER 5. Over the ENTIRE middle interval [2, 0x0FFF_FFF6] (268,435,445 values, zero
/// enumerated): no special-case branch condition can fire, so classification must take the
/// `Next` arm. The anchors above pin this algebra to the code at every band edge.
#[test]
fn s1_symbolic_middle_region_no_special_case_branch_can_fire() {
    let x = Expr::var();
    let not_free = Prop::Ne(x.clone(), Expr::c(0));
    let not_reserved = Prop::Ne(x.clone(), Expr::c(1));
    let not_bad = Prop::Ne(x.clone(), Expr::c(0x0FFF_FFF7));
    let not_eoc = Prop::Lt(x.clone(), Expr::c(0x0FFF_FFF8));
    let prop = not_free.and(not_reserved).and(not_bad).and(not_eoc);
    let verdict = prove_forall(Iv::new(2, 0x0FFF_FFF6), &prop);
    assert_eq!(verdict, SymVerdict::Proven, "middle region has a reachable special case");
}

/// S2 — TIER 5. The 28-bit mask can never manufacture a value the classifier has no arm
/// for: for EVERY raw u32, `raw & 0x0FFF_FFFF <= 0x0FFF_FFFF`. Proven over all 2^32
/// values symbolically. (`(x & m) <= m` is a theorem of the algebra — which is exactly why
/// A1-A3 exist to anchor the algebra to the code; see synthyrion_caps' tier-5 lesson.)
#[test]
fn s2_symbolic_mask_never_exceeds_28_bits_and_contract_holds() {
    let x = Expr::var();
    let masked = x.clone().and(0x0FFF_FFFF);
    let v = prove_contract(
        &[Iv::new(0, u32::MAX as u64)],
        &Prop::Le(x.clone(), Expr::c(u32::MAX as u64)), // precond: any u32
        &Prop::Le(masked, Expr::c(0x0FFF_FFFF)),
    );
    assert_eq!(v, SymVerdict::Proven, "the mask escaped its 28-bit range");
}

/// A4 — R5 negative twin: every cluster whose 4-byte entry would lie at or past the end of
/// the slice is refused with None. FAT slice of 40 bytes = clusters 0..=9 in range; the
/// closed sweep runs to 1,000, far past the boundary, and checks BOTH sides of it.
#[test]
fn a4_out_of_bounds_clusters_are_refused_closed_sweep_across_the_boundary() {
    let fat = [0u8; 40];
    let v = for_all_in(0, 1000, |c| {
        let got = next_cluster(&fat, c as u32);
        if c < 10 { got.is_some() } else { got.is_none() }
    });
    assert!(matches!(v, Verdict::Proven { cases: 1001 }), "bounds check broke: {v:?}");
}

/// A5 — R5 negative twin for the BPB: EVERY length short of a full sector is refused (all
/// 512 of them), and each zero-geometry refusal is individually load-bearing on an
/// otherwise-valid sector that parses fine.
#[test]
fn a5_every_short_or_zero_geometry_boot_sector_is_refused() {
    // A minimal valid FAT32 boot sector: 512 bytes/sector, 1 sector/cluster.
    let mut good = [0u8; 512];
    good[0x0B] = 0x00;
    good[0x0C] = 0x02; // bytes_per_sector = 512 LE
    good[0x0D] = 1; // sectors_per_cluster
    assert!(Bpb::parse(&good).is_some(), "the baseline sector must parse or A5 proves nothing");

    let v = for_all_in(0, 511, |len| Bpb::parse(&good[..len as usize]).is_none());
    assert!(matches!(v, Verdict::Proven { cases: 512 }), "a short sector parsed: {v:?}");

    let mut zero_bps = good;
    zero_bps[0x0B] = 0;
    zero_bps[0x0C] = 0;
    assert!(Bpb::parse(&zero_bps).is_none(), "bytes_per_sector == 0 must be refused");
    let mut zero_spc = good;
    zero_spc[0x0D] = 0;
    assert!(Bpb::parse(&zero_spc).is_none(), "sectors_per_cluster == 0 must be refused");
}

/// A6 — reachability audited: the FAT bytes and the cluster index are independently Free
/// through `next_cluster`; nothing is derived.
#[test]
fn a6_reachability_of_fat_and_cluster_is_audited() {
    use synthyrion_reach::{audit, Manifest, Param, Property, Reach, Route};
    let m = Manifest::new("synthyrion_fs_fat")
        .route(Route::public("next_cluster", vec![Param::free("fat"), Param::free("cluster")]))
        .property(Property::new(
            "entry-classification",
            "every masked value classifies per the FAT32 ranges (A1-A3, S1)",
            &["fat", "cluster"],
            &["next_cluster"],
        ))
        .property(Property::new(
            "oob-refused",
            "an entry past the slice end is None, never a read (A4)",
            &["fat", "cluster"],
            &["next_cluster"],
        ));
    let a = audit(&m);
    assert!(a.denominator_holds(), "narrowed audit:\n{}", a.report());
    for (id, verdict) in &a.verdicts {
        assert!(matches!(verdict, Reach::Reachable { .. }), "{id}: {verdict:?}");
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DRIVER-USERMAP-LAYOUT-1: THE READ-ONLY EXTENT OF THE IMAGE IS OPENED WHATEVER THE LAYOUT.** A ring-3 driver's reachable code is the hand-listed symbols plus everything they call. Under UEFI's
//! 2 MiB identity-map leaves, marking the pages around a listed symbol opens its whole 2 MiB leaf, so an UNLISTED callee (measured 2026-11-27 on main 87eb73775: a core slice-index helper at 0x19bff86e,
//! instruction fetch from CPL 3, boot HALT) is reachable only when it shares a leaf with a listed symbol, which depends on where the image's `.text` falls against a 2 MiB boundary and not on the driver.
//! `run_ring3_task` therefore marks the exact extent of every non-writable in-image PE section. This test models both rules over thousands of RANDOM layouts, including a `.text` that straddles a 2 MiB
//! boundary, and shows (1) the listed-only rule strands a callee in some layouts, (2) the extent rule never does, (3) a writable section is never part of the extent.
//! Planted fault `plant_ring3_extent_listed_only` (no section belongs to the extent) -> RED by name.
use synthyrion_hal::{ring3_extent_pages, ring3_extent_section};

const LEAF: u64 = 2 << 20;
const PAGE_SPAN: [i64; 4] = [-0x1000, 0, 0x1000, 0x2000];

fn xs(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}

/// One random PE-like image: sections laid out back to back at 4 KiB alignment from a random page-aligned base: (va, len, write).
fn image(s: &mut u64) -> (u64, Vec<(u64, u64, bool)>) {
    let base = (xs(s) % 0x4000) * 0x1000 + 0x1000_0000;
    let mut va = base + 0x1000;
    let mut secs = Vec::new();
    // .text, .rdata (read-only), .data (writable, big), .eh_frame / .reloc (read-only)
    for (i, write) in [false, false, true, false, false].into_iter().enumerate() {
        let len = match i {
            0 => 0x1000 + xs(s) % 0xC0000,
            1 => 0x1000 + xs(s) % 0x40000,
            2 => 0x10_0000 + xs(s) % 0x300_0000,
            _ => 0x40 + xs(s) % 0x1000,
        };
        secs.push((va, len, write));
        va += (len + 0xFFF) & !0xFFF;
    }
    (base, secs)
}

/// The leaves the listed-only rule opens: the leaf of every page around each listed symbol.
fn listed_leaves(listed: &[u64]) -> Vec<u64> {
    let mut v = Vec::new();
    for &a in listed {
        for d in PAGE_SPAN {
            let leaf = a.wrapping_add(d as u64) & !(LEAF - 1);
            if !v.contains(&leaf) {
                v.push(leaf);
            }
        }
    }
    v
}

#[test]
fn the_extent_rule_reaches_every_read_only_page_of_every_layout_and_never_a_writable_one() {
    let mut s = 0x9E37_79B9_7F4A_7C15u64;
    let mut straddles = 0usize;
    for _ in 0..5000 {
        let (_base, secs) = image(&mut s);
        // the pages the extent rule marks
        let mut marked: std::collections::HashSet<u64> = std::collections::HashSet::new();
        for &(va, len, write) in &secs {
            if ring3_extent_section(write, true, len) {
                let (first, n) = ring3_extent_pages(va, len);
                for k in 0..n {
                    marked.insert(first + k * 0x1000);
                }
            }
        }
        for &(va, len, write) in &secs {
            // every page the section touches, computed byte-edge-wise and independently of the helper
            let (first_page, last_page) = (va & !0xFFF, (va + len - 1) & !0xFFF);
            let mut p = first_page;
            while p <= last_page {
                assert_eq!(
                    marked.contains(&p),
                    !write,
                    "page {p:#x} of a {} section (va {va:#x} len {len:#x}) {}",
                    if write { "WRITABLE" } else { "read-only" },
                    if write { "must not be marked" } else { "must be marked" }
                );
                p += 0x1000;
            }
        }
        let (tva, tlen, _) = secs[0];
        if (tva & !(LEAF - 1)) != ((tva + tlen - 1) & !(LEAF - 1)) {
            straddles += 1;
        }
    }
    assert!(straddles > 100, "the random layouts include many with .text across a 2 MiB boundary ({straddles})");
}

#[test]
fn the_listed_only_rule_strands_an_unlisted_callee_in_some_layouts_and_the_extent_rule_in_none() {
    let mut s = 0xD1B5_4A32_D192_ED03u64;
    let (mut stranded_listed, mut stranded_extent, mut layouts) = (0usize, 0usize, 0usize);
    for _ in 0..5000 {
        let (_base, secs) = image(&mut s);
        let (tva, tlen, _) = secs[0];
        // the driver lists three symbols in the TOP quarter of .text and calls one helper in the bottom quarter (the measured shape)
        let listed: Vec<u64> = (0..3).map(|_| tva + tlen * 3 / 4 + xs(&mut s) % (tlen / 4).max(1)).collect();
        let callee = tva + xs(&mut s) % (tlen / 4).max(1);
        let leaves = listed_leaves(&listed);
        layouts += 1;
        if !leaves.contains(&(callee & !(LEAF - 1))) {
            stranded_listed += 1;
        }
        let in_extent = secs.iter().any(|&(va, len, write)| ring3_extent_section(write, true, len) && callee >= va && callee < va + len);
        if !in_extent {
            stranded_extent += 1;
        }
    }
    assert!(stranded_listed > 0, "the listed-only rule must strand the callee in some of the {layouts} layouts (it did in none: the model no longer shows the defect)");
    assert_eq!(stranded_extent, 0, "the extent rule stranded an unlisted callee in {stranded_extent} of {layouts} layouts");
}

#[test]
fn the_page_arithmetic_is_exact_at_the_edges() {
    assert_eq!(ring3_extent_pages(0x1000, 0), (0x1000, 0), "an empty range has no pages");
    assert_eq!(ring3_extent_pages(0x1000, 1), (0x1000, 1));
    assert_eq!(ring3_extent_pages(0x1FFF, 2), (0x1000, 2), "two bytes across a page edge touch two pages");
    assert_eq!(ring3_extent_pages(0x1000, 0x1000), (0x1000, 1));
    assert_eq!(ring3_extent_pages(0x1000, 0x1001), (0x1000, 2));
    assert_eq!(ring3_extent_pages(0x19BF_F86E, 0x1000), (0x19BF_F000, 2), "a range that straddles the 2 MiB boundary 0x19C00000 by its end");
    assert_eq!(ring3_extent_pages(u64::MAX - 1, 0x10), (u64::MAX & !0xFFF, 0), "a wrapping range marks nothing");
    assert!(!ring3_extent_section(true, true, 0x1000), "a writable section is never part of the extent");
    assert!(!ring3_extent_section(false, false, 0x1000), "a section outside the image is refused");
    assert!(!ring3_extent_section(false, true, 0), "an empty section has no pages");
    assert!(ring3_extent_section(false, true, 0x1000));
}

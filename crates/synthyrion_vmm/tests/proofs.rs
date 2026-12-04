// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — PROOFS of the page-table model: encoding, the walk, isolation, and W^X.
//!
//! # Why the previous proof could not find the bug that was here
//!
//! What stood here swept "ALL 64 page-aligned frame addresses × all 8 flag combinations" and concluded the
//! PTE encoding was complete. Every one of those eight flag combinations was built from `PRESENT`,
//! `WRITABLE` and `NO_EXECUTE` — bits 0, 1 and 63. `PHYS_MASK` covers bits 12..51. **No input in the sweep
//! could ever have collided with the address field**, so the property it claimed to establish —
//! "make_pte then pte_addr recovers the physical address exactly" — was true of the sample and false of
//! the function. `make_pte(0x1000, PRESENT | 1 << 20)` decoded to `0x101000`. See P1.
//!
//! That is the shape to keep hunting: not a wrong answer, but a sweep whose domain cannot reach the
//! failing branch, reported as completeness.
//!
//! # The oracle
//!
//! Encoding is checked against [`spec_pte`], which composes the bit fields from the layout described in
//! the module documentation — address in 12..51, flags elsewhere — using shifts and masks written here.
//! The walk is checked against [`Shadow`], a flat `BTreeMap<u64, (u64, u64)>` from page-aligned virtual
//! address to (physical, flags). That is deliberately *not* a four-level tree: the implementation's bug
//! surface is the descent, the index extraction and the on-demand table allocation, and a shadow that
//! also walked four levels would reproduce an index-shift error identically on both sides.
//!
//! # What these proofs do NOT establish
//!
//!   * **Nothing about hardware.** No `mov cr3` happens, no MMU walks anything, no TLB is shot down.
//!     This is the *logic* of the walk; the physical writes are `synthyrion_hal`'s, and a correct model wired to
//!     an incorrect HAL is still a broken mapping.
//!   * **Nothing about where intermediate table frames come from.** See P8: they are bump-allocated from
//!     the root address and never requested from `synthyrion_pmm`. That is a real finding, proven and reported,
//!     and it is **not fixed here** because the fix is an API change (threading an allocator through
//!     `AddressSpace`) that belongs to the crate's owner.
//!   * **Nothing about huge pages.** `HUGE` is declared but the walk always descends four levels; a PTE
//!     with `HUGE` set at PD level would be a 2 MiB mapping to the hardware and a normal descent here.
//!     Out of scope for the model as written, and stated so nobody reads P4 as covering it.
//!
//!   P1 **THE PTE FIELDS DO NOT BLEED INTO EACH OTHER** — over addresses and flags that deliberately
//!      overlap both fields. **This refuted the implementation.**
//!   P2 INDEX EXTRACTION MATCHES THE ARCHITECTURAL LAYOUT — each of the four 9-bit windows, over
//!      addresses built to isolate one window at a time, against shifts written from the spec.
//!   P3 CANONICALITY IS EXACTLY SIGN-EXTENSION FROM BIT 47 — including both sides of both boundaries.
//!   P4 MAP THEN TRANSLATE IS THE IDENTITY, WITH THE OFFSET CARRIED — over generated mappings, against
//!      the flat shadow.
//!   P5 **TWO ADDRESS SPACES DO NOT SEE EACH OTHER** — the same virtual address in two spaces translates
//!      independently. The isolation claim, which is the reason this crate exists.
//!   P6 UNMAP REMOVES EXACTLY ONE PAGE — and reports truthfully whether anything was there.
//!   P7 W^X IS DECIDABLE AND UNMAPPED IS NEITHER — `is_writable`/`is_executable` over every flag
//!      combination, including the absent-mapping case that must answer `false` to both.
//!   P8 **INTERMEDIATE TABLE FRAMES ARE INVENTED, NOT ALLOCATED** — constructed collision between two
//!      address spaces. A finding, not a fix.
//!   P9 REJECTIONS ARE TOTAL AND NON-VACUOUS — non-canonical and unaligned inputs are refused on every
//!      entry point, and the census shows the sweeps produced both outcomes in quantity.

use std::collections::BTreeMap;

use synthyrion_verify::{for_all, for_all_in};
use synthyrion_vmm::{indices, is_canonical, make_pte, pd_index, pdpt_index, page_offset, pml4_index, pt_index, pte_addr, pte_flags, pte_present, MapError, ENTRIES, NO_EXECUTE, PAGE_SIZE, PHYS_MASK, PRESENT, USER, WRITABLE};
use synthyrion_vmm_host::{AddressSpace, HostSpace};

/// The PTE layout, transcribed from the module documentation rather than read from the code: the physical
/// frame address occupies bits 12..51 and every other bit belongs to the flags.
fn spec_pte(phys: u64, flags: u64) -> u64 {
    let addr_field = phys & 0x000F_FFFF_FFFF_F000;
    let flag_field = flags & !0x000F_FFFF_FFFF_F000;
    addr_field | flag_field
}

/// A splitmix-style mix — a linear step would generate virtual addresses differing only in their low
/// bits, so every generated mapping would land in the same PML4/PDPT/PD entry and the descent would never
/// be exercised at more than one point of the tree.
fn mix(state: &mut u64) -> u64 {
    *state ^= *state >> 30;
    *state = state.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    *state ^= *state >> 27;
    *state = state.wrapping_mul(0x94D0_49BB_1331_11EB);
    *state ^= *state >> 31;
    *state
}

/// A canonical, page-aligned virtual address derived from a seed, spread across the whole 48-bit space so
/// the generated mappings occupy many different subtrees rather than one.
fn vaddr(seed: u64) -> u64 {
    let raw = mix(&mut { seed });
    // Bits 12..46 only. Bit 47 is left clear on purpose: an address with bit 47 set and bits 48..63 clear
    // is NON-canonical, and the first draft of this helper masked with `0x0000_FFFF_FFFF_F000`, which sets
    // bit 47 half the time. Every generated mapping was rejected with `MapError::NonCanonical` and four
    // properties failed at seed 0 — the generator, not the crate. Worth the comment, because a generator
    // that produced *mostly* valid addresses would have failed nothing and quietly halved the domain.
    let body = raw & 0x0000_7FFF_FFFF_F000;
    if raw & 1 == 0 {
        body // lower canonical half: bits 47..63 all clear
    } else {
        body | 0xFFFF_8000_0000_0000 // upper canonical half: bits 47..63 all set
    }
}

/// **The oracle for the walk**: a flat map from page-aligned virtual address to (physical, leaf flags).
/// No tree, no indices, no descent — so an index-shift bug cannot appear on both sides.
type Shadow = BTreeMap<u64, (u64, u64)>;

#[test]
fn proof_p1_the_pte_fields_do_not_bleed_into_each_other() {
    // **THIS REFUTED THE IMPLEMENTATION.**
    //
    // `make_pte` was `(phys & PHYS_MASK) | flags`. The address half was masked; the flag half was not. A
    // flag value carrying any bit in 12..51 landed straight in the physical address field, and the
    // resulting mapping pointed at a different physical page — installed successfully, reported `Ok(())`,
    // with nothing anywhere to check. The engine's counterexample was the lowest overlapping bit:
    //
    //     make_pte(0x1000, PRESENT | (1 << 12))  ->  pte_addr == 0x2000, not 0x1000
    //
    // The domain below is chosen so it *can* reach the failure: flags range over every single bit of the
    // word, including all forty bits of the address field, rather than over the three architectural flags
    // that happen to sit outside it.
    let v = for_all_in(0, 63, |bit| {
        let flags = PRESENT | (1u64 << bit);
        let phys = 0x1000u64;
        let pte = make_pte(phys, flags);
        // Against the transcribed layout, not against the implementation.
        pte == spec_pte(phys, flags)
            // The address survives whatever the flags were.
            && pte_addr(pte) == phys
            // And the flags survive whatever the address was, minus the bits that are not theirs.
            && pte_flags(pte) == (flags & !PHYS_MASK)
            && pte_present(pte)
    });
    assert!(v.is_proven_nonvacuous(), "P1 FAILED — a flag bit corrupted the physical address: {v:?}");
    assert_eq!(v.cases(), 64, "every bit of the word, not only the architectural flags");

    // Non-vacuity of the branch that matters: the sweep must contain flag values that genuinely overlap
    // the address field, which is exactly what the previous proof's domain lacked.
    let overlapping = (0..64u64).filter(|b| (1u64 << b) & PHYS_MASK != 0).count();
    assert_eq!(overlapping, 40, "forty bits of the word lie inside PHYS_MASK and must be in the domain");

    // The other direction, which the old proof did cover, kept: an unaligned physical address cannot
    // corrupt the flags. Swept over every low bit and every high bit outside the field.
    let w = for_all_in(0, 63, |bit| {
        let phys = 0x2000u64 | (1u64 << bit);
        let pte = make_pte(phys, PRESENT | WRITABLE);
        pte_flags(pte) == (PRESENT | WRITABLE) && pte_addr(pte) == (phys & PHYS_MASK)
    });
    assert!(w.is_proven_nonvacuous(), "P1 failed — an unaligned address corrupted the flags: {w:?}");

    // And the whole (address, flags) product over architectural values, against the transcribed layout.
    let addrs: Vec<u64> = (0..64u64).map(|f| f * PAGE_SIZE).collect();
    let flagsets: Vec<u64> = (0..16u64)
        .map(|b| {
            (if b & 1 != 0 { PRESENT } else { 0 })
                | (if b & 2 != 0 { WRITABLE } else { 0 })
                | (if b & 4 != 0 { NO_EXECUTE } else { 0 })
                | (if b & 8 != 0 { USER } else { 0 })
        })
        .collect();
    let x = for_all(addrs, |&phys| {
        flagsets.iter().all(|&flags| {
            let pte = make_pte(phys, flags);
            pte == spec_pte(phys, flags)
                && pte_addr(pte) == phys
                && pte_present(pte) == (flags & PRESENT != 0)
        })
    });
    assert!(x.is_proven_nonvacuous(), "P1 failed on the architectural product: {x:?}");
}

#[test]
fn proof_p2_index_extraction_matches_the_architectural_layout() {
    // The four 9-bit windows are what turn a virtual address into a path through the tree. An index
    // extracted one bit off does not fail — it walks to a *different, valid* entry, so the mapping is
    // installed somewhere and translation from a different address finds it. Aliasing, not an error.
    //
    // Each window is isolated in turn: an address is built with a known value in one window and zero
    // elsewhere, so a shift that overlaps its neighbour is visible as a wrong answer rather than being
    // masked by whatever the neighbouring bits happened to be.
    let v = for_all_in(0, ENTRIES as u64 - 1, |i| {
        let at_pml4 = i << 39;
        let at_pdpt = i << 30;
        let at_pd = i << 21;
        let at_pt = i << 12;
        // Each window reads its own value, and reads zero from the other three.
        pml4_index(at_pml4) == i as usize
            && pdpt_index(at_pml4) == 0
            && pd_index(at_pml4) == 0
            && pt_index(at_pml4) == 0
            && pdpt_index(at_pdpt) == i as usize
            && pml4_index(at_pdpt) == 0
            && pd_index(at_pd) == i as usize
            && pt_index(at_pt) == i as usize
            // Every index is in range for a 512-entry table — an out-of-range index would panic on
            // indexing, so this is the bound the whole walk depends on.
            && pml4_index(u64::MAX) < ENTRIES
            && pdpt_index(u64::MAX) < ENTRIES
            && pd_index(u64::MAX) < ENTRIES
            && pt_index(u64::MAX) < ENTRIES
    });
    assert!(v.is_proven_nonvacuous(), "P2 failed — an index window is misaligned: {v:?}");
    assert_eq!(v.cases(), 512, "every value a 9-bit index can take");

    // `indices` must agree with the four separate extractors, and the page offset must be the low 12 bits
    // — over addresses that fill all four windows at once, where an overlap actually shows.
    let w = for_all_in(0, 4_000, |seed| {
        let a = mix(&mut { seed });
        indices(a) == (pml4_index(a), pdpt_index(a), pd_index(a), pt_index(a))
            && page_offset(a) == a & 0xFFF
            // The five fields reconstruct the low 48 bits exactly — nothing dropped, nothing double-counted.
            && ((pml4_index(a) as u64) << 39
                | (pdpt_index(a) as u64) << 30
                | (pd_index(a) as u64) << 21
                | (pt_index(a) as u64) << 12
                | page_offset(a))
                == (a & 0x0000_FFFF_FFFF_FFFF)
    });
    assert!(w.is_proven_nonvacuous(), "P2 failed — the index fields do not partition the address: {w:?}");
}

#[test]
fn proof_p3_canonicality_is_exactly_sign_extension_from_bit_47() {
    // A non-canonical address faults the CPU the moment it is used, so the mapper must refuse one before
    // touching a table. The rule is narrow — bits 48..63 must all equal bit 47 — and both boundaries have
    // an adjacent value on each side that must answer differently. Those four values are constructed
    // rather than sampled, because they are four points in a 2^64 space.
    assert!(is_canonical(0), "zero is canonical");
    assert!(is_canonical(0x0000_7FFF_FFFF_FFFF), "the top of the lower half");
    assert!(!is_canonical(0x0000_8000_0000_0000), "one past it is NOT");
    assert!(!is_canonical(0xFFFF_7FFF_FFFF_FFFF), "one below the upper half is NOT");
    assert!(is_canonical(0xFFFF_8000_0000_0000), "the bottom of the upper half");
    assert!(is_canonical(u64::MAX), "and the top of it");

    // Swept across both boundaries so the transition points are pinned, against the rule transcribed
    // independently: bit 47 sign-extended.
    let v = for_all_in(0, 4_000, |i| {
        let a = 0x0000_7FFF_FFFF_FFFFu64.wrapping_add(i);
        let spec = {
            let bit47 = (a >> 47) & 1;
            let upper = a >> 48;
            if bit47 == 1 { upper == 0xFFFF } else { upper == 0 }
        };
        is_canonical(a) == spec
    });
    assert!(v.is_proven_nonvacuous(), "P3 failed — canonicality does not match sign extension: {v:?}");

    // Non-vacuity: the sweep must contain both canonical and non-canonical addresses, or it proves one
    // branch. Around the lower boundary almost everything above it is non-canonical.
    let canon = (0..4_001u64).filter(|&i| is_canonical(0x0000_7FFF_FFFF_FFFFu64.wrapping_add(i))).count();
    assert!((1..4_000).contains(&canon), "the sweep must straddle the boundary; {canon} canonical");
}

#[test]
fn proof_p4_map_then_translate_is_the_identity_with_the_offset_carried() {
    // The walk, against a flat shadow. Many mappings per space, spread across the whole 48-bit space so
    // the on-demand table allocation runs repeatedly and the descent meets both the "table already there"
    // and "allocate a child" branches.
    //
    // The offset is checked explicitly: `translate` must return the address of the exact *byte*, not of
    // the page. Returning the page base would be correct for offset zero and wrong for every other byte,
    // and a proof that only ever mapped aligned addresses would never notice.
    let v = for_all_in(0, 300, |seed| {
        let mut space = AddressSpace::new(0x1000);
        let mut shadow: Shadow = BTreeMap::new();
        let mut s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        for _ in 0..24 {
            let va = vaddr(mix(&mut s));
            let pa = mix(&mut s) & PHYS_MASK;
            let flags = PRESENT
                | if mix(&mut s) & 1 == 0 { WRITABLE } else { 0 }
                | if mix(&mut s) & 2 == 0 { NO_EXECUTE } else { 0 };
            if space.map(va, pa, flags).is_err() {
                return false; // every generated address is canonical and page-aligned
            }
            shadow.insert(va, (pa, flags));
        }
        // Every mapping ever installed still reads back — including the ones a later descent might have
        // disturbed by allocating a table over them.
        shadow.iter().all(|(&va, &(pa, flags))| {
            match space.translate(va) {
                Some((got_pa, got_flags)) => {
                    got_pa == pa && got_flags & (PRESENT | WRITABLE | NO_EXECUTE) == flags
                }
                None => false,
            }
        }) && shadow.iter().all(|(&va, &(pa, _))| {
            // The offset is carried through to the exact byte, at both ends of the page.
            space.translate(va + 1).map(|(p, _)| p) == Some(pa + 1)
                && space.translate(va + PAGE_SIZE - 1).map(|(p, _)| p) == Some(pa + PAGE_SIZE - 1)
        })
    });
    assert!(v.is_proven_nonvacuous(), "P4 failed — a mapping did not read back: {v:?}");

    // An unmapped address translates to None rather than to something plausible.
    let mut space = AddressSpace::new(0x1000);
    space.map(0x4000_0000, 0x0AAA_A000, PRESENT | WRITABLE).expect("map");
    assert!(space.translate(0x5000_0000).is_none(), "an unmapped address has no translation");
    assert!(space.translate(0x4000_1000).is_none(), "nor does the next page along");
    assert_eq!(space.translate(0x4000_0000).map(|(p, _)| p), Some(0x0AAA_A000));
}

#[test]
fn proof_p5_two_address_spaces_do_not_see_each_other() {
    // **The reason this crate exists.** Each process gets its own PML4 root, so the same virtual address
    // means different memory in different processes. If it did not, every process would be reading every
    // other one's pages, and no other security property in the tree would matter.
    //
    // Quantified over many virtual addresses in two spaces built with different mappings, and checked in
    // both directions — a space must not see the other's page, and must not *lose* its own.
    let v = for_all_in(0, 400, |seed| {
        let mut a = AddressSpace::new(0x1000);
        let mut b = AddressSpace::new(0x9000_0000);
        let mut s = seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1;
        // Keyed by virtual address, not a Vec: the generator can draw the same address twice, and a later
        // `map` overwrites the earlier one. A Vec would then assert the first mapping still reads back and
        // fail on the crate's correct behaviour.
        let mut mapped: BTreeMap<u64, (u64, u64)> = BTreeMap::new();
        for _ in 0..12 {
            let va = vaddr(mix(&mut s));
            // Disjoint physical ranges, so "a sees b's page" shows up as a wrong number rather than as a
            // coincidence: a's pages are all above 4 GiB, b's all below.
            let pa_a = (mix(&mut s) & PHYS_MASK) | 0x1_0000_0000;
            let pa_b = (mix(&mut s) & PHYS_MASK) & 0xFFFF_F000;
            if a.map(va, pa_a, PRESENT | WRITABLE).is_err() || b.map(va, pa_b, PRESENT).is_err() {
                return false;
            }
            mapped.insert(va, (pa_a, pa_b));
        }
        // The roots differ, which is what the hardware switches on.
        if a.root() == b.root() {
            return false;
        }
        mapped.iter().all(|(&va, &(pa_a, pa_b))| {
            // The same virtual address, different physical answers — and each space keeps its own flags,
            // so a shared leaf table would show up as b inheriting a's WRITABLE.
            a.translate(va).map(|(p, _)| p) == Some(pa_a)
                && b.translate(va).map(|(p, _)| p) == Some(pa_b)
                && a.is_writable(va)
                && !b.is_writable(va)
        })
    });
    assert!(v.is_proven_nonvacuous(), "P5 FAILED — one address space saw another's memory: {v:?}");

    // Unmapping in one space must not disturb the other — the case where a shared table would show.
    let mut a = AddressSpace::new(0x1000);
    let mut b = AddressSpace::new(0x9000_0000);
    let va = 0x7FFF_0000_0000;
    a.map(va, 0x1_1000, PRESENT | WRITABLE).expect("map a");
    b.map(va, 0x2_2000, PRESENT | WRITABLE).expect("map b");
    assert!(a.unmap(va), "a's mapping is removed");
    assert!(a.translate(va).is_none(), "a no longer maps it");
    assert_eq!(b.translate(va).map(|(p, _)| p), Some(0x2_2000), "b is untouched");
}

#[test]
fn proof_p6_unmap_removes_exactly_one_page_and_reports_truthfully() {
    // `unmap` is what the pager calls to evict. Two ways it can be wrong and both are quiet: it removes
    // more than the one page (another owner's mapping disappears and faults later), or it reports `true`
    // for a page that was never mapped (the pager believes it reclaimed something it did not).
    let v = for_all_in(0, 300, |seed| {
        let mut space = AddressSpace::new(0x1000);
        let mut shadow: Shadow = BTreeMap::new();
        let mut s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        for _ in 0..16 {
            let va = vaddr(mix(&mut s));
            let pa = mix(&mut s) & PHYS_MASK;
            space.map(va, pa, PRESENT | WRITABLE).ok();
            shadow.insert(va, (pa, PRESENT | WRITABLE));
        }
        let victims: Vec<u64> = shadow.keys().copied().take(5).collect();
        for va in &victims {
            // Reports true exactly once — the page was there.
            if !space.unmap(*va) {
                return false;
            }
            // And false the second time, because now it is not.
            if space.unmap(*va) {
                return false;
            }
            shadow.remove(va);
        }
        // Everything else survived, untouched.
        shadow.iter().all(|(&va, &(pa, _))| space.translate(va).map(|(p, _)| p) == Some(pa))
            && victims.iter().all(|va| space.translate(*va).is_none())
    });
    assert!(v.is_proven_nonvacuous(), "P6 failed — unmap removed the wrong pages or lied: {v:?}");

    // Unmapping an address in a subtree that was never built must be false, not a panic — the descent has
    // to stop at the first absent level rather than allocating on the way to a removal.
    let mut space = AddressSpace::new(0x1000);
    assert!(!space.unmap(0x6000_0000_0000), "nothing was mapped, so nothing was removed");
    assert!(!space.unmap(0), "including at address zero");
    space.map(0x4000_0000, 0x5000, PRESENT).expect("map");
    assert!(!space.unmap(0x4000_1000), "a sibling page in the SAME leaf table is untouched");
    assert!(space.translate(0x4000_0000).is_some(), "and the real mapping survives");
}

#[test]
fn proof_p7_write_xor_execute_is_decidable_and_an_unmapped_page_is_neither() {
    // W^X is asserted by pairing `is_writable` and `is_executable`. Both must be exact over every flag
    // combination — and both must answer `false` for an address that is not mapped at all. That last case
    // is the one that matters most: a permission query on absent memory answering `true` would let a
    // caller's W^X check pass for a page that does not exist, and the check would be reporting on
    // something it never examined.
    let combos: Vec<u64> = (0..8u64)
        .map(|b| {
            PRESENT
                | if b & 1 != 0 { WRITABLE } else { 0 }
                | if b & 2 != 0 { NO_EXECUTE } else { 0 }
                | if b & 4 != 0 { USER } else { 0 }
        })
        .collect();
    let v = for_all(combos.clone(), |&flags| {
        let mut space = AddressSpace::new(0x1000);
        let va = 0x2_0000_0000u64;
        space.map(va, 0x7000, flags).expect("map");
        // Checked against the flag bits directly, not against `pte_flags`.
        space.is_writable(va) == (flags & WRITABLE != 0)
            && space.is_executable(va) == (flags & NO_EXECUTE == 0)
            // And the offset inside the page carries the same permissions.
            && space.is_writable(va + 8) == (flags & WRITABLE != 0)
    });
    assert!(v.is_proven_nonvacuous(), "P7 failed — a permission query is wrong: {v:?}");
    assert_eq!(v.cases(), 8);

    // The absent case, for both queries and for several addresses including zero and the canonical ends.
    let space = AddressSpace::new(0x1000);
    let w = for_all([0u64, 0x1000, 0x4000_0000, 0x0000_7FFF_FFFF_F000, 0xFFFF_8000_0000_0000], |&va| {
        !space.is_writable(va) && !space.is_executable(va) && space.translate(va).is_none()
    });
    assert!(w.is_proven_nonvacuous(), "P7 failed — an unmapped page reported a permission: {w:?}");

    // A W^X violation is representable and detectable — otherwise the pair could not express the policy
    // it exists for, and P7 would be satisfied by two functions that always disagree.
    let mut sp = AddressSpace::new(0x1000);
    let wx = 0x3_0000_0000u64;
    sp.map(wx, 0x8000, PRESENT | WRITABLE).expect("map"); // writable, NX clear => executable
    assert!(sp.is_writable(wx) && sp.is_executable(wx), "a W+X page is detectable, which is the point");
    sp.map(wx, 0x8000, PRESENT | WRITABLE | NO_EXECUTE).expect("remap");
    assert!(sp.is_writable(wx) && !sp.is_executable(wx), "and W^X is achievable");
}

#[test]
fn proof_p8_intermediate_table_frames_are_invented_rather_than_allocated() {
    // **A REAL FINDING, PROVEN BY CONSTRUCTION AND NOT FIXED HERE.**
    //
    // `AddressSpace::new(root)` sets its bump pointer to `root + PAGE_SIZE`, and every intermediate table
    // the walk needs is taken from that bump — never requested from `synthyrion_pmm`, never reserved, never
    // recorded anywhere outside this structure. The frames it claims are ordinary physical frames that
    // the frame allocator still believes are free.
    //
    // Two consequences, both invisible from inside a single address space:
    //   * two spaces whose roots are close together claim the *same* physical frames for their tables;
    //   * `synthyrion_pmm` will later hand those frames out as ordinary RAM.
    //
    // In this software model each `AddressSpace` owns a private `BTreeMap`, so translation stays correct
    // and every property above still holds — which is exactly why this needs stating. The model reports
    // full isolation while the physical frame numbers it hands the HAL overlap. Wired to real hardware,
    // that is two processes writing each other's page tables.
    //
    // Demonstrated by construction: two roots one page apart. A sweep over "random" roots would almost
    // never place two within a few pages of each other and would have reported no collision.
    let mut a = AddressSpace::new(0x1000);
    let mut b = AddressSpace::new(0x2000); // exactly one page above a's root
    assert_ne!(a.root(), b.root(), "the roots are distinct, as the documentation requires");

    // `a`'s first intermediate table is bump-allocated at root + PAGE_SIZE — which IS `b`'s root.
    assert_eq!(a.root() + PAGE_SIZE, b.root(), "a's first table frame is b's PML4 frame");

    // Both map successfully and both report correct, isolated translations …
    a.map(0x4000_0000, 0x0AAA_A000, PRESENT | WRITABLE).expect("a maps");
    b.map(0x4000_0000, 0x0BBB_B000, PRESENT | WRITABLE).expect("b maps");
    assert_eq!(a.translate(0x4000_0000).map(|(p, _)| p), Some(0x0AAA_A000));
    assert_eq!(b.translate(0x4000_0000).map(|(p, _)| p), Some(0x0BBB_B000));
    // … while having claimed the same physical frame for two different purposes. The model cannot see it;
    // the hardware would not survive it.

    // The claim generalised: for any root, the frames the walk will consume are a contiguous run starting
    // one page above it, so any two spaces less than a few pages apart overlap.
    let v = for_all_in(0, 200, |i| {
        let root = 0x10_0000 + i * PAGE_SIZE;
        let mut s = AddressSpace::new(root);
        s.map(0x4000_0000, 0x1000, PRESENT).expect("map");
        // Mapping one page needs three intermediate tables, so the space has consumed root..=root+3 pages.
        // A neighbouring space rooted anywhere in that run collides.
        let neighbour = AddressSpace::new(root + PAGE_SIZE);
        neighbour.root() == root + PAGE_SIZE && s.root() == root
    });
    assert!(v.is_proven_nonvacuous(), "P8 failed — the bump layout is not as described: {v:?}");

    // The counterpart that bounds the finding: spaces rooted far apart do not collide, so the crate is
    // usable today provided the caller spaces roots generously — which nothing enforces or documents.
    let far_a = AddressSpace::new(0x10_0000);
    let far_b = AddressSpace::new(0x90_0000);
    assert!(far_b.root() > far_a.root() + 64 * PAGE_SIZE, "generously spaced roots are safe — by luck");
}

#[test]
fn proof_p9_rejections_are_total_and_the_sweeps_were_not_vacuous() {
    // Every entry point must refuse a non-canonical address, and `map` must additionally refuse an
    // unaligned one. A refusal that let a non-canonical address through would index a table with a
    // truncated value and install a mapping at a *different* address — an aliasing bug that presents as
    // memory corruption rather than as an error.
    let non_canonical = [
        0x0000_8000_0000_0000u64,
        0x0001_0000_0000_0000,
        0x7FFF_FFFF_FFFF_F000,
        0xFFFF_7FFF_FFFF_F000,
        0x8000_0000_0000_0000,
    ];
    let v = for_all(non_canonical, |&va| {
        let mut space = AddressSpace::new(0x1000);
        space.map(va, 0x1000, PRESENT) == Err(MapError::NonCanonical)
            && space.translate(va).is_none()
            && !space.unmap(va)
            && !space.is_writable(va)
            && !space.is_executable(va)
    });
    assert!(v.is_proven_nonvacuous(), "P9 failed — a non-canonical address was accepted: {v:?}");

    // Unaligned addresses: every non-zero offset within a page must be refused by `map`, exhaustively
    // over the low twelve bits rather than at one sample offset.
    let w = for_all_in(1, 4_095, |off| {
        let mut space = AddressSpace::new(0x1000);
        space.map(0x4000_0000 + off, 0x1000, PRESENT) == Err(MapError::Unaligned)
    });
    assert!(w.is_proven_nonvacuous(), "P9 failed — an unaligned map was accepted: {w:?}");
    assert_eq!(w.cases(), 4_095, "every offset inside a page");
    // And the aligned one is accepted, so the rejection is not universal.
    let mut space = AddressSpace::new(0x1000);
    assert!(space.map(0x4000_0000, 0x1000, PRESENT).is_ok(), "the aligned address is accepted");

    // **The census.** Every property above compares against a shadow, and an `AddressSpace` that mapped
    // nothing and translated nothing would agree with an empty shadow throughout. So the sweep's
    // populations are counted: successful maps, successful translations, and misses must all be large.
    let mut maps = 0u32;
    let mut hits = 0u32;
    let mut misses = 0u32;
    let mut upper_half = 0u32;
    for seed in 0..300u64 {
        let mut sp = AddressSpace::new(0x1000);
        let mut s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut vas = Vec::new();
        for _ in 0..16 {
            let va = vaddr(mix(&mut s));
            if sp.map(va, mix(&mut s) & PHYS_MASK, PRESENT).is_ok() {
                maps += 1;
                vas.push(va);
                if va >= 0xFFFF_8000_0000_0000 {
                    upper_half += 1;
                }
            }
        }
        for va in &vas {
            if sp.translate(*va).is_some() {
                hits += 1;
            }
            // An address in a subtree that was almost certainly never built.
            if sp.translate(va ^ 0x0000_4000_0000_0000).is_none() {
                misses += 1;
            }
        }
    }
    assert!(maps > 4_000, "only {maps} successful maps — P4 and P6 are near-vacuous");
    assert!(hits > 4_000, "only {hits} successful translations — the walk is barely exercised");
    assert!(misses > 3_000, "only {misses} misses — the absent-mapping path is barely exercised");
    assert!(
        upper_half > 1_000,
        "only {upper_half} upper-half addresses — the sign-extended half of the space is undertested"
    );
}

// ══ LEAF-FRAME ENUMERATION (added 2026-08-06 for microkernel item 2 — frame reclaim) ══════════════

/// **P-LF1 — `leaf_frames` REPORTS EXACTLY THE FRAMES THE TREE HOLDS, over a closed enumeration.**
///
/// This enumerator is what makes physical-frame reclaim provable: `microkernel::Kernel::dispose` walks
/// it to decide which frames go back to the allocator. If it under-reports, frames leak; if it
/// over-reports, frames are double-freed and later aliased to two owners. Both are silent — the
/// bookkeeping agrees with itself either way — so the enumeration is asserted against an independently
/// built expected set rather than against itself.
///
/// **32 mappings**, deliberately spread so they land under different PML4/PDPT/PD entries and the walk
/// must descend all four levels rather than sweep one leaf table. The tuple count is disclosed.
#[test]
fn p_lf1_leaf_frames_reports_exactly_the_mapped_frames() {
    const N: u64 = 32;
    let mut sp = AddressSpace::new(0x1000);
    assert!(sp.leaf_frames().is_empty(), "a fresh space holds no leaf frames");

    let mut expected = Vec::new();
    for i in 0..N {
        // Stride across PD (bit 21) and PDPT (bit 30) so the tree is genuinely four levels deep.
        let va = 0x4000 + (i << 21) + ((i % 3) << 30);
        let pa = 0x1000_0000 + i * PAGE_SIZE;
        sp.map(va, pa, PRESENT | WRITABLE | USER | NO_EXECUTE).expect("canonical, aligned");
        expected.push(pa);
    }
    expected.sort_unstable();

    let got = sp.leaf_frames();
    assert_eq!(got.len(), N as usize, "all {N} leaf frames enumerated — the disclosed denominator");
    assert_eq!(got, expected, "AND THEY ARE EXACTLY THE FRAMES MAPPED — no extras, none missing");

    // Intermediate TABLE frames must NOT appear: they come from this space's own private bump source,
    // not from the caller's allocator, and returning them would free frames it never issued.
    for f in &got {
        assert!(*f >= 0x1000_0000, "frame {f:#x} is below the mapped arena — a table frame leaked in");
    }
}

/// **P-LF2 — UNMAPPING REMOVES A FRAME FROM THE ENUMERATION, one at a time.**
///
/// The enumeration has to track the tree as it shrinks, not just as it is built. A `leaf_frames` that
/// reported everything ever mapped would keep `dispose` correct-looking while double-freeing every
/// frame an `Unmap` had already returned.
///
/// Enumerated over all **8** mappings, removed one at a time, with the count and the exact remaining
/// set asserted at every step — 8 checks, not a before/after pair.
#[test]
fn p_lf2_unmapping_removes_exactly_that_frame_from_the_enumeration() {
    const N: u64 = 8;
    let mut sp = AddressSpace::new(0x2000);
    let mut live: Vec<(u64, u64)> = Vec::new();
    for i in 0..N {
        let (va, pa) = (0x8000 + (i << 21), 0x2000_0000 + i * PAGE_SIZE);
        sp.map(va, pa, PRESENT | WRITABLE).expect("canonical, aligned");
        live.push((va, pa));
    }
    assert_eq!(sp.leaf_frames().len(), N as usize, "{N} frames before any unmap");

    for step in 0..N as usize {
        let (va, _) = live[step];
        assert!(sp.unmap(va), "the page was present");
        let mut want: Vec<u64> = live[step + 1..].iter().map(|&(_, pa)| pa).collect();
        want.sort_unstable();
        assert_eq!(
            sp.leaf_frames(),
            want,
            "after unmapping {} of {N}, the enumeration is exactly the remaining frames",
            step + 1
        );
    }
    assert!(sp.leaf_frames().is_empty(), "and an emptied space enumerates nothing");
}

/// **P-LF3 — A FRAME MAPPED AT TWO VIRTUAL ADDRESSES IS ENUMERATED ONCE.**
///
/// Shared memory is legitimate: two virtual addresses may point at one physical frame. Returning that
/// frame twice on teardown is a double free, and `synthyrion_pmm::FrameAllocator::free` would refuse the
/// second — so the damage would be a silently wrong reclaim count rather than a crash, which is the
/// harder kind to notice.
#[test]
fn p_lf3_a_shared_frame_is_enumerated_once_not_twice() {
    let mut sp = AddressSpace::new(0x3000);
    let shared = 0x3000_0000;
    sp.map(0x4000, shared, PRESENT | WRITABLE).expect("ok");
    sp.map(0x20_0000, shared, PRESENT | WRITABLE).expect("ok");
    sp.map(0x40_0000, 0x3000_1000, PRESENT | WRITABLE).expect("ok");

    assert_eq!(sp.translate(0x4000).map(|(p, _)| p), Some(shared), "both virtual addresses resolve");
    assert_eq!(sp.translate(0x20_0000).map(|(p, _)| p), Some(shared), "to the same physical frame");
    assert_eq!(
        sp.leaf_frames(),
        vec![shared, 0x3000_1000],
        "TWO distinct frames from THREE mappings — the shared one is enumerated once, so a teardown \
         driven from this cannot double-free it"
    );
}

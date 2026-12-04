// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_vmm` (paging logic) wired to `synthyrion_pmm` (frames). Page-table entries only mean
//! anything when their physical address names a real allocated frame; this proves the encode/decode round-
//! trips over addresses the allocator produced, and that a not-present entry reads back as absent.

use synthyrion_pmm::FrameAllocator;
use synthyrion_vmm::{make_pte, pte_addr, PAGE_SIZE, NO_EXECUTE, PRESENT, USER, WRITABLE};
use synthyrion_vmm_host::{AddressSpace, HostSpace};

#[test]
fn ptes_encode_and_decode_over_allocated_frames() {
    let mut pmm = FrameAllocator::new(128);
    let f1 = pmm.alloc().unwrap();
    let f2 = pmm.alloc().unwrap();

    let pte1 = make_pte(f1.0 as u64 * PAGE_SIZE, PRESENT | WRITABLE);
    let pte2 = make_pte(f2.0 as u64 * PAGE_SIZE, PRESENT | USER | NO_EXECUTE);

    assert_eq!(pte_addr(pte1), f1.0 as u64 * PAGE_SIZE);
    assert_eq!(pte_addr(pte2), f2.0 as u64 * PAGE_SIZE);
    assert!(pte2 & USER != 0 && pte2 & NO_EXECUTE != 0, "user + NX flags preserved");
    assert_ne!(pte_addr(pte1), pte_addr(pte2), "distinct frames -> distinct mappings");

    // A zero entry is not present.
    assert!(!synthyrion_vmm::pte_present(0), "an empty slot is absent");
}

// TIER 2 — CONNECTION: `synthyrion_vmm::AddressSpace` bound into the `synthyrion_task` PCB. The whole point of
// per-process memory is that each task's PCB names its OWN address-space root (CR3); this proves two spawned
// tasks carry DISTINCT roots and each space translates its own mapping — the PCB binds real, isolated spaces.
use synthyrion_task::TaskTable;

#[test]
fn each_pcb_binds_a_distinct_isolated_address_space() {
    // Two independent address spaces, each rooted at a distinct PML4 frame.
    let mut a = AddressSpace::new(0x1000);
    let mut b = AddressSpace::new(0x2000);
    let vaddr = 0x0000_0000_0040_0000;
    a.map(vaddr, 0x0010_0000, PRESENT).unwrap();
    b.map(vaddr, 0x0020_0000, PRESENT).unwrap();

    // Each task's PCB is created IN its own address space (cr3 = that space's root).
    let mut tt = TaskTable::new();
    let ta = tt.spawn_admitted(&first_party(), 0x400000, 0x9000, a.root());
    let tb = tt.spawn_admitted(&first_party(), 0x400000, 0xA000, b.root());

    // The PCBs carry distinct address-space roots — not one shared space.
    assert_ne!(tt.get(ta).unwrap().address_space, tt.get(tb).unwrap().address_space);
    assert_eq!(tt.get(ta).unwrap().address_space, a.root());
    assert_eq!(tt.get(tb).unwrap().address_space, b.root());
    // And each space resolves the same virtual address to its own physical memory.
    assert_eq!(a.translate(vaddr).unwrap().0, 0x0010_0000);
    assert_eq!(b.translate(vaddr).unwrap().0, 0x0020_0000);
}

// ══════════════════════════════════════════════════════════════════════════════════════════════════
// TIER 2 — THE NEGATIVE HALF (WD-N5). The conjunct under test is **OBJECT**: `map` names ONE page,
// and an unaligned virtual address names none. Not crypto — this crate has none.
//
// This crate is a PARTIAL gap, and the boundary is worth stating precisely rather than skipping the
// crate or claiming all of it. `tests/proofs.rs:496` (P9) already makes the intactness claim for the
// OTHER refusal: for each of five non-canonical addresses it requires `translate` absent, `unmap`
// false, and neither `is_writable` nor `is_executable`. For the UNALIGNED refusal, immediately
// below it at `:518`, the sweep is
//
//     space.map(0x4000_0000 + off, 0x1000, PRESENT) == Err(MapError::Unaligned)
//
// over all 4,095 in-page offsets — and that is the whole predicate. Four thousand cases, every one
// of them reading only the returned value.
//
// **What that cannot see, and why it is the dangerous half.** The four table indices are carved from
// bits 12..47; the low twelve bits an unaligned address differs by are the PAGE OFFSET and are
// discarded by `indices()`. So a `map` that installs the leaf and only afterwards notices the
// misalignment does not fail — it succeeds AT THE ALIGNED ADDRESS. The caller is told `Unaligned`
// and walks away; the page is mapped anyway, `leaf_frames()` now reports a frame the caller never
// mapped, and `microkernel::dispose` (which this crate's own doc names as the consumer of that
// enumeration) hands that frame back to an allocator that never issued it. A rejection that
// silently installs a mapping one offset away is the aliasing failure P9's own header describes.
// ══════════════════════════════════════════════════════════════════════════════════════════════════

/// A refused unaligned `map` installs no mapping — not at the address given, and not at its page.
///
/// **The candidate set, stated twice — as arithmetic and as a literal.** Sixteen in-page offsets,
/// chosen to cover every byte position class (the first four bytes, the 8- and 16-byte boundaries,
/// both halves of the page, and the last two addresses in it), crossed with four base pages spread
/// so they land under different PML4/PDPT/PD entries — including one in the sign-extended upper
/// half. `16 x 4 = 64` refusals, each against a fresh space that already holds one legitimate
/// mapping so the enumeration it is compared against is never empty.
///
/// **Six claims per refusal**, because the returned `Err` is satisfied by all of them failing:
/// nothing translates at the unaligned address, nothing translates at ITS PAGE (the one the index
/// arithmetic would actually have installed), `leaf_frames()` is unchanged, the page is neither
/// writable nor executable, `unmap` reports there was nothing to remove, and the unrelated mapping
/// still resolves to its own frame.
#[test]
fn a_refused_unaligned_map_installs_nothing_at_the_page_it_would_have_indexed() {
    use synthyrion_vmm::MapError;

    const WITNESS_VA: u64 = 0x0000_0000_0080_0000; // the innocent bystander, legitimately mapped
    const WITNESS_PA: u64 = 0x00AB_C000;

    fn fixture() -> AddressSpace {
        let mut sp = AddressSpace::new(0x1000);
        sp.map(WITNESS_VA, WITNESS_PA, PRESENT | WRITABLE | NO_EXECUTE).unwrap();
        sp
    }

    // ── PREMISE: the fixture holds a real mapping, so `leaf_frames()` is a non-empty baseline. ──
    {
        let sp = fixture();
        assert_eq!(sp.translate(WITNESS_VA).map(|(p, _)| p), Some(WITNESS_PA), "PREMISE: mapped");
        assert_eq!(sp.leaf_frames(), vec![WITNESS_PA], "PREMISE: exactly one leaf frame is enumerated");
        assert!(sp.is_writable(WITNESS_VA), "PREMISE: and it is the writable data page it was mapped as");
    }

    // ── THE CANDIDATE SET, twice. ──
    let offsets: [u64; 16] = [1, 2, 3, 4, 7, 8, 15, 16, 255, 256, 0x400, 0x7FF, 0x800, 0xC00, 0xFFE, 0xFFF];
    let bases: [u64; 4] = [
        0x0000_0000_0040_0000,     // low half, PD-level neighbour of nothing
        0x0000_0000_4000_0000,     // a different PDPT entry
        0x0000_7FFF_FFFF_F000,     // the last canonical page of the lower half
        0xFFFF_8000_0000_0000,     // the first page of the sign-extended upper half
    ];
    let mut refusals: Vec<(u64, u64)> = Vec::new();
    for base in bases {
        for off in offsets {
            refusals.push((base, off));
        }
    }
    assert_eq!(refusals.len(), bases.len() * offsets.len(), "16 in-page offsets x 4 base pages");
    assert_eq!(refusals.len(), 64, "sixty-four refusals");

    // ── EVERY REFUSAL, each against a fresh, identically populated space. ──
    const PAYLOAD_PA: u64 = 0x0DEA_D000; // what the refused map would have installed
    let mut violations: Vec<(u64, u64, &'static str)> = Vec::new();
    for &(base, off) in &refusals {
        let mut sp = fixture();
        let frames_before = sp.leaf_frames();
        let va = base + off;

        // The refusal. Identical returned value in all 64 cases.
        if sp.map(va, PAYLOAD_PA, PRESENT | WRITABLE | NO_EXECUTE) != Err(MapError::Unaligned) {
            violations.push((base, off, "an unaligned map was not refused"));
        }

        // 1-2. nothing translates — neither at the address given, nor at the page it indexes.
        if sp.translate(va).is_some() {
            violations.push((base, off, "the refused address translates"));
        }
        if sp.translate(base).is_some() {
            violations.push((base, off, "the refusal installed the mapping at the ALIGNED page"));
        }
        // 3. the teardown enumeration — a frame here is one `dispose` would hand back unbidden.
        if sp.leaf_frames() != frames_before {
            violations.push((base, off, "the refusal added a frame to leaf_frames()"));
        }
        // 4. and neither permission is granted at that page.
        if sp.is_writable(base) || sp.is_executable(base) {
            violations.push((base, off, "the refused page carries a permission"));
        }
        // 5. unmap agrees there was never anything there.
        if sp.unmap(base) {
            violations.push((base, off, "unmap found a mapping the refusal denied making"));
        }
        // 6. the innocent bystander is untouched.
        if sp.translate(WITNESS_VA).map(|(p, _)| p) != Some(WITNESS_PA) {
            violations.push((base, off, "the refusal disturbed an unrelated mapping"));
        }
    }
    assert!(violations.is_empty(), "a refused unaligned map left a mapping behind: {violations:?}");

    // ── CONTROL: the gate is alignment, not the address. Every one of the four base pages IS
    //    accepted at offset zero, and translates to what it was given. ──
    for base in bases {
        let mut sp = fixture();
        assert!(sp.map(base, PAYLOAD_PA, PRESENT).is_ok(), "CONTROL: the aligned page is accepted");
        assert_eq!(sp.translate(base).map(|(p, _)| p), Some(PAYLOAD_PA), "CONTROL: and it translates");
        assert!(sp.unmap(base), "CONTROL: and there is now something to unmap");
    }
}

// ══ M-3: THE ADMISSION GATE, ON THE PATH THIS FIXTURE ACTUALLY TAKES ══════════════════════════════
//
// These TCBs previously came from the ungated `TaskTable::spawn`. That is the shape M-3 exists to
// remove: `spawn`'s deprecation retains it for "kernel-internal tasks whose entry point is SYNTHYRION's own
// boot-measured code", and a scheduling/sync/paging fixture's task at a made-up entry address is not
// that — it is a caller that reached for the ungated primitive because the ungated primitive was
// easier to reach. A gated sibling beside an ungated original is not a gate.
//
// The disposition is FIRST-PARTY and UNCONFINED (`runs = true`, `requires_sandbox = false`), which is
// the honest description of a test's own synthetic task, and which leaves the behaviour of this
// fixture identical: `spawn_admitted` parks only when `requires_sandbox()` is true, so every claim
// this file makes about scheduling, locking, timing or address spaces is unchanged. What changed is
// that the gate is now CONSULTED on this path instead of bypassed.
//
// No new dependency was needed: `synthyrion_task` re-exports the token beside the function that demands it.
fn first_party() -> synthyrion_task::Admitted {
    synthyrion_task::Admitted::from_grant(synthyrion_admit::fixture::first_party())
}

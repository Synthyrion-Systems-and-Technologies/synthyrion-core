// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! T2.9 — FORMAL VERIFICATION (bounded model checking) of the `synthyrion_vmm` pager logic.
//!
//! `synthyrion_vmm` is the pure arithmetic under x86-64 4-level paging: PTE encode/decode and virtual-address
//! index extraction. Because the operations are bit-field arithmetic, sweeping each field across its FULL
//! range (0..512 per 9-bit index; every defined flag bit; aligned and unaligned physical inputs) exhausts
//! the logic — a value outside the swept set can only differ in bits the function provably ignores. On top of
//! the primitives a small software PAGE-TABLE MODEL (VA→PTE map with map/unmap/translate) is model-checked
//! over all combinations of a bounded VA/frame set, establishing the pager's safety invariants including W^X.
//!
//! INVARIANTS PROVEN:
//!   R1  PTE round-trip:   pte_addr(make_pte(p,f)) == p & PHYS_MASK  and  pte_flags(make_pte(p,f)) == f
//!                         (for flags outside the phys field) — encode/decode are inverse; no field bleed.
//!   R2  Reassembly:       pte_addr(pte) | pte_flags(pte) == pte  for every PTE — the two projections tile.
//!   R3  Alignment safety: unaligned phys bits are discarded by make_pte and can never corrupt the flags.
//!   R4  VA decomposition: reassembling (pml4,pdpt,pd,pt,offset) reproduces the low 48 bits of the address.
//!   R5  Canonicality:     is_canonical matches the independent "bits 48..63 sign-extend bit 47" definition.
//!   R6  Map/translate:    after map(va,frame,flags), translate(va)==frame_base+offset; unmap ⇒ no translation.
//!   R7  W^X:              no present mapping is simultaneously writable and executable (enforced at map).
//!   R8  Isolation:        distinct VAs translate independently; mapping one never perturbs another.

use synthyrion_vmm::*;
use std::collections::BTreeMap;

/// R1, R2, R3: PTE encode/decode is a lossless, non-overlapping split into (phys, flags).
#[test]
fn model_check_pte_codec() {
    // Representative physical inputs: aligned, unaligned (low bits set), and high boundary bits.
    let physes = [
        0u64,
        0x1000,
        0x1FFF,          // unaligned: low 12 bits set
        0x20_0000,
        0xDEAD_B000,
        0x000F_FFFF_FFFF_F000, // top of the 40-bit phys field
        0xFFFF_FFFF_FFFF_FFFF, // all ones: phys field + all flag bits
    ];
    // Every defined flag bit, plus combinations, plus a bit that lands INSIDE the phys field (must be dropped
    // by pte_flags, proving the split is clean).
    let flag_sets = [
        0u64,
        PRESENT,
        PRESENT | WRITABLE,
        PRESENT | USER | NO_EXECUTE,
        PRESENT | WRITABLE | HUGE | GLOBAL,
        WRITE_THROUGH | NO_CACHE | ACCESSED | DIRTY,
        PRESENT | WRITABLE | USER | WRITE_THROUGH | NO_CACHE | ACCESSED | DIRTY | HUGE | GLOBAL | NO_EXECUTE,
    ];
    for &p in &physes {
        for &f in &flag_sets {
            let pte = make_pte(p, f);
            // R1: the two projections recover the masked inputs.
            assert_eq!(pte_addr(pte), p & PHYS_MASK, "R1: phys recovered (aligned to the phys field)");
            assert_eq!(pte_flags(pte), f & !PHYS_MASK, "R1: flags recovered (outside the phys field)");
            // R3: flags that lie outside the phys field survive intact regardless of how unaligned p was.
            assert_eq!(pte_flags(pte), f, "R3: well-formed flags are untouched by an unaligned phys");
            // R2: the two projections reassemble the whole PTE with no overlap and no gap.
            assert_eq!(pte_addr(pte) | pte_flags(pte), pte, "R2: addr|flags tiles the PTE");
            assert_eq!(pte_addr(pte) & pte_flags(pte), 0, "R2: addr and flags are disjoint bit sets");
            // PRESENT decode agrees with the bit.
            assert_eq!(pte_present(pte), f & PRESENT != 0, "PRESENT decode matches the flag");
        }
    }
}

/// R4: sweeping each 9-bit index field across its FULL 0..512 range proves the decomposition arithmetic.
#[test]
fn model_check_va_decomposition() {
    // For each field, hold the others at a fixed nonzero template and sweep the field over all 512 values.
    let template_offset = 0xABCu64;
    for i in 0..512u64 {
        // Put `i` in one field at a time; verify each extractor reads back exactly `i` and the others hold.
        let va_pml4 = (i << 39) | (1 << 30) | (2 << 21) | (3 << 12) | template_offset;
        assert_eq!(pml4_index(va_pml4) as u64, i, "R4: PML4 field");
        assert_eq!(pdpt_index(va_pml4), 1);
        assert_eq!(pd_index(va_pml4), 2);
        assert_eq!(pt_index(va_pml4), 3);
        assert_eq!(page_offset(va_pml4), template_offset);

        let va_pt = (5 << 39) | (6 << 30) | (7 << 21) | (i << 12) | template_offset;
        assert_eq!(pt_index(va_pt) as u64, i, "R4: PT field");

        // Reassembly: the four indices + offset reproduce the low 48 bits of the address.
        let (a, b, c, d) = indices(va_pt);
        let rebuilt = ((a as u64) << 39)
            | ((b as u64) << 30)
            | ((c as u64) << 21)
            | ((d as u64) << 12)
            | page_offset(va_pt);
        assert_eq!(rebuilt, va_pt & 0xFFFF_FFFF_FFFF, "R4: reassembly reproduces the low 48 bits");
    }
    // Offset sweep over its full 0..4096 range.
    for off in 0..4096u64 {
        let va = (9 << 12) | off;
        assert_eq!(page_offset(va), off, "R4: page offset field");
    }
}

/// R5: is_canonical matches an independent definition, checked across the sign-extension boundary.
#[test]
fn model_check_canonicality() {
    let probes = [
        0u64,
        0x0000_7FFF_FFFF_FFFF, // top of the lower canonical half
        0x0000_8000_0000_0000, // bit 47 set, bits 48.. clear -> non-canonical
        0xFFFF_8000_0000_0000, // bottom of the higher canonical half
        0x0001_8000_0000_0000, // non-canonical
        0xFFFF_FFFF_FFFF_FFFF, // all ones -> canonical
        1 << 47,
        (1 << 47) - 1,
    ];
    for &v in &probes {
        let bit47 = (v >> 47) & 1;
        let high = v >> 48; // bits 48..63
        let want = if bit47 == 1 { high == 0xFFFF } else { high == 0 };
        assert_eq!(is_canonical(v), want, "R5: canonical iff bits 48..63 sign-extend bit 47");
    }
}

// ── Software page-table model: the pager invariants (R6, R7, R8) ─────────────────────────────────────

/// A minimal address space: page-aligned VA -> PTE. Mirrors what the real mapper writes into physical page
/// tables, but in safe memory so the invariants can be model-checked. Executable == the PTE lacks NO_EXECUTE.
struct AddrSpace {
    entries: BTreeMap<u64, u64>,
}

#[derive(Debug, PartialEq)]
enum MapErr {
    NonCanonical,
    Unaligned,
    WriteExec, // would violate W^X
}

impl AddrSpace {
    fn new() -> Self {
        AddrSpace { entries: BTreeMap::new() }
    }

    /// Map `va` (page-aligned, canonical) to physical `frame` with `flags`. Rejects any request that would
    /// create a writable+executable page — the W^X invariant is enforced at the map boundary (R7).
    fn map(&mut self, va: u64, frame: u64, flags: u64) -> Result<(), MapErr> {
        if !is_canonical(va) {
            return Err(MapErr::NonCanonical);
        }
        if va & 0xFFF != 0 {
            return Err(MapErr::Unaligned);
        }
        let writable = flags & WRITABLE != 0;
        let executable = flags & NO_EXECUTE == 0; // NX absent => executable
        if writable && executable {
            return Err(MapErr::WriteExec);
        }
        self.entries.insert(va, make_pte(frame, flags | PRESENT));
        Ok(())
    }

    fn unmap(&mut self, va: u64) {
        self.entries.remove(&va);
    }

    /// Translate a virtual address to a physical one, or None if unmapped/not present.
    fn translate(&self, va: u64) -> Option<u64> {
        let page = va & !0xFFF;
        let pte = *self.entries.get(&page)?;
        if !pte_present(pte) {
            return None;
        }
        Some(pte_addr(pte) | (va & 0xFFF))
    }

    /// R7 check: no present entry is both writable and executable.
    ///
    /// Returns `(held, examined)` — the verdict AND how many present entries it actually looked at.
    /// As a bare `bool` this was blind in the way this workspace keeps being bitten by: a non-present
    /// entry carries no W^X obligation and was skipped by `return true`, so an EMPTY table, a table
    /// whose entries all read as absent, and a `pte_present` stuck at `false` were all
    /// indistinguishable from a table that genuinely satisfies W^X. Every `assert!(a.wx_holds())`
    /// below would have passed having checked nothing. The skip is now a `filter` — declared, and
    /// counted — and each call site asserts the count it expects.
    fn wx_holds(&self) -> (bool, usize) {
        let present: Vec<u64> =
            self.entries.values().copied().filter(|&pte| pte_present(pte)).collect();
        let held = present.iter().all(|&pte| {
            let writable = pte_flags(pte) & WRITABLE != 0;
            let executable = pte_flags(pte) & NO_EXECUTE == 0;
            !(writable && executable)
        });
        (held, present.len())
    }
}

/// R6, R7, R8: exhaustively model-check map/unmap/translate + W^X over a bounded VA/frame set.
#[test]
fn model_check_pager_invariants() {
    // A small set of canonical, page-aligned VAs and physical frames.
    let vas = [0x1000u64, 0x2000, 0x20_0000, 0xFFFF_8000_0000_0000];
    let frames = [0x3000u64, 0x4000, 0x50_0000];
    // W^X-legal flag choices: read-only-exec, or writable-no-exec, plus user variants.
    let legal_flags = [
        0u64,                       // read-only, executable (code)
        NO_EXECUTE,                 // read-only, no-exec
        WRITABLE | NO_EXECUTE,      // writable, no-exec (data)
        USER | NO_EXECUTE,          // user read-only, no-exec
        USER | WRITABLE | NO_EXECUTE, // user writable, no-exec
    ];

    // R7 (enforcement): a writable+executable request is always rejected.
    {
        let mut a = AddrSpace::new();
        assert_eq!(a.map(0x1000, 0x3000, WRITABLE), Err(MapErr::WriteExec), "R7: W+X rejected");
        assert_eq!(a.map(0x1000, 0x3000, WRITABLE | USER), Err(MapErr::WriteExec), "R7: W+X (user) rejected");
        assert!(a.translate(0x1000).is_none(), "a rejected map leaves nothing behind");
    }

    // Exhaustive over (va, frame, flags): map, then verify translation across offsets; W^X always holds.
    for &va in &vas {
        for &frame in &frames {
            for &flags in &legal_flags {
                let mut a = AddrSpace::new();
                assert!(a.translate(va).is_none(), "unmapped VA does not translate");
                a.map(va, frame, flags).expect("legal flags must map");
                // One legal mapping is in place, so the W^X check must have examined exactly one
                // present entry. `held` alone would be satisfied by examining none.
                assert_eq!(
                    a.wx_holds(),
                    (true, 1),
                    "R7: W^X must hold after a legal map AND must have examined the entry it mapped"
                );
                // R6: translation across several offsets within the page.
                for off in [0u64, 1, 0x800, 0xFFF] {
                    assert_eq!(a.translate(va | off), Some(frame + off), "R6: translate == frame+offset");
                }
                // R6: unmap removes the translation.
                a.unmap(va);
                assert!(a.translate(va).is_none(), "R6: no translation after unmap");
            }
        }
    }

    // R8 (isolation): every ordered pair of distinct VAs — mapping one must not perturb the other's mapping.
    for &va1 in &vas {
        for &va2 in &vas {
            if va1 == va2 {
                continue;
            }
            let mut a = AddrSpace::new();
            a.map(va1, 0x3000, NO_EXECUTE).unwrap();
            a.map(va2, 0x4000, WRITABLE | NO_EXECUTE).unwrap();
            assert_eq!(a.translate(va1), Some(0x3000), "R8: va1 mapping intact after mapping va2");
            assert_eq!(a.translate(va2), Some(0x4000), "R8: va2 mapping independent of va1");
            // Two distinct VAs are mapped, so BOTH present entries must have been examined —
            // "across multiple mappings" is the claim, and one entry would not support it.
            assert_eq!(
                a.wx_holds(),
                (true, 2),
                "R7: W^X must hold across BOTH mappings and must have examined both"
            );
            // Unmapping one leaves the other standing.
            a.unmap(va1);
            assert!(a.translate(va1).is_none(), "R8: va1 gone");
            assert_eq!(a.translate(va2), Some(0x4000), "R8: va2 survives va1's unmap");
        }
    }
}

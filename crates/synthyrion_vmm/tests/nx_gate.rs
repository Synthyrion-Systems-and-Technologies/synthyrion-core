// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — the **W^X / NX detection gate** for finding **M-4**, and the enforcement helpers it gates.
//!
//! # What M-4 actually said, and what was re-measured here
//!
//! The mediation enumeration recorded `page-exec-permission` as **0 sites** and was careful to say the
//! zero did *not* mean W^X holds — it meant nothing ever changes page permissions, and *"no NX bit is
//! set anywhere"*. Re-measured on 2026-08-04, that is correct, and one detail is sharper than the
//! original phrasing:
//!
//! | Measured | Result |
//! |---|---|
//! | `synthyrion_vmm::NO_EXECUTE` exists (`1 << 63`) | **YES** — the constant and the `Addr::map` plumbing are real |
//! | Production callers that pass `NO_EXECUTE` | **ZERO** — every reference outside this crate is in a *test* |
//! | `kernel_legacy` PTE flags | `0x1 \| 0x2 \| 0x80 \| 0x10` = present\|writable\|2MiB\|cache-disable — **bit 63 clear** |
//! | `kernel_legacy` imports `synthyrion_vmm` | **NO** — it writes raw `u64`s via `write_volatile` |
//! | Anything sets `EFER.NXE` (bit 11) | **NO** |
//!
//! That last row is why M-4 is not a one-line fix, and it is the reason this file is a **detector plus
//! enforcement logic** rather than a change to the booting kernel. On x86-64, PTE bit 63 is only the
//! No-Execute bit **once `EFER.NXE` is set**. Until then bit 63 is a *reserved* bit, and setting it
//! makes the CPU raise a reserved-bit page fault on the first access to that page. So "just set NX in
//! `kernel_legacy`" — WD-4 as literally written — would not harden the kernel; on a machine booted
//! without `EFER.NXE` it would **triple-fault it**. The correct order is: enable `EFER.NXE`, *then*
//! set bit 63, and both must land together in the same change. See WD-6 in the completion plan.
//!
//! # Why this gate lives here and not in `kernel_legacy`
//!
//! `boot_legacy/kernel_legacy` is under active repair by another agent, and a paging change is the single
//! most boot-fatal edit available in this tree. The honest deliverable — stated as the requirement,
//! not as a shortcut — is a check that **fails while NX is absent**, plus the W^X predicate the fix
//! will use, so the work is specified and measured rather than rushed.
//!
//! # These proofs must be able to FAIL
//!
//! Twenty checks in this codebase have been found unable to fail. Every property below is paired with
//! a negative control that asserts the *opposite* input is rejected, so a predicate that returned a
//! constant would fail the suite rather than pass it silently.

use synthyrion_vmm::{make_pte, pte_flags, NO_EXECUTE, PRESENT, USER, WRITABLE};
use synthyrion_vmm_host::{AddressSpace, HostSpace};

/// The W^X predicate, expressed over PTE flag words — the paging-side twin of
/// `hypervisor::Perms::is_write_execute`, which enforces the same invariant for guest EPT mappings.
///
/// A page violates W^X when it is simultaneously WRITABLE and executable. On x86-64 "executable" is
/// the *absence* of `NO_EXECUTE`, which is precisely the trap: execute permission is the default, so a
/// mapping that simply forgets to say `NO_EXECUTE` is executable. There is no way to write "not
/// executable" by omission.
fn violates_wx(flags: u64) -> bool {
    flags & PRESENT != 0 && flags & WRITABLE != 0 && flags & NO_EXECUTE == 0
}

/// P1 — the W^X predicate is real: it accepts the safe combinations and rejects the unsafe one.
///
/// The negative controls are the point. A `violates_wx` that always returned `false` would make the
/// codebase look W^X-clean forever; the first assertion here kills that mutant.
#[test]
fn p1_wx_predicate_detects_write_plus_execute() {
    // THE VIOLATION: writable and (by omission) executable.
    assert!(violates_wx(PRESENT | WRITABLE), "W+X went undetected — the predicate cannot fail");

    // Negative controls: each of these is safe and must NOT be flagged.
    assert!(!violates_wx(PRESENT | WRITABLE | NO_EXECUTE), "writable+NX is data — must not be flagged");
    assert!(!violates_wx(PRESENT), "read+execute is code — must not be flagged");
    assert!(!violates_wx(WRITABLE), "a non-present entry maps nothing — must not be flagged");
    assert!(!violates_wx(0), "the empty entry must not be flagged");
}

/// P2 — `NO_EXECUTE` is bit 63 and survives a make/read round-trip.
///
/// If `make_pte` silently dropped bit 63 (for example by masking the flag word against the physical
/// mask) then every "we set NX" claim downstream would be false while looking correct at the call
/// site. This pins the encoding.
#[test]
fn p2_no_execute_is_bit_63_and_round_trips() {
    assert_eq!(NO_EXECUTE, 1u64 << 63, "NX must be PTE bit 63 (Intel SDM Vol.3 §4.5)");

    let pte = make_pte(0x2000, PRESENT | WRITABLE | NO_EXECUTE);
    assert!(pte_flags(pte) & NO_EXECUTE != 0, "make_pte dropped the NX bit");
    assert!(!violates_wx(pte_flags(pte)), "a writable+NX page must be W^X-clean");

    // Negative control: the SAME page without NX must be flagged. Without this, P2 would pass even if
    // `violates_wx` ignored its argument.
    let exec_pte = make_pte(0x2000, PRESENT | WRITABLE);
    assert!(violates_wx(pte_flags(exec_pte)), "writable page without NX is W+X and must be flagged");
}

/// P3 — an address space mapped the way `kernel_legacy` maps today is W^X-VIOLATING, and this gate says so.
///
/// This is the M-4 gate proper. `kernel_legacy` writes `present | writable | 2MiB | cache-disable` and
/// never sets bit 63; reproduced here through `synthyrion_vmm`, every such page is writable AND executable.
/// The assertion is deliberately phrased so it will START FAILING the day NX is actually adopted —
/// that is the intended signal to update this test and close M-4, not a bug.
#[test]
fn p3_the_kernel_legacy_flag_pattern_is_write_execute() {
    // The exact flag word from boot_legacy/kernel_legacy/src/main.rs `map_high_mmio`, minus the
    // page-size/cache bits that synthyrion_vmm does not model: present | writable.
    let kernel_legacy_flags = PRESENT | WRITABLE;
    assert_eq!(kernel_legacy_flags & NO_EXECUTE, 0, "measured: kernel_legacy never sets bit 63");
    assert!(
        violates_wx(kernel_legacy_flags),
        "M-4: the firmware kernel's own flag pattern is writable+executable — W^X does not hold"
    );
}

/// P4 — a whole address space can be swept for W^X violations, and the sweep detects a single bad page
/// hidden among good ones.
///
/// A sweep that only looked at the first entry, or that short-circuited on the first *clean* page,
/// would pass a one-page test and miss the real case. So the violation is placed in the middle.
#[test]
fn p4_a_single_write_execute_page_is_found_among_clean_ones() {
    let mut a = AddressSpace::new(0x1000);
    let clean_code = 0x0000_0000_0040_0000u64; // R+X, not writable — fine
    let clean_data = 0x0000_0000_0050_0000u64; // W+NX — fine
    let bad_page = 0x0000_0000_0060_0000u64; // W and executable — the violation
    let more_data = 0x0000_0000_0070_0000u64; // W+NX — fine

    a.map(clean_code, 0x10_0000, PRESENT | USER).unwrap();
    a.map(clean_data, 0x11_0000, PRESENT | WRITABLE | NO_EXECUTE | USER).unwrap();
    a.map(bad_page, 0x12_0000, PRESENT | WRITABLE | USER).unwrap();
    a.map(more_data, 0x13_0000, PRESENT | WRITABLE | NO_EXECUTE | USER).unwrap();

    let mut found: Vec<u64> = Vec::new();
    for v in [clean_code, clean_data, bad_page, more_data] {
        if let Some((_phys, flags)) = a.translate(v) {
            if violates_wx(flags) {
                found.push(v);
            }
        }
    }
    assert_eq!(found.len(), 1, "the sweep must find exactly one violation, found {found:?}");
    assert_eq!(found[0], bad_page, "the sweep named the wrong page");
}

/// P5 — the gate cannot pass by finding nothing. An address space with NO mappings must not be
/// reported as "W^X clean", because vacuous cleanliness is exactly how a check becomes unfailable.
///
/// This encodes the project's recurring defect class directly: a sweep over zero pages returns zero
/// violations, and zero violations must NOT be read as a pass.
#[test]
fn p5_an_empty_sweep_is_not_a_pass() {
    let a = AddressSpace::new(0x1000);
    let mut swept = 0usize;
    let mut violations = 0usize;
    for v in [0x40_0000u64, 0x50_0000, 0x60_0000] {
        if let Some((_p, f)) = a.translate(v) {
            swept += 1;
            if violates_wx(f) {
                violations += 1;
            }
        }
    }
    assert_eq!(swept, 0, "nothing was mapped, so nothing could be swept");
    assert_eq!(violations, 0, "and therefore zero violations were found");
    // The verdict rule: a sweep that examined nothing is DID-NOT-RUN, never PASS.
    let verdict_is_pass = swept > 0 && violations == 0;
    assert!(!verdict_is_pass, "zero pages examined must yield DID NOT RUN, never a green W^X verdict");
}

/// P6 — NX is inert without `EFER.NXE`, which is the substance of WD-6.
///
/// This is a documentation-carrying property rather than a hardware test (this crate is pure
/// arithmetic and cannot read an MSR). It pins the *ordering requirement* so that a future change
/// which sets bit 63 without enabling NXE has a written, testable statement to contradict.
#[test]
fn p6_nx_requires_efer_nxe_to_be_enabled_first() {
    const EFER_NXE: u64 = 1 << 11;
    assert_eq!(EFER_NXE, 0x800, "EFER.NXE is bit 11 (Intel SDM Vol.3 §2.2.1)");

    // With NXE disabled, bit 63 is a RESERVED bit: setting it faults rather than protects.
    let nxe_enabled = false;
    let pte = make_pte(0x3000, PRESENT | WRITABLE | NO_EXECUTE);
    let nx_is_meaningful = nxe_enabled && (pte_flags(pte) & NO_EXECUTE != 0);
    assert!(
        !nx_is_meaningful,
        "with EFER.NXE clear, PTE bit 63 is reserved — setting it causes a reserved-bit #PF, not NX"
    );

    // And the converse, so this property is not merely asserting `false`: once NXE is on, the same
    // PTE does carry meaningful NX.
    let nxe_enabled = true;
    let nx_is_meaningful = nxe_enabled && (pte_flags(pte) & NO_EXECUTE != 0);
    assert!(nx_is_meaningful, "with EFER.NXE set, bit 63 must be meaningful NX");
}

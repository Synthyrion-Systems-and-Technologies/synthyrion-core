// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SEL4-PARITY, IOMMU rows (lane VALPARITY-N, 2026-10-19): the SYNTHYRION counterparts of sel4test's IOPT0001-0011 (the x86 VT-d / IOPT half; the ARM SMMU
//! variants are N/A-HW). Each test names the sel4test id whose PROPERTY it checks (id and title are facts; no sel4test code is used) and drives the real
//! second-level table builder (`iommu::vtd::Tables`) and the reference walker (`model_translate`) that the hardware walk is checked against.
//!
//! Only this test file was added: the kernel lane is changing `src/` (per-domain VT-d windows) and these tests use the public builder API only.
#![forbid(unsafe_code)]

use iommu::vtd::{model_translate, BuildError, Fault, Tables, Width};

const BASE: u64 = 0x10_0000;
const BUS: u8 = 0;
const DEVFN: u8 = 0x18;

fn pool() -> Vec<u8> {
    vec![0u8; 32 * 4096]
}

fn translate(t: &Tables<'_>, root: u64, iova: u64, write: bool) -> Result<u64, Fault> {
    model_translate(t.bytes(), BASE, t.root(), BUS, DEVFN, iova, write).inspect_err(|_| {
        let _ = root;
    })
}

/// **IOPT0004 / IOPT0008 / IOPT0011 -- an I/O virtual page maps to ONE frame; mapping it to a different frame, or with different rights, is refused and
/// the first mapping is unchanged; re-stating the identical mapping is accepted (idempotent).** The refused attempt must not disturb a neighbour page
/// that shares its page table.
/// Planted fault: the builder overwrites an occupied leaf instead of refusing -> the translation changes and the Conflict assertion goes RED.
#[test]
fn iopt0004_a_mapped_iova_cannot_be_remapped_to_another_frame_or_other_rights_and_nothing_else_moves() {
    let mut mem = pool();
    let mut t = Tables::new(&mut mem, BASE, Width::Bits48).unwrap();
    let d = t.new_domain_root().unwrap();
    t.map(d, 0x20_0000, 0x7000_0000, true).unwrap();
    t.map(d, 0x20_1000, 0x7000_1000, false).unwrap(); // a neighbour in the same last-level table
    t.attach(BUS, DEVFN, 1, d).unwrap();

    assert_eq!(t.map(d, 0x20_0000, 0x7000_0000, true), Ok(()), "the identical mapping again is idempotent");
    assert_eq!(t.map(d, 0x20_0000, 0x8000_0000, true), Err(BuildError::Conflict), "another frame for the same page is refused");
    assert_eq!(t.map(d, 0x20_0000, 0x7000_0000, false), Err(BuildError::Conflict), "other rights for the same page are refused");

    assert_eq!(translate(&t, d, 0x20_0123, true), Ok(0x7000_0123), "the first mapping is exactly as it was");
    assert_eq!(translate(&t, d, 0x20_1000, false), Ok(0x7000_1000), "and so is the neighbour");
    assert_eq!(translate(&t, d, 0x20_1000, true), Err(Fault::WriteDenied), "with its read-only right intact");
}

/// **IOPT0009 -- page tables of different mappings do not overlap: adjacent pages share their table, distant pages get their own, and two domains never
/// share one.** Two pages in one 2 MiB region cost exactly one extra table page for the second map (none); a page in another 1 GiB region costs new
/// tables; a second domain's tables are disjoint from the first's (an iova mapped in A is a fault in B).
/// Planted fault: the builder reuses a table across domains (the second domain's root is the first's) -> the isolation assertion goes RED.
#[test]
fn iopt0009_tables_are_shared_only_where_they_should_be_and_never_between_domains() {
    let mut mem = pool();
    let mut t = Tables::new(&mut mem, BASE, Width::Bits48).unwrap();
    let a = t.new_domain_root().unwrap();
    let b = t.new_domain_root().unwrap();
    assert_ne!(a, b, "two domains have two roots");

    let u0 = t.used_pages();
    t.map(a, 0x20_0000, 0x7000_0000, true).unwrap();
    let first = t.used_pages() - u0;
    t.map(a, 0x20_1000, 0x7000_1000, true).unwrap();
    assert_eq!(t.used_pages() - u0, first, "the second page of the same 2 MiB region reuses the table the first built");
    t.map(a, 0x4000_0000, 0x7000_2000, true).unwrap();
    assert!(t.used_pages() - u0 > first, "a page in another 1 GiB region needs tables of its own");

    t.map(b, 0x20_0000, 0x9000_0000, true).unwrap();
    t.attach(BUS, DEVFN, 1, a).unwrap();
    t.attach(BUS, 0x20, 2, b).unwrap();
    assert_eq!(model_translate(t.bytes(), BASE, t.root(), BUS, DEVFN, 0x20_0000, true), Ok(0x7000_0000));
    assert_eq!(model_translate(t.bytes(), BASE, t.root(), BUS, 0x20, 0x20_0000, true), Ok(0x9000_0000), "the same iova in B reaches B's own frame");
    assert_eq!(model_translate(t.bytes(), BASE, t.root(), BUS, 0x20, 0x20_1000, true), Err(Fault::WriteDenied), "A's second page is not visible in B");
}

/// **IOPT0001 -- basic mapping (every right, both directions, the offset carried, beyond-width refused).** A read-write page allows both; the offset
/// within the page is carried; an address past the unit's width is BeyondWidth, not a silent wrap onto a low page.
/// Planted fault: the width check is dropped in the walker -> the beyond-width address wraps and the last assertion goes RED.
#[test]
fn iopt0001_a_basic_mapping_translates_both_directions_and_an_address_past_the_width_is_refused() {
    let mut mem = pool();
    let mut t = Tables::new(&mut mem, BASE, Width::Bits39).unwrap();
    let d = t.new_domain_root().unwrap();
    t.map(d, 0x1000, 0x6000_0000, true).unwrap();
    t.attach(BUS, DEVFN, 1, d).unwrap();
    assert_eq!(translate(&t, d, 0x1abc, true), Ok(0x6000_0abc));
    assert_eq!(translate(&t, d, 0x1abc, false), Ok(0x6000_0abc));
    assert_eq!(translate(&t, d, (1u64 << 39) + 0x1000, false), Err(Fault::BeyondWidth), "an address past a 39-bit width must not alias the low page");
}

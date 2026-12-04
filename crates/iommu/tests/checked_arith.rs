// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! **Checked arithmetic in the IOMMU table builders and models** (lane KERNEL-IOMMU, 2026-10-25; the kernel-math census rows of the `iommu` crate that were BLOCKED by an
//! overflow assert): every sum, product and difference on an address, an offset or a page count is `checked_*` and REFUSES, never wraps and never saturates; a
//! table pointer that leaves the pool is `BadAddress`; the models of the hardware walk read outside their memory as "not present".
//!
//! Each test uses an input at which the OLD code panicked (debug) or wrapped (release), and a base address chosen so that a WRAPPED result would land INSIDE the
//! pool: a plant that turns the refusal into `wrapping_*` therefore changes the answer instead of failing the same way. Planted faults (each line carries
//! `SYNTHYRION-PROBE-PLANTED`; `90_support/parity/sel4test/plants_iommu_checked.py` runs them) turn the named test RED.

use core::cell::{Cell, RefCell};
use iommu::amdvi;
use iommu::guestdom::{GuestDomError, GuestDomains};
use iommu::vtd::{self, BuildError, Fault, Tables, Width};

const PAGE: usize = 4096;

fn vtd_tables_at_zero(mem: &mut [u8]) -> Tables<'_> {
    Tables::new(mem, 0, Width::Bits39).expect("a pool at physical address 0 is a pool")
}

/// A pool whose END does not fit a physical address, and a `resume` that claims more pages than a `usize` can count, are `BadPool`; a product that wraps to a small
/// number must not pass as "the pool holds that many pages" (2^52 + 1 pages of 4 KiB wrap to exactly one page).
/// Planted faults: `Tables::new` / `resume` end check removed; `used_pages * PAGE` as `wrapping_mul`.
#[test]
fn a_pool_that_overflows_the_address_space_or_the_page_count_is_bad_pool() {
    let mut mem = vec![0u8; 2 * PAGE];
    assert!(matches!(Tables::new(&mut mem, 0xFFFF_FFFF_FFFF_F000, Width::Bits39), Err(BuildError::BadPool)), "base + len does not fit");
    assert!(matches!(Tables::resume(&mut mem, 0xFFFF_FFFF_FFFF_F000, Width::Bits39, 1, 0xFFFF_FFFF_FFFF_F000), Err(BuildError::BadPool)), "resume: base + len does not fit");
    let huge_pages = (1usize << 52) + 1; // x 4096 wraps to 4096
    assert!(matches!(Tables::resume(&mut mem, 0, Width::Bits39, huge_pages, 0), Err(BuildError::BadPool)), "a page count whose byte size wraps");
    // and the honest cases still work
    assert!(Tables::new(&mut mem, 0, Width::Bits39).is_ok());
    assert!(Tables::resume(&mut mem, 0, Width::Bits39, 1, 0).is_ok());
}

/// A second-level table pointer that is outside the pool, or whose entry address does not fit, is `BadAddress`, with NOTHING allocated: the old code indexed the
/// pool slice with it. With the pool at physical 0 a WRAPPED entry address would land in the root page and succeed.
/// Planted faults: `slot_at` with `wrapping_*`; `get64` / `put64` outside the pool answering 0 / Ok.
#[test]
fn a_table_pointer_outside_the_pool_is_bad_address_and_allocates_nothing() {
    let mut mem = vec![0u8; 8 * PAGE];
    let mut t = vtd_tables_at_zero(&mut mem);
    let dom = t.new_domain_root().expect("a domain root");
    let used = t.used_pages();
    let far = u64::MAX - 7;
    // top-level index 5 -> entry address far + 40 overflows
    assert_eq!(t.map(far, 5 << 30, 0x1000, true), Err(BuildError::BadAddress), "an entry address that overflows");
    assert_eq!(t.map(0x1000_0000, 0x1000, 0x2000, true), Err(BuildError::BadAddress), "a table above the pool");
    assert_eq!(t.unmap(far, 5 << 30), Err(BuildError::BadAddress), "unmap: an entry address that overflows");
    assert_eq!(t.unmap(0x1000_0000, 0x1000), Err(BuildError::BadAddress), "unmap: a table above the pool");
    assert_eq!(t.used_pages(), used, "a refused map allocated nothing");
    // the honest domain still works
    t.map(dom, 0x20_0000, 0x7000_0000, true).expect("map");
    assert_eq!(t.unmap(dom, 0x20_0000), Ok(0x7000_0000));
}

/// `map_identity` / `map` with the leaf level validated before any shift: an identity map of an unaligned or too-high range is refused by the address checks.
/// (The `checked_sub` / `checked_add` inside the loop guard a state `map_at`'s address check already makes unreachable; they are defence in depth and carry no plant.)
#[test]
fn identity_mapping_a_range_above_the_width_is_refused_not_wrapped() {
    let mut mem = vec![0u8; 8 * PAGE];
    let mut t = vtd_tables_at_zero(&mut mem);
    let dom = t.new_domain_root().expect("a domain root");
    assert_eq!(t.map_identity(dom, 0xFFFF_FFFF_FFFF_F000, u64::MAX, true, 0), Err(BuildError::BadAddress));
    assert_eq!(t.map_identity(dom, (1 << 39) - PAGE as u64, (1 << 39) + PAGE as u64, true, 0), Err(BuildError::BadAddress), "the second page is beyond the 39-bit width");
}

/// The VT-d model of the hardware walk reads memory it was not given as "not present": a root pointer whose entry address overflows (and WRAPS to a present entry at
/// physical 0 in this memory) is `RootNotPresent`, not a panic and not a walk through the wrapped entry.
/// Planted fault: `slot_at` with `wrapping_*` (shared with the builder); `model_rd` answering the wrapped entry.
#[test]
fn the_vtd_model_reads_outside_its_memory_as_not_present() {
    let mut mem = vec![0u8; 4 * PAGE];
    // a PRESENT root entry at physical 0 (P bit + a context-table pointer at page 1)
    mem[0..8].copy_from_slice(&(PAGE as u64 | 1).to_le_bytes());
    let root = u64::MAX - 15; // root + bus 1 * 16 wraps to 0
    assert_eq!(vtd::model_translate(&mem, 0, root, 1, 0, 0x1000, false), Err(Fault::RootNotPresent), "the wrapped entry is not the root entry");
    assert_eq!(vtd::model_translate(&mem, 0, 0x1000_0000, 0, 0, 0x1000, false), Err(Fault::RootNotPresent), "a root outside the memory");
}

/// The AMD-Vi model: a device-table size whose byte count overflows a `u64` covers no device (`NoDevice`), instead of wrapping to a huge table that "covers"
/// everything. With `dt_pages = usize::MAX` the product wraps to 0xFFFF_FFFF_FFFF_F000.
/// Planted fault: `checked_mul` as `wrapping_mul` in `amdvi::model_translate`.
#[test]
fn the_amdvi_model_refuses_a_device_table_size_that_overflows() {
    let mem = vec![0u8; 8 * PAGE];
    assert_eq!(amdvi::model_translate(&mem, 0, usize::MAX, 3, 0x1000, false), Err(amdvi::Fault::NoDevice));
    // a device inside a real table is still looked up (a zeroed entry has V=0: the DMA passes through untranslated)
    assert_eq!(amdvi::model_translate(&mem, 0, 2, 3, 0x1000, false), Ok(0x1000));
}

/// A guest frame at the very top of the address space: `hpa + PAGE` does not fit, so it cannot be proven clear of the protected ranges and is `Protected`; the old
/// code overflowed here.
/// Planted fault: the `else { return true }` as `return false`.
#[test]
fn a_frame_whose_end_overflows_is_protected() {
    let mut mem = vec![0u8; 8 * PAGE];
    let tables = Tables::new(&mut mem, 0x10_0000, Width::Bits39).expect("tables");
    let mut g = GuestDomains::new(tables, &[]);
    g.create_guest(1).expect("guest");
    assert_eq!(g.map(1, 0, 0xFFFF_FFFF_FFFF_F000, true), Err(GuestDomError::Protected));
    assert_eq!(g.map(1, 0, 0x20_0000, true), Ok(()), "an ordinary frame is still given");
}

/// A mock unit for the event log: only the event head/tail/status registers matter here.
struct EventUnit {
    regs: RefCell<std::collections::BTreeMap<u32, u64>>,
    writes: Cell<u32>,
}

impl amdvi::Regs64 for EventUnit {
    fn read64(&self, off: u32) -> u64 {
        self.regs.borrow().get(&off).copied().unwrap_or(0)
    }
    fn write64(&self, off: u32, v: u64) {
        self.writes.set(self.writes.get() + 1);
        self.regs.borrow_mut().insert(off, v);
    }
}

/// `drain_events` hands out only WHOLE 16-byte entries: a log memory that ends in the middle of the head entry yields no event for it (and the head still moves),
/// and entry bytes are decoded little-endian in order.
/// Planted faults: a partial entry decoded as if whole; the byte order inside a dword changed.
#[test]
fn drain_events_decodes_whole_entries_only_and_in_byte_order() {
    let unit = EventUnit { regs: RefCell::new(std::collections::BTreeMap::new()), writes: Cell::new(0) };
    // two entries pending: head 0, tail 2 entries (register bits 18:4)
    unit.regs.borrow_mut().insert(amdvi::REG_EVT_TAIL, 2 * 16);
    let evt: Vec<Cell<u8>> = (0..32usize).map(|i| Cell::new(i as u8 + 1)).collect();
    let events = amdvi::drain_events(&unit, &evt);
    assert_eq!(events.len(), 2);
    assert_eq!(events[0].raw, [0x0403_0201, 0x0807_0605, 0x0C0B_0A09, 0x100F_0E0D], "bytes 1..16, little endian, in order");
    assert_eq!(events[1].raw[0], 0x1413_1211);
    // a log memory cut in the middle of the second entry: only the first is whole
    let unit = EventUnit { regs: RefCell::new(std::collections::BTreeMap::new()), writes: Cell::new(0) };
    unit.regs.borrow_mut().insert(amdvi::REG_EVT_TAIL, 2 * 16);
    let events = amdvi::drain_events(&unit, &evt[..24]);
    assert_eq!(events.len(), 1, "the half entry is not an event");
    assert_eq!(unit.regs.borrow().get(&amdvi::REG_EVT_HEAD).copied(), Some(32), "the head still moved past both entries");
}

/// `resume` checks the END OF THE POOL as well as the end of the part claimed in use: a pool of two pages at `0xFFFF_FFFF_FFFF_E000` has one page that fits and an end that
/// does not. And a table pointer BELOW the pool is `BadAddress` (the pool at 0 above cannot have one).
/// Planted faults: the `resume` end check as `wrapping_add`; `get64` answering 0 for an address below the pool.
#[test]
fn a_pool_end_that_overflows_with_part_of_it_in_use_and_a_table_below_the_pool_are_refused() {
    let mut mem = vec![0u8; 2 * PAGE];
    let top = 0xFFFF_FFFF_FFFF_E000u64;
    assert!(matches!(Tables::resume(&mut mem, top, Width::Bits39, 1, top), Err(BuildError::BadPool)), "the claimed page fits, the pool end does not");
    let mut mem = vec![0u8; 8 * PAGE];
    let mut t = Tables::new(&mut mem, 0x10_0000, Width::Bits39).expect("tables");
    let used = t.used_pages();
    assert_eq!(t.map(0x1000, 0x1000, 0x2000, true), Err(BuildError::BadAddress), "a table below the pool");
    assert_eq!(t.used_pages(), used);
}

/// The 39-bit width ends at 2^39: an address in the upper half of the range is mapped, the first address past it is refused; and `map_identity` uses a large page only
/// where the WHOLE page lies inside the range (a range 2 MiB short of a gibibyte, and one 1 MiB long, map no byte past their end).
/// Planted faults: the 39-bit limit as 2^38; the 1 GiB / 2 MiB "fits in the remainder" tests loosened.
#[test]
fn the_width_limit_is_exact_and_large_pages_never_reach_past_the_range() {
    let mut mem = vec![0u8; 8 * PAGE];
    let mut t = vtd_tables_at_zero(&mut mem);
    let dom = t.new_domain_root().expect("a domain root");
    assert_eq!(t.map(dom, 1 << 38, 0x1000, true), Ok(()), "inside the 39-bit space");
    assert_eq!(t.map(dom, 1 << 39, 0x1000, true), Err(BuildError::BadAddress), "the first address past it");

    let base = 0x10_0000u64;
    let mut mem = vec![0u8; 24 * PAGE];
    let mut t = Tables::new(&mut mem, base, Width::Bits48).expect("tables");
    let gib = t.new_domain_root().expect("a domain root");
    let short = (1u64 << 30) - (2 << 20);
    t.map_identity(gib, 0, short, true, 3).expect("identity map, 1 GiB short of 2 MiB");
    let small = t.new_domain_root().expect("a second domain root");
    t.map_identity(small, 0, 1 << 20, true, 1).expect("identity map, 1 MiB");
    t.attach(0, 0x18, 1, gib).expect("attach");
    t.attach(0, 0x20, 2, small).expect("attach");
    let root = t.root();
    assert_eq!(vtd::model_translate(&mem, base, root, 0, 0x18, short - 1, false), Ok(short - 1), "the last byte inside the range");
    assert_eq!(vtd::model_translate(&mem, base, root, 0, 0x18, short, false), Err(Fault::ReadDenied), "the first byte past the range is NOT mapped");
    assert_eq!(vtd::model_translate(&mem, base, root, 0, 0x20, (1 << 20) - 1, false), Ok((1 << 20) - 1));
    assert_eq!(vtd::model_translate(&mem, base, root, 0, 0x20, 1 << 20, false), Err(Fault::ReadDenied), "a 1 MiB range gets no 2 MiB page");
}

/// An AMD-Vi device-table entry is rewritten in all four qwords: stale bytes in the upper two qwords of a re-used entry are zeroed by `attach`.
/// Planted fault: the fourth qword's address computed as the third's.
#[test]
fn attaching_a_device_zeroes_the_upper_qwords_of_its_entry() {
    let base = 0x40_0000u64;
    let mut mem = vec![0xFFu8; 8 * PAGE];
    let mut t = amdvi::Tables::new(&mut mem, base, 1).expect("tables");
    t.attach(2, 5, 0x20_0000).expect("attach");
    let o = 2 * 32;
    let b = t.bytes();
    assert_eq!(&b[o + 16..o + 32], &[0u8; 16], "qwords 2 and 3 are zero");
    assert_eq!(u64::from_le_bytes(b[o + 8..o + 16].try_into().expect("8 bytes")), 5, "qword 1 holds the domain id");
}

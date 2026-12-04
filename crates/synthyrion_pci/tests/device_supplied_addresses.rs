// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! THE DEVICE CHOOSES THE NUMBERS; THIS FILE IS WHERE IT IS TOLD NO.
//!
//! Every value a PCI capability walk reads is written by the device being walked. Three of them
//! become an ADDRESS a driver then performs volatile MMIO against — `bar`, `offset`, `length` —
//! and one of them steers the walk itself — `cap_next`. Until `synthyrion_pci::caps` existed the tree's
//! only walk (`synthyrion_hal::virtio_caps` / `virtio_gpu_open`) bounded none of the four:
//!
//! * `offset`/`length` went straight into `MmioRegion::new`, an `unsafe fn`, under a `SAFETY`
//!   comment claiming *"an inflated length can therefore only widen the window the device itself
//!   claimed, never escape the BAR it was read from"* — a claim nothing computed, because nothing
//!   in the tree had ever read a BAR's LENGTH.
//! * `cap_next` reached `ptr + 16` in `u8`, which is a panic in a debug build and a wrap to
//!   configuration offset `0x00` in a release one.
//!
//! Neither is reachable from QEMU: `virtio-gpu-pci` reports honest capabilities, so a boot gate can
//! only ever show the good path. The device below is the one QEMU will not be. **`hostile()` is the
//! positive control — the run in which the check must convict — and `honest()` is the negative
//! control that proves a convicting check has not simply started refusing everything.**
//!
//! `honest()`'s numbers are not invented: they are the ones SYNTHYRION's own boot read off QEMU's
//! virtio-gpu on 2026-09-09 (`virtio_gpu_serial.txt`: `BAR 0xc000000000, common 0xc000000000,
//! notify 0xc000003000 (mul 4), isr 0xc000001000`), so the negative control is the real device.

#![forbid(unsafe_code)]

use synthyrion_pci::caps::{
    bar_len_from_probe, cap_field_offset, cap_window_in_bar, memory_bar_extent, virtio_caps,
    BarExtent, ConfigWrite, WindowRefusal, CAP_ID_VENDOR, LAST_CONFIG_DWORD,
    VIRTIO_NOTIFY_CAP_LEN, VIRTIO_CAP_LEN, VIRTIO_PCI_CAP_COMMON_CFG, VIRTIO_PCI_CAP_ISR_CFG,
    VIRTIO_PCI_CAP_NOTIFY_CFG,
};
use synthyrion_pci::{Bdf, ConfigSpace};
use std::cell::RefCell;
use std::collections::HashMap;

// ── a configuration space a test can write by hand, and count reads out of ───────────────────────

/// One PCI function's 256-byte configuration header, addressed the way the bus addresses it.
///
/// `reads` records every dword offset touched, so a test can assert not only what the walk decided
/// but WHERE IT LOOKED — the u8-overflow defect is invisible in the verdict and loud in the trace.
struct FakeFn {
    dwords: RefCell<HashMap<u8, u32>>,
    reads: RefCell<Vec<u8>>,
    writes: RefCell<Vec<(u8, u32)>>,
}

/// One virtio PCI capability to lay into a [`FakeFn`], named field by field. A positional builder
/// of seven device-controlled bytes is exactly the shape in which a test silently swaps `offset`
/// for `length` and then proves the wrong thing.
#[derive(Clone, Copy)]
struct Cap {
    /// Configuration offset the capability header sits at.
    at: u8,
    /// `cap_next` — where the device points the walk after this one. 0 terminates.
    next: u8,
    /// `cap_len`, as the device reports it.
    cap_len: u8,
    /// `cfg_type` — which virtio structure this capability describes.
    cfg_type: u8,
    /// BAR index the structure lives in.
    bar: u8,
    /// Byte offset of the structure inside that BAR.
    off: u32,
    /// Byte length of the structure.
    len: u32,
}

impl FakeFn {
    fn new() -> Self {
        FakeFn {
            dwords: RefCell::new(HashMap::new()),
            reads: RefCell::new(Vec::new()),
            writes: RefCell::new(Vec::new()),
        }
    }
    fn set(&self, off: u8, v: u32) -> &Self {
        self.dwords.borrow_mut().insert(off & 0xFC, v);
        self
    }
    fn get(&self, off: u8) -> u32 {
        *self.dwords.borrow().get(&(off & 0xFC)).unwrap_or(&0)
    }
    /// A vendor-specific (virtio) capability laid out at `spec.at`.
    fn cap(&self, spec: Cap) -> &Self {
        self.set(
            spec.at,
            (CAP_ID_VENDOR as u32)
                | ((spec.next as u32) << 8)
                | ((spec.cap_len as u32) << 16)
                | ((spec.cfg_type as u32) << 24),
        );
        self.set(spec.at.wrapping_add(4), spec.bar as u32);
        self.set(spec.at.wrapping_add(8), spec.off);
        self.set(spec.at.wrapping_add(12), spec.len);
        self
    }
    fn touched(&self, off: u8) -> bool {
        self.reads.borrow().contains(&(off & 0xFC))
    }
}

impl ConfigSpace for FakeFn {
    fn read32(&self, config_address: u32) -> u32 {
        let off = (config_address & 0xFC) as u8;
        self.reads.borrow_mut().push(off);
        self.get(off)
    }
}
impl ConfigWrite for FakeFn {
    fn write32(&self, config_address: u32, value: u32) {
        let off = (config_address & 0xFC) as u8;
        self.writes.borrow_mut().push((off, value));
        self.dwords.borrow_mut().insert(off, value);
    }
}

const BDF: Bdf = Bdf { bus: 0, device: 2, function: 0 };

/// Status word bit 4 — capability list present — in the high half of the `status:command` dword.
fn with_cap_list(f: &FakeFn, first_cap: u8) -> &FakeFn {
    f.set(0x04, 0x0010_0000);
    f.set(0x34, first_cap as u32);
    f
}

/// The real QEMU virtio-gpu, as SYNTHYRION's own boot read it: BAR4 is a 64-bit prefetchable 16 KiB
/// window at 0xc000000000; common at +0, isr at +0x1000, notify at +0x3000 with multiplier 4.
fn honest() -> FakeFn {
    let f = FakeFn::new();
    with_cap_list(&f, 0x40);
    f.cap(Cap { at: 0x40, next: 0x50, cap_len: VIRTIO_CAP_LEN, cfg_type: VIRTIO_PCI_CAP_COMMON_CFG, bar: 4, off: 0x0000, len: 0x1000 });
    f.cap(Cap { at: 0x50, next: 0x60, cap_len: VIRTIO_CAP_LEN, cfg_type: VIRTIO_PCI_CAP_ISR_CFG, bar: 4, off: 0x1000, len: 0x1000 });
    f.cap(Cap { at: 0x60, next: 0x00, cap_len: VIRTIO_NOTIFY_CAP_LEN, cfg_type: VIRTIO_PCI_CAP_NOTIFY_CFG, bar: 4, off: 0x3000, len: 0x1000 });
    f.set(0x70, 4); // notify_off_multiplier at 0x60 + 16
    // BAR4, 64-bit prefetchable, 16 KiB, assigned at 0xc0_0000_0000.
    f.set(0x20, 0x0000_000C);
    f.set(0x24, 0x0000_00C0);
    f
}

/// QEMU's real BAR4 geometry, as [`memory_bar_extent`] would read it back.
const REAL_BAR: BarExtent = BarExtent { base: 0xC0_0000_0000, len: 0x4000 };

// ── the escape, and that the old code performed it ───────────────────────────────────────────────

#[test]
fn a_capability_that_names_a_window_outside_its_bar_is_refused() {
    // The device answers with an offset two gigabytes above its own BAR and a length of four
    // gigabytes. Under the pre-2026-09-09 code this became
    // `MmioRegion::new(0xc0_7f00_0000, 0xffff_ffff)` and every subsequent virtio-handshake write
    // was a volatile store into physical memory the DEVICE chose.
    let refusal = cap_window_in_bar(REAL_BAR, 0x7F00_0000, 0xFFFF_FFFF).unwrap_err();
    assert_eq!(refusal, WindowRefusal::OutsideBar);

    // What the old arithmetic produced, stated so the escape is a number and not an adjective.
    let old_base = REAL_BAR.base + 0x7F00_0000u64;
    let old_end = old_base + 0xFFFF_FFFFu64;
    assert!(old_end > REAL_BAR.base + REAL_BAR.len);
    assert!(
        old_end - (REAL_BAR.base + REAL_BAR.len) > (1u64 << 32),
        "the unbounded window ran more than 4 GiB past the end of the BAR"
    );
}

#[test]
fn a_plausible_length_with_a_moved_offset_is_still_an_escape() {
    // The sharper form: `length` is exactly what a common-configuration structure really is, so a
    // check that only looked at LENGTH would pass this. `offset` alone does the escaping.
    assert_eq!(
        cap_window_in_bar(REAL_BAR, 0x0001_0000, 0x38).unwrap_err(),
        WindowRefusal::OutsideBar
    );
}

#[test]
fn the_last_byte_of_the_bar_is_admitted_and_one_past_it_is_not() {
    // The boundary, both sides, because a bound that refuses everything is not a bound.
    assert_eq!(cap_window_in_bar(REAL_BAR, 0x3FFF, 1), Ok((REAL_BAR.base + 0x3FFF, 1)));
    assert_eq!(
        cap_window_in_bar(REAL_BAR, 0x4000, 1).unwrap_err(),
        WindowRefusal::OutsideBar
    );
    assert_eq!(cap_window_in_bar(REAL_BAR, 0, 0x4000), Ok((REAL_BAR.base, 0x4000)));
    assert_eq!(
        cap_window_in_bar(REAL_BAR, 0, 0x4001).unwrap_err(),
        WindowRefusal::OutsideBar
    );
}

#[test]
fn every_window_qemus_real_device_asks_for_is_admitted() {
    // THE NEGATIVE CONTROL. If this ever fails, the bound above has started refusing the machine
    // SYNTHYRION actually boots on, and the refusal is the bug.
    for (name, off, len) in [("common", 0x0000u32, 0x1000u32), ("isr", 0x1000, 0x1000), ("notify", 0x3000, 0x1000)] {
        let w = cap_window_in_bar(REAL_BAR, off, len);
        assert_eq!(w, Ok((REAL_BAR.base + off as u64, len as u64)), "{name} was refused");
    }
}

#[test]
fn a_zero_length_structure_is_refused_by_its_own_name() {
    assert_eq!(cap_window_in_bar(REAL_BAR, 0, 0).unwrap_err(), WindowRefusal::ZeroLength);
}

#[test]
fn an_offset_that_overflows_the_address_space_is_refused() {
    let top = BarExtent { base: u64::MAX - 0x10, len: u64::MAX };
    assert_eq!(
        cap_window_in_bar(top, 0x1000, 4).unwrap_err(),
        WindowRefusal::AddressOverflow
    );
}

// ── the u8 overflow in the walk ──────────────────────────────────────────────────────────────────

#[test]
fn a_capability_pointer_near_the_end_of_the_header_cannot_run_off_it() {
    // `cap_next` is masked with 0xFC, so 0xFC is a value a device can present. `0xFC + 16` is the
    // read the old walk performed in `u8`.
    assert_eq!(cap_field_offset(0xFC, 0), Some(0xFC));
    for field in [4u8, 8, 12, 16] {
        assert_eq!(cap_field_offset(0xFC, field), None, "0xFC + {field} must not be a config offset");
    }
    // The highest pointer for which the whole 20-byte notify capability fits.
    assert_eq!(cap_field_offset(0xEC, 16), Some(LAST_CONFIG_DWORD));
    assert_eq!(cap_field_offset(0xF0, 16), None);
    // And the representable-but-past-the-end band, which a plain `checked_add` would admit.
    assert_eq!(cap_field_offset(0xFD, 0), None);
    assert_eq!(cap_field_offset(0xF9, 4), None);
}

#[test]
fn a_walk_over_a_capability_at_the_end_of_the_header_reads_nothing_past_it() {
    // THE POSITIVE CONTROL FOR THE OVERFLOW. A device places its only virtio capability at 0xFC.
    // The old walk read 0xFC + 4/8/12 — in release, offsets 0x00, 0x04 and 0x08, i.e. the
    // vendor/device ID, the status/command word and the class code — and reported them as `bar`,
    // `offset` and `length`. `0xFF & 0xFF = 0xFF` would have been the "bar".
    let f = FakeFn::new();
    with_cap_list(&f, 0xFC);
    f.set(0x00, 0x1050_1AF4); // virtio-gpu's own ID dword — what the wrap would have read
    f.set(0xFC, (CAP_ID_VENDOR as u32) | ((VIRTIO_CAP_LEN as u32) << 16) | ((VIRTIO_PCI_CAP_COMMON_CFG as u32) << 24));

    let caps = virtio_caps(&f, BDF).expect("the function reports a capability list");
    assert!(
        caps[VIRTIO_PCI_CAP_COMMON_CFG as usize].is_none(),
        "a capability whose body is off the end of the header must not be decoded"
    );
    // The trace, not the verdict: nothing was read past the header, and the ID dword was not
    // mistaken for a capability body.
    for off in [0x00u8, 0x04, 0x08] {
        if off == 0x04 {
            continue; // the status word is read on purpose, first thing
        }
        assert!(!f.touched(off), "the walk read config offset {off:#04x} while decoding a capability at 0xFC");
    }
}

#[test]
fn a_cyclic_capability_chain_terminates() {
    // Two capabilities pointing at each other. Without MAX_CAP_HOPS this is a boot that never ends.
    let f = FakeFn::new();
    with_cap_list(&f, 0x40);
    f.cap(Cap { at: 0x40, next: 0x50, cap_len: VIRTIO_CAP_LEN, cfg_type: VIRTIO_PCI_CAP_COMMON_CFG, bar: 4, off: 0, len: 0x1000 });
    f.cap(Cap { at: 0x50, next: 0x40, cap_len: VIRTIO_CAP_LEN, cfg_type: VIRTIO_PCI_CAP_ISR_CFG, bar: 4, off: 0x1000, len: 0x1000 });
    let caps = virtio_caps(&f, BDF).expect("capability list present");
    assert!(caps[VIRTIO_PCI_CAP_COMMON_CFG as usize].is_some());
    assert!(caps[VIRTIO_PCI_CAP_ISR_CFG as usize].is_some());
}

#[test]
fn a_capability_shorter_than_the_fields_read_out_of_it_is_skipped() {
    // A notification capability claiming to be 16 bytes long does not contain the
    // `notify_off_multiplier` at byte 16 — reading it reads the NEXT capability's header.
    let f = FakeFn::new();
    with_cap_list(&f, 0x40);
    f.cap(Cap { at: 0x40, next: 0x00, cap_len: VIRTIO_CAP_LEN, cfg_type: VIRTIO_PCI_CAP_NOTIFY_CFG, bar: 4, off: 0x3000, len: 0x1000 });
    f.set(0x50, 0xDEAD_BEEF); // what the multiplier read would have picked up
    let caps = virtio_caps(&f, BDF).expect("capability list present");
    assert!(
        caps[VIRTIO_PCI_CAP_NOTIFY_CFG as usize].is_none(),
        "a notify capability that is too short to hold a multiplier must not report one"
    );

    // NEGATIVE CONTROL: the same capability with the honest length IS decoded, multiplier and all.
    let g = honest();
    let ok = virtio_caps(&g, BDF).expect("capability list present")[VIRTIO_PCI_CAP_NOTIFY_CFG as usize]
        .expect("QEMU's notify capability is decoded");
    assert_eq!(ok.notify_multiplier, 4);
    assert_eq!((ok.bar, ok.offset, ok.length), (4, 0x3000, 0x1000));
}

#[test]
fn the_walk_over_qemus_real_device_finds_all_three_structures() {
    // THE NEGATIVE CONTROL FOR THE WHOLE WALK.
    let f = honest();
    let caps = virtio_caps(&f, BDF).expect("capability list present");
    let common = caps[VIRTIO_PCI_CAP_COMMON_CFG as usize].expect("common cfg");
    let isr = caps[VIRTIO_PCI_CAP_ISR_CFG as usize].expect("isr cfg");
    let notify = caps[VIRTIO_PCI_CAP_NOTIFY_CFG as usize].expect("notify cfg");
    assert_eq!((common.bar, common.offset), (4, 0x0000));
    assert_eq!((isr.bar, isr.offset), (4, 0x1000));
    assert_eq!((notify.bar, notify.offset, notify.notify_multiplier), (4, 0x3000, 4));
    // And each of the three windows those numbers name lands inside the BAR.
    for c in [common, isr, notify] {
        assert!(cap_window_in_bar(REAL_BAR, c.offset, c.length).is_ok());
    }
}

#[test]
fn a_function_with_no_capability_list_is_not_walked() {
    let f = FakeFn::new();
    f.set(0x04, 0x0000_0000); // status bit 4 clear
    assert!(virtio_caps(&f, BDF).is_none());
}

// ── the BAR extent ───────────────────────────────────────────────────────────────────────────────

#[test]
fn a_bar_size_probe_decodes_the_width_it_was_taken_in() {
    // 32-bit BAR, 16 KiB: 0xFFFF_C000 read back in the low dword only.
    assert_eq!(bar_len_from_probe(0xFFFF_C000, false), Some(0x4000));
    // The same readback interpreted as 64-bit is the failure this argument exists to prevent.
    assert_eq!(bar_len_from_probe(0xFFFF_C000, true), Some(0xFFFF_FFFF_0000_4000));
    // 64-bit BAR, 16 KiB.
    assert_eq!(bar_len_from_probe(0xFFFF_FFFF_FFFF_C00C, true), Some(0x4000));
    // Unimplemented BAR: every address bit reads back zero.
    assert_eq!(bar_len_from_probe(0x0000_000C, false), None);
    assert_eq!(bar_len_from_probe(0, true), None);
}

#[test]
fn sizing_a_bar_restores_exactly_what_firmware_wrote() {
    // The obligation that makes the probe usable at all: a BAR left holding 0xFFFF_FFFF decodes at
    // a bogus address, so the restore must happen on every path.
    let f = honest();
    let (lo_before, hi_before) = (f.get(0x20), f.get(0x24));

    // The fake stores writes verbatim; a real BAR does not. `Sized` is the missing half: when the
    // register is holding all-ones it answers with only the address bits it decodes — the low 14
    // hardwired to zero, i.e. a 16 KiB window.
    struct Sized<'a> {
        inner: &'a FakeFn,
        size_mask_lo: u32,
        size_mask_hi: u32,
    }
    impl ConfigSpace for Sized<'_> {
        fn read32(&self, a: u32) -> u32 {
            let off = (a & 0xFC) as u8;
            let raw = self.inner.read32(a);
            // A BAR holding all-ones reads back only the bits it decodes.
            match off {
                0x20 if raw == 0xFFFF_FFFF => self.size_mask_lo,
                0x24 if raw == 0xFFFF_FFFF => self.size_mask_hi,
                _ => raw,
            }
        }
    }
    impl ConfigWrite for Sized<'_> {
        fn write32(&self, a: u32, v: u32) {
            self.inner.write32(a, v)
        }
    }

    let dev = Sized { inner: &f, size_mask_lo: 0xFFFF_C00C, size_mask_hi: 0xFFFF_FFFF };
    let extent = memory_bar_extent(&dev, BDF, 4).expect("BAR4 is an assigned 64-bit memory BAR");
    assert_eq!(extent, REAL_BAR, "the extent SYNTHYRION's own boot reported on 2026-09-09");
    assert_eq!(
        (f.get(0x20), f.get(0x24)),
        (lo_before, hi_before),
        "the BAR must be left exactly as firmware programmed it"
    );
}

#[test]
fn an_io_bar_and_an_unassigned_bar_have_no_memory_extent() {
    let f = FakeFn::new();
    f.set(0x10, 0x0000_C001); // I/O BAR
    assert!(memory_bar_extent(&f, BDF, 0).is_none());

    let g = FakeFn::new();
    g.set(0x10, 0x0000_0000); // firmware assigned nothing
    assert!(memory_bar_extent(&g, BDF, 0).is_none());

    // Out of range, and a 64-bit BAR in the last slot whose high half has nowhere to live.
    assert!(memory_bar_extent(&f, BDF, 6).is_none());
    let h = FakeFn::new();
    h.set(0x24, 0x0000_000C); // BAR5, 64-bit type bits
    assert!(memory_bar_extent(&h, BDF, 5).is_none());
}

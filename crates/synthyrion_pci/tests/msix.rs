// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F28d: the MSI-X capability decode. The device supplies every number (BIR, offset, size, `cap_next`); each is bounded here. The hostile cases convict, `honest()` is the negative control.
#![forbid(unsafe_code)]
use synthyrion_pci::msix::{ctrl_disabled, ctrl_enabled, entry_dwords, msix_cap, MsixCap, CAP_ID_MSIX, CTRL_ENABLE, CTRL_FUNCTION_MASK};
use synthyrion_pci::{Bdf, ConfigSpace};
use std::cell::RefCell;
use std::collections::HashMap;

struct F {
    d: RefCell<HashMap<u8, u32>>,
    reads: RefCell<Vec<u8>>,
}
impl F {
    fn new() -> F {
        F { d: RefCell::new(HashMap::new()), reads: RefCell::new(Vec::new()) }
    }
    fn set(&self, off: u8, v: u32) -> &F {
        self.d.borrow_mut().insert(off & 0xFC, v);
        self
    }
}
impl ConfigSpace for F {
    fn read32(&self, a: u32) -> u32 {
        let off = (a & 0xFC) as u8;
        self.reads.borrow_mut().push(off);
        *self.d.borrow().get(&off).unwrap_or(&0)
    }
}
const BDF: Bdf = Bdf { bus: 0, device: 3, function: 0 };

fn honest() -> F {
    let f = F::new();
    f.set(0x04, 0x0010_0000).set(0x34, 0x84);
    // a vendor cap first (id 9) pointing at the MSI-X cap
    f.set(0x84, 0x09 | (0x98 << 8) | (16 << 16));
    f.set(0x98, u32::from(CAP_ID_MSIX) | (3u32 << 16)); // 4 entries (N-1 = 3)
    f.set(0x9C, 0x0000_1000 | 1); // table in BAR1 at 0x1000
    f.set(0xA0, 0x0000_2000 | 1); // PBA in BAR1 at 0x2000
    f
}

#[test]
fn the_capability_is_found_behind_another_and_decoded() {
    let c = msix_cap(&honest(), BDF).unwrap();
    assert_eq!(c, MsixCap { cap: 0x98, entries: 4, table_bar: 1, table_offset: 0x1000, pba_bar: 1, pba_offset: 0x2000 });
    assert_eq!(c.table_bytes(), 64);
}

#[test]
fn a_function_without_a_capability_list_or_without_msix_has_none() {
    let f = F::new();
    assert_eq!(msix_cap(&f, BDF), None);
    f.set(0x04, 0x0010_0000).set(0x34, 0x40).set(0x40, 0x09 | (16 << 16));
    assert_eq!(msix_cap(&f, BDF), None);
}

#[test]
fn a_cyclic_next_pointer_ends_the_walk_and_a_reserved_bir_is_refused() {
    let f = F::new();
    f.set(0x04, 0x0010_0000).set(0x34, 0x40).set(0x40, 0x09 | (0x40 << 8));
    assert_eq!(msix_cap(&f, BDF), None);
    assert!(f.reads.borrow().len() < 200, "bounded");
    let g = honest();
    g.set(0x9C, 0x1000 | 6);
    assert_eq!(msix_cap(&g, BDF), None, "BIR 6 is reserved");
}

#[test]
fn a_capability_whose_fields_run_off_the_header_is_not_read_past_it() {
    let f = F::new();
    f.set(0x04, 0x0010_0000).set(0x34, 0xF8).set(0xF8, u32::from(CAP_ID_MSIX));
    assert_eq!(msix_cap(&f, BDF), None, "0xF8 + 8 is outside the 256-byte header");
    assert_eq!(*f.reads.borrow(), vec![0x04, 0x34, 0xF8, 0xFC], "no read wrapped round to a low offset");
}

#[test]
fn the_largest_table_is_2048_entries_and_does_not_overflow() {
    let f = honest();
    f.set(0x98, u32::from(CAP_ID_MSIX) | (0x7FFu32 << 16));
    let c = msix_cap(&f, BDF).unwrap();
    assert_eq!(c.entries, 2048);
    assert_eq!(c.table_bytes(), 32768);
}

#[test]
fn the_entry_is_the_message_unmasked_or_masked_and_enable_clears_the_function_mask() {
    assert_eq!(entry_dwords(0xFEE0_0000, 0x50, false), [0xFEE0_0000, 0, 0x50, 0]);
    assert_eq!(entry_dwords(0xFEE0_0000, 0x50, true)[3], 1);
    let on = ctrl_enabled(CTRL_FUNCTION_MASK | 3);
    assert_eq!((on & CTRL_ENABLE != 0, on & CTRL_FUNCTION_MASK, on & 0x7FF), (true, 0, 3), "enable set, mask clear, table size untouched");
    assert_eq!(ctrl_disabled(on) & CTRL_ENABLE, 0);
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DISPATCH-1 (3/n): the page walk behind `UserMem`. A model of physical memory holds real x86-64 page-table entries; `UserSpace` must refuse everything the hardware would refuse
//! for a USER access and transfer nothing when it refuses. Each test names the plant (a cargo feature, never shipped) that turns it RED:
//! `cargo test -p microkernel --test userwalk --features <plant>`.
#![forbid(unsafe_code)]

use microkernel::{PhysMem, UserMem, UserSpace, MAX_USER_COPY};
use std::collections::BTreeMap;

const P: u64 = 1;
const W: u64 = 2;
const U: u64 = 4;
const PS: u64 = 1 << 7;

/// Sparse physical memory: 4 KiB pages created on first write or by `map`.
#[derive(Default)]
struct Phys {
    pages: BTreeMap<u64, Box<[u8; 4096]>>,
    next: u64,
}

impl Phys {
    fn new() -> Self {
        Phys { pages: BTreeMap::new(), next: 0x10_0000 }
    }
    fn page(&mut self, pa: u64) -> &mut [u8; 4096] {
        self.pages.entry(pa & !4095).or_insert_with(|| Box::new([0; 4096]))
    }
    fn alloc(&mut self) -> u64 {
        let pa = self.next;
        self.next += 4096;
        self.page(pa);
        pa
    }
    fn set_entry(&mut self, table: u64, index: u64, e: u64) {
        let off = (index * 8) as usize;
        self.page(table)[off..off + 8].copy_from_slice(&e.to_le_bytes());
    }
    fn entry(&mut self, table: u64, index: u64) -> u64 {
        let off = (index * 8) as usize;
        u64::from_le_bytes(self.page(table)[off..off + 8].try_into().unwrap())
    }
    /// Map one 4 KiB page `va -> pa` with `leaf` flags; every table on the way carries `table_flags`.
    fn map(&mut self, cr3: u64, va: u64, pa: u64, table_flags: u64, leaf: u64) {
        let idx = [(va >> 39) & 0x1FF, (va >> 30) & 0x1FF, (va >> 21) & 0x1FF, (va >> 12) & 0x1FF];
        let mut t = cr3;
        for (l, i) in idx.iter().enumerate() {
            if l == 3 {
                self.set_entry(t, *i, pa | leaf);
                return;
            }
            let e = self.entry(t, *i);
            let next = if e & P != 0 { e & 0x000F_FFFF_FFFF_F000 } else { let n = self.alloc(); self.set_entry(t, *i, n | table_flags); n };
            t = next;
        }
    }
}

impl PhysMem for Phys {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        let p = self.pages.get(&(pa & !4095))?;
        let off = (pa & 4095) as usize;
        Some(u64::from_le_bytes(p[off..off + 8].try_into().ok()?))
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        let Some(p) = self.pages.get(&(pa & !4095)) else { return false };
        let off = (pa & 4095) as usize;
        match p.get(off..off + out.len()) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        let off = (pa & 4095) as usize;
        let Some(p) = self.pages.get_mut(&(pa & !4095)) else { return false };
        match p.get_mut(off..off + data.len()) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

struct World {
    phys: Phys,
    cr3: u64,
}

const USER_RW: u64 = P | W | U;
const VA: u64 = 0x0000_0000_0040_0000;

fn world() -> World {
    let mut phys = Phys::new();
    let cr3 = phys.alloc();
    // two adjacent user pages at VA and VA+4096, read-write
    let (a, b) = (phys.alloc(), phys.alloc());
    phys.map(cr3, VA, a, USER_RW, USER_RW);
    phys.map(cr3, VA + 4096, b, USER_RW, USER_RW);
    World { phys, cr3 }
}

fn space(w: &mut World) -> UserSpace<'_, Phys> {
    UserSpace { cr3: w.cr3, mem: &mut w.phys }
}

/// A write that spans a page boundary lands in both pages and reads back; nothing outside the range changes. (The walk and the transfer both honour the page split.)
#[test]
fn a_range_across_a_page_boundary_round_trips() {
    let mut w = world();
    let data: Vec<u8> = (0..100u8).collect();
    let mut s = space(&mut w);
    assert!(s.write(VA + 4096 - 40, &data), "40 bytes in the first page and 60 in the second");
    let mut back = vec![0u8; 100];
    assert!(s.read(VA + 4096 - 40, &mut back));
    assert_eq!(back, data);
}

/// **An unmapped page inside the range refuses the whole write and moves NOTHING**, not even the part that lies in a mapped page. Planted fault `plant_userwalk_skip` -> RED.
#[test]
fn an_unmapped_page_refuses_and_transfers_nothing() {
    let mut w = world();
    let mut s = space(&mut w);
    // VA+8192 is not mapped: a write from the last 10 bytes of the second page into it
    let before = {
        let mut b = [0u8; 10];
        assert!(s.read(VA + 8192 - 10, &mut b));
        b
    };
    assert!(!s.write(VA + 8192 - 10, &[0xAA; 20]), "the second half is unmapped");
    let mut after = [0u8; 10];
    assert!(s.read(VA + 8192 - 10, &mut after));
    assert_eq!(before, after, "and the mapped half was NOT written either");
    assert!(!s.read(VA + 8192, &mut [0u8; 1]), "an unmapped page cannot be read");
}

/// **A kernel pointer is refused**: an upper-half address, a non-canonical address, and a low address that names a supervisor-only page. Planted fault `plant_userwalk_skip` (the walk is skipped)
/// -> RED; planted fault `plant_userwalk_ignore_user_bit` -> RED on the supervisor-page row.
#[test]
fn kernel_pointers_are_refused() {
    let mut w = world();
    let sup = w.phys.alloc();
    w.phys.map(w.cr3, 0x0000_0000_0080_0000, sup, P | W | U, P | W); // the leaf is supervisor-only (no USER)
    let mut s = space(&mut w);
    let mut b = [0u8; 8];
    assert!(!s.read(0xFFFF_8000_0000_0000, &mut b), "upper half");
    assert!(!s.read(0xFFFF_FFFF_8000_0000, &mut b), "upper half, kernel image");
    assert!(!s.read(0x0000_8000_0000_0000, &mut b), "non-canonical");
    assert!(!s.read(0x0000_0000_0080_0000, &mut b), "a supervisor-only page, read");
    assert!(!s.write(0x0000_0000_0080_0000, &b), "a supervisor-only page, write");
}

/// **U/S is the AND of every level**: a leaf with USER under a directory entry WITHOUT it is refused, exactly as the hardware refuses it. Planted fault `plant_userwalk_ignore_user_bit` -> RED.
#[test]
fn the_user_bit_must_be_set_at_every_level() {
    let mut w = world();
    let pg = w.phys.alloc();
    w.phys.map(w.cr3, 0x0000_0000_00C0_0000, pg, P | W, USER_RW); // directory entries without USER, leaf with USER
    let s = space(&mut w);
    assert!(!s.read(0x0000_0000_00C0_0000, &mut [0u8; 8]));
}

/// **A read-only page refuses a write and allows a read; a writable leaf under a read-only directory entry refuses a write too** (W is the AND of every level).
#[test]
fn write_needs_writable_at_every_level() {
    let mut w = world();
    let (ro, nested) = (w.phys.alloc(), w.phys.alloc());
    w.phys.map(w.cr3, 0x0000_0000_0100_0000, ro, USER_RW, P | U); // leaf read-only
    w.phys.map(w.cr3, 0x0000_0000_0140_0000, nested, P | U, USER_RW); // directory read-only, leaf writable
    let mut s = space(&mut w);
    let mut b = [0u8; 8];
    assert!(s.read(0x0000_0000_0100_0000, &mut b));
    assert!(!s.write(0x0000_0000_0100_0000, &b), "read-only leaf");
    assert!(s.read(0x0000_0000_0140_0000, &mut b));
    assert!(!s.write(0x0000_0000_0140_0000, &b), "read-only directory entry");
}

/// **A 2 MiB leaf is walked as one**: an access anywhere inside it resolves to base + offset; the same rules (USER, WRITABLE) apply to it.
#[test]
fn a_two_mib_leaf_resolves_by_offset() {
    let mut w = world();
    let base = 0x40_0000u64; // physical, 2 MiB aligned
    // PML4 -> PDPT -> PD with a PS entry
    let (pdpt, pd) = (w.phys.alloc(), w.phys.alloc());
    let va = 0x0000_0000_4000_0000u64; // PDPT index 1
    w.phys.set_entry(w.cr3, (va >> 39) & 0x1FF, pdpt | USER_RW);
    w.phys.set_entry(pdpt, (va >> 30) & 0x1FF, pd | USER_RW);
    w.phys.set_entry(pd, (va >> 21) & 0x1FF, base | USER_RW | PS);
    w.phys.page(base + 0x1234)[0] = 0; // make the target page reachable
    w.phys.page(base + 0x1234)[(0x1234 & 4095) as usize] = 0x5A;
    let s = space(&mut w);
    let mut b = [0u8; 1];
    assert!(s.read(va + 0x1234, &mut b));
    assert_eq!(b[0], 0x5A, "base + offset");
}

/// **Bounds**: a range that wraps the address space, and one larger than MAX_USER_COPY, are refused without a walk.
#[test]
fn oversized_and_wrapping_ranges_are_refused() {
    let mut w = world();
    let s = space(&mut w);
    assert!(!s.read(u64::MAX - 4, &mut [0u8; 16]), "wraps");
    assert!(!s.read(VA, &mut vec![0u8; MAX_USER_COPY + 1]), "larger than the bound");
    assert!(s.read(VA, &mut []), "an empty range is trivially fine");
}

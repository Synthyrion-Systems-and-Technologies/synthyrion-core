// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! **AMD-Vi: the tables, the translation walk, the command ring and the programming order** (F20, owner ruling Q-F; lane B0-FS, 2026-10-21).
//!
//! A register-file MOCK plays the unit: it keeps an IOTLB, executes the command ring when the tail is written (COMPLETION_WAIT stores into the ring block,
//! the invalidations drop cached translations), logs an IO_PAGE_FAULT event for a refused DMA, and refuses to be enabled before its base registers are set.
//! The mock is only as good as the spec it was written from; `boot_uefi`'s proof under QEMU's `amd-iommu` device (labelled VM, not bare metal) checks the same
//! byte formats against a second, independent implementation.
//!
//! Planted faults (each carries `SYNTHYRION-PROBE-PLANTED`; `90_support/parity/sel4test/plants_f20.py` runs them) turn the named test RED.

use core::cell::{Cell, RefCell};
use std::collections::BTreeMap;

use iommu::amdvi::*;

const BASE: u64 = 0x40_0000;
const RING_PA: u64 = 0x80_0000;
const EVT_PA: u64 = 0x90_0000;
const DT_PAGES: usize = 4; // 4 pages x 128 entries = device ids 0..512

fn cells(n: usize) -> Vec<Cell<u8>> {
    (0..n).map(|_| Cell::new(0)).collect()
}

/// The mock unit.
struct Unit<'a> {
    regs: RefCell<BTreeMap<u32, u64>>,
    writes: RefCell<Vec<(u32, u64)>>,
    ring: &'a [Cell<u8>],
    evt: &'a [Cell<u8>],
    /// (devid, page) -> (physical page, domain)
    iotlb: RefCell<BTreeMap<(u16, u64), (u64, u16)>>,
    cmds: RefCell<Vec<Command>>,
    bad_order: Cell<bool>,
}

impl<'a> Unit<'a> {
    fn new(ring: &'a [Cell<u8>], evt: &'a [Cell<u8>]) -> Self {
        Unit {
            regs: RefCell::new(BTreeMap::new()),
            writes: RefCell::new(Vec::new()),
            ring,
            evt,
            iotlb: RefCell::new(BTreeMap::new()),
            cmds: RefCell::new(Vec::new()),
            bad_order: Cell::new(false),
        }
    }

    fn reg(&self, off: u32) -> u64 {
        self.regs.borrow().get(&off).copied().unwrap_or(0)
    }

    fn word(cells: &[Cell<u8>], o: usize) -> u32 {
        u32::from_le_bytes([cells[o].get(), cells[o + 1].get(), cells[o + 2].get(), cells[o + 3].get()])
    }

    fn run_commands(&self) {
        let (mut head, tail) = ((self.reg(REG_CMD_HEAD) >> 4) as usize & 255, (self.reg(REG_CMD_TAIL) >> 4) as usize & 255);
        while head != tail {
            let o = head * 16;
            let w = [Self::word(self.ring, o), Self::word(self.ring, o + 4), Self::word(self.ring, o + 8), Self::word(self.ring, o + 12)];
            let c = Command(w);
            self.cmds.borrow_mut().push(c);
            match c.opcode() {
                OP_COMPLETION_WAIT => {
                    assert!(w[0] & 1 == 1, "the store bit");
                    let addr = (w[0] & !7) as u64 | ((w[1] & 0xF_FFFF) as u64) << 32;
                    let off = (addr - RING_PA) as usize;
                    for (i, b) in (w[2] as u64 | (w[3] as u64) << 32).to_le_bytes().iter().enumerate() {
                        self.ring[off + i].set(*b);
                    }
                }
                OP_INV_DEVTAB_ENTRY => {
                    let dev = w[0] as u16;
                    self.iotlb.borrow_mut().retain(|(d, _), _| *d != dev);
                }
                OP_INV_IOMMU_PAGES => {
                    let dom = w[1] as u16;
                    let all = w[2] & 1 == 1;
                    let page = (w[2] & !0xFFF) as u64 | (w[3] as u64) << 32;
                    self.iotlb.borrow_mut().retain(|(_, p), (_, d)| !(*d == dom && (all || *p == page)));
                }
                other => panic!("unknown opcode {other}"),
            }
            head = (head + 1) & 255;
        }
        self.regs.borrow_mut().insert(REG_CMD_HEAD, (head * 16) as u64);
    }

    fn log_event(&self, devid: u16, domid: u16, iova: u64, write: bool) {
        let tail = (self.reg(REG_EVT_TAIL) >> 4) as usize & 255;
        let o = tail * 16;
        let w = [devid as u32, domid as u32 | (if write { 0x20u32 } else { 0 }) << 16 | EV_IO_PAGE_FAULT << 28, iova as u32, (iova >> 32) as u32];
        for (i, d) in w.iter().enumerate() {
            for (j, b) in d.to_le_bytes().iter().enumerate() {
                self.evt[o + i * 4 + j].set(*b);
            }
        }
        self.regs.borrow_mut().insert(REG_EVT_TAIL, (((tail + 1) & 255) * 16) as u64);
    }

    fn domain_of(mem: &[u8], devid: u16) -> u16 {
        let o = devid as usize * 32 + 8;
        match mem.get(o..o + 2) {
            Some(b) => u16::from_le_bytes([b[0], b[1]]),
            None => 0,
        }
    }

    /// One DMA from `devid` to `iova` through whatever the unit currently believes (its IOTLB, then the tables in `mem`).
    fn dma(&self, devid: u16, iova: u64, write: bool, mem: &[u8]) -> Result<u64, ()> {
        if self.reg(REG_CONTROL) & CTRL_IOMMU_EN == 0 {
            return Ok(iova);
        }
        let page = iova & !0xFFF;
        if let Some((pa, _)) = self.iotlb.borrow().get(&(devid, page)) {
            return Ok(pa | (iova & 0xFFF));
        }
        let dt = self.reg(REG_DEVTAB);
        let pages = (dt & 0x1FF) as usize + 1;
        match model_translate(mem, dt & !0xFFF, pages, devid, iova, write) {
            Ok(pa) => {
                self.iotlb.borrow_mut().insert((devid, page), (pa & !0xFFF, Self::domain_of(mem, devid)));
                Ok(pa)
            }
            Err(_) => {
                self.log_event(devid, Self::domain_of(mem, devid), iova, write);
                Err(())
            }
        }
    }
}

impl Regs64 for Unit<'_> {
    fn read64(&self, off: u32) -> u64 {
        if off == REG_STATUS {
            let c = self.reg(REG_CONTROL);
            return (if c & CTRL_CMDBUF_EN != 0 { STS_CMD_RUN } else { 0 }) | (if c & CTRL_EVT_LOG_EN != 0 { STS_EVT_RUN } else { 0 });
        }
        self.reg(off)
    }

    fn write64(&self, off: u32, v: u64) {
        self.writes.borrow_mut().push((off, v));
        if off == REG_CONTROL && v & CTRL_IOMMU_EN != 0 {
            // enabling needs the device table, command buffer and event log all set, and the buffers running
            let ok = self.reg(REG_DEVTAB) != 0 && self.reg(REG_CMDBUF) != 0 && self.reg(REG_EVTLOG) != 0 && v & CTRL_CMDBUF_EN != 0 && v & CTRL_EVT_LOG_EN != 0;
            if !ok {
                self.bad_order.set(true);
            }
        }
        self.regs.borrow_mut().insert(off, v);
        if off == REG_CMD_TAIL {
            self.run_commands();
        }
    }
}

const DEV: u16 = 0x18; // 00:03.0
const PT: u16 = 0x20;
const DOM: u16 = 7;

fn pool() -> Vec<u8> {
    vec![0u8; 16 * 4096]
}

#[test]
fn a_mapped_page_translates_with_its_offset_and_every_other_access_is_refused_by_name() {
    let mut mem = pool();
    let mut t = Tables::new(&mut mem, BASE, DT_PAGES).unwrap();
    t.deny_all().unwrap();
    let root = t.new_domain_root().unwrap();
    t.map(root, 0x20_0000, 0x7000_0000, true).unwrap();
    t.map(root, 0x20_1000, 0x7000_1000, false).unwrap();
    t.attach(DEV, DOM, root).unwrap();
    t.attach_passthrough(PT, 9).unwrap();
    let m = |t: &Tables<'_>, dev, iova, write| model_translate(t.bytes(), BASE, DT_PAGES, dev, iova, write);
    assert_eq!(m(&t, DEV, 0x20_0123, true), Ok(0x7000_0123), "read-write page, write");
    assert_eq!(m(&t, DEV, 0x20_1fff, false), Ok(0x7000_1fff), "read-only page, read, offset carried");
    assert_eq!(m(&t, DEV, 0x20_1000, true), Err(Fault::Denied), "write to a read-only page");
    assert_eq!(m(&t, DEV, 0x20_2000, false), Err(Fault::NotPresent), "an unmapped page next to mapped ones");
    assert_eq!(m(&t, DEV, 0xFFFF_0000_0000, false), Err(Fault::NotPresent), "far outside");
    assert_eq!(m(&t, DEV + 1, 0x20_0000, false), Err(Fault::Denied), "a device nobody attached is refused: the deny baseline");
    assert_eq!(m(&t, 0x1FF, 0x20_0000, false), Err(Fault::Denied), "the last device id the 4-page table covers, unattached");
    assert_eq!(m(&t, 0x200, 0x20_0000, false), Err(Fault::NoDevice), "beyond the device table: target abort");
    assert_eq!(m(&t, PT, 0xDEAD_B000, true), Ok(0xDEAD_B000), "a passthrough device keeps its own addresses");
    t.detach(DEV).unwrap();
    assert_eq!(m(&t, DEV, 0x20_0000, false), Err(Fault::Denied), "a detached device is refused again, never passed through");
}

/// **A zeroed device table protects nothing** [48882 Table 8, V=0 row, p.64: "All addresses are forwarded without translation"]. The first draft of this
/// builder assumed default deny; the spec says otherwise, so the baseline is BUILT (`deny_all`). Planted fault: `deny` writes V=0 -> this goes RED.
#[test]
fn a_zeroed_device_table_passes_every_device_through_until_deny_all_builds_the_baseline() {
    let mut mem = pool();
    let mut t = Tables::new(&mut mem, BASE, DT_PAGES).unwrap();
    assert_eq!(model_translate(t.bytes(), BASE, DT_PAGES, DEV, 0xDEAD_B000, true), Ok(0xDEAD_B000), "V=0: forwarded untranslated");
    t.deny_all().unwrap();
    for dev in [0u16, DEV, 0x1FF] {
        assert_eq!(model_translate(t.bytes(), BASE, DT_PAGES, dev, 0xDEAD_B000, true), Err(Fault::Denied), "device {dev:#x} after deny_all");
        assert_eq!(model_translate(t.bytes(), BASE, DT_PAGES, dev, 0xDEAD_B000, false), Err(Fault::Denied), "reads are denied too");
    }
    assert_eq!(model_translate(t.bytes(), BASE, DT_PAGES, 0x200, 0, false), Err(Fault::NoDevice), "beyond the table");
}

#[test]
fn bad_inputs_are_refused_and_change_nothing() {
    let mut mem = pool();
    assert_eq!(Tables::new(&mut mem[..100], BASE, 1).err(), Some(BuildError::BadPool));
    assert_eq!(Tables::new(&mut mem, BASE + 1, 1).err(), Some(BuildError::BadPool));
    assert_eq!(Tables::new(&mut mem, BASE, 0).err(), Some(BuildError::BadPool));
    assert_eq!(Tables::new(&mut mem, BASE, 17).err(), Some(BuildError::BadPool), "a device table bigger than the pool");
    let mut t = Tables::new(&mut mem, BASE, 1).unwrap();
    let root = t.new_domain_root().unwrap();
    assert_eq!(t.map(root, 0x20_0001, 0x7000_0000, true), Err(BuildError::BadAddress));
    assert_eq!(t.map(root, 1 << 48, 0x7000_0000, true), Err(BuildError::BadAddress));
    assert_eq!(t.map(root, 0x20_0000, 1 << 52, true), Err(BuildError::BadAddress));
    t.map(root, 0x20_0000, 0x7000_0000, true).unwrap();
    assert_eq!(t.map(root, 0x20_0000, 0x7000_1000, true), Err(BuildError::Conflict), "a leaf is not silently remapped");
    assert_eq!(t.map(root, 0x20_0000, 0x7000_0000, true), Ok(()), "the same mapping again is idempotent");
    assert_eq!(t.attach(1, 0, root), Err(BuildError::BadId), "domain 0 is reserved");
    assert_eq!(t.attach(0x200, 1, root), Err(BuildError::BadId), "device id beyond the table (1 page = 128 entries)");
    assert_eq!(t.attach(127, 1, root + 1), Err(BuildError::BadAddress));
    assert_eq!(t.unmap(root, 0x30_0000), Err(BuildError::NotMapped));
    assert_eq!(t.unmap(root, 0x20_0000), Ok(0x7000_0000));
    assert_eq!(t.unmap(root, 0x20_0000), Err(BuildError::NotMapped), "a double unmap is visible");
    // pool exhaustion: 2 pages only, device table 1, one root, then the walk needs 3 more
    let mut small = vec![0u8; 2 * 4096];
    let mut t2 = Tables::new(&mut small, BASE, 1).unwrap();
    let r2 = t2.new_domain_root().unwrap();
    assert_eq!(t2.map(r2, 0x20_0000, 0x7000_0000, true), Err(BuildError::PoolExhausted));
}

#[test]
fn unmapping_one_page_leaves_every_other_mapping_alone() {
    let mut mem = pool();
    let mut t = Tables::new(&mut mem, BASE, DT_PAGES).unwrap();
    let root = t.new_domain_root().unwrap();
    for i in 0..4u64 {
        t.map(root, 0x20_0000 + i * 0x1000, 0x7000_0000 + i * 0x1000, true).unwrap();
    }
    t.attach(DEV, DOM, root).unwrap();
    assert_eq!(t.unmap(root, 0x20_1000), Ok(0x7000_1000));
    for i in 0..4u64 {
        let r = model_translate(t.bytes(), BASE, DT_PAGES, DEV, 0x20_0000 + i * 0x1000, false);
        if i == 1 {
            assert_eq!(r, Err(Fault::NotPresent), "the unmapped page");
        } else {
            assert_eq!(r, Ok(0x7000_0000 + i * 0x1000), "page {i} untouched");
        }
    }
}

#[test]
fn commands_have_the_spec_layout() {
    assert_eq!(Command::inv_devtab_entry(0x0018).0, [0x18, 0x2000_0000, 0, 0]);
    assert_eq!(Command::inv_pages(5, 0x2000, false).0, [0, 0x3000_0005, 0x2000, 0]);
    assert_eq!(Command::inv_pages(5, 0x1_2345_6000, false).0, [0, 0x3000_0005, 0x2345_6000, 1]);
    assert_eq!(Command::inv_pages(5, 0, true).0, [0, 0x3000_0005, 0xFFFF_F003, 0x7FFF_FFFF], "S and PDE bits, Address[63:12] = 7_FFFF_FFFF_FFFFh [Table 38]");
    assert_eq!(Command::completion_wait(0x1_2345_6788, 0xAABB_CCDD_1122_3344).0, [0x2345_6789, 0x1000_0001, 0x1122_3344, 0xAABB_CCDD]);
    assert_eq!(Command::completion_wait(0x80_1000, 3).opcode(), OP_COMPLETION_WAIT);
}

#[test]
fn programming_sets_the_bases_starts_the_rings_and_enables_last() {
    let (rc, ec) = (cells(2 * 4096), cells(4096));
    let mut mem = pool();
    let t = Tables::new(&mut mem, BASE, DT_PAGES).unwrap();
    let ring = CmdRing::new(&rc, RING_PA).unwrap();
    let u = Unit::new(&rc, &ec);
    program(&u, &t, &ring, EVT_PA, true).unwrap();
    assert!(!u.bad_order.get(), "the unit was enabled before its bases or rings were set");
    assert_eq!(u.reg(REG_DEVTAB), BASE | 3, "device table base | (pages - 1)");
    assert_eq!(u.reg(REG_CMDBUF), RING_PA | 8 << 56, "command buffer base | ComLen 8");
    assert_eq!(u.reg(REG_EVTLOG), EVT_PA | 8 << 56);
    assert!(translation_enabled(&u));
    let last = u.writes.borrow().last().copied().unwrap();
    assert_eq!(last.0, REG_CONTROL);
    assert!(last.1 & CTRL_IOMMU_EN != 0, "IommuEn is the LAST write");
    disable(&u);
    assert!(!translation_enabled(&u));
    // the planted control: fully programmed but left off
    let u2 = Unit::new(&rc, &ec);
    program(&u2, &t, &ring, EVT_PA, false).unwrap();
    assert!(!translation_enabled(&u2) && u2.reg(REG_DEVTAB) != 0);
    assert_eq!(program(&u2, &t, &ring, EVT_PA + 1, true), Err(ProgramError::BadAddress));
}

fn confine(mem: &mut [u8]) -> (Tables<'_>, u64) {
    let mut t = Tables::new(mem, BASE, DT_PAGES).unwrap();
    t.deny_all().unwrap();
    let root = t.new_domain_root().unwrap();
    t.map(root, 0x20_0000, 0x7000_0000, true).unwrap();
    t.map(root, 0x20_1000, 0x7000_1000, true).unwrap();
    t.attach(DEV, DOM, root).unwrap();
    (t, root)
}

#[test]
fn a_dma_through_a_confined_device_succeeds_in_grant_and_is_logged_out_of_grant() {
    let mut mem = pool();
    let (rc, ec) = (cells(2 * 4096), cells(4096));
    let (t, _) = confine(&mut mem);
    let mut ring = CmdRing::new(&rc, RING_PA).unwrap();
    let u = Unit::new(&rc, &ec);
    program(&u, &t, &ring, EVT_PA, true).unwrap();
    ring.invalidate_device(&u, DEV, DOM).unwrap();
    assert_eq!(u.dma(DEV, 0x20_0040, true, t.bytes()), Ok(0x7000_0040), "in grant");
    assert_eq!(u.dma(DEV, 0x20_5000, true, t.bytes()), Err(()), "out of grant");
    assert_eq!(u.dma(DEV + 1, 0x20_0000, false, t.bytes()), Err(()), "a device nobody attached");
    let ev = drain_events(&u, &ec);
    assert_eq!(ev.len(), 2);
    assert_eq!((ev[0].code, ev[0].devid, ev[0].domid, ev[0].addr, ev[0].is_write()), (EV_IO_PAGE_FAULT, DEV, DOM, 0x20_5000, true));
    assert_eq!((ev[1].devid, ev[1].domid, ev[1].addr, ev[1].is_write()), (DEV + 1, DENY_DOMAIN, 0x20_0000, false), "the deny entry's domain tags the event");
    assert!(drain_events(&u, &ec).is_empty(), "drained once");
}

#[test]
fn an_unmapped_page_is_still_reachable_from_the_iotlb_until_it_is_invalidated() {
    let mut mem = pool();
    let (rc, ec) = (cells(2 * 4096), cells(4096));
    let (mut t, root) = confine(&mut mem);
    let mut ring = CmdRing::new(&rc, RING_PA).unwrap();
    let u = Unit::new(&rc, &ec);
    program(&u, &t, &ring, EVT_PA, true).unwrap();
    ring.invalidate_device(&u, DEV, DOM).unwrap();
    assert_eq!(u.dma(DEV, 0x20_1000, true, t.bytes()), Ok(0x7000_1000), "cached by the first access");
    t.unmap(root, 0x20_1000).unwrap();
    // THE HAZARD, measured: the tables no longer map the page, the unit still lets the device write it.
    assert_eq!(u.dma(DEV, 0x20_1000, true, t.bytes()), Ok(0x7000_1000), "stale IOTLB: the DMA still lands");
    // the cure: invalidate and wait
    ring.invalidate_page(&u, DOM, 0x20_1000).unwrap();
    assert_eq!(u.dma(DEV, 0x20_1000, true, t.bytes()), Err(()), "after INVALIDATE_IOMMU_PAGES + COMPLETION_WAIT the page is gone");
    assert_eq!(u.dma(DEV, 0x20_0000, true, t.bytes()), Ok(0x7000_0000), "its neighbour is untouched");
    let ops: Vec<u32> = u.cmds.borrow().iter().map(|c| c.opcode()).collect();
    assert_eq!(&ops[ops.len() - 2..], &[OP_INV_IOMMU_PAGES, OP_COMPLETION_WAIT], "the invalidation is followed by a wait");
}

#[test]
fn the_ring_wraps_refuses_overrun_and_sync_means_executed() {
    let (rc, ec) = (cells(2 * 4096), cells(4096));
    let mut ring = CmdRing::new(&rc, RING_PA).unwrap();
    let u = Unit::new(&rc, &ec);
    for i in 0..600u16 {
        ring.push(&u, Command::inv_devtab_entry(i)).unwrap();
        if i % 100 == 99 {
            ring.sync(&u).unwrap();
        }
    }
    assert!(u.cmds.borrow().len() >= 600, "every command reached the unit across several wraps");
    // a unit that never advances its head: the ring fills and refuses, never overwrites
    struct Dead;
    impl Regs64 for Dead {
        fn read64(&self, _: u32) -> u64 {
            0
        }
        fn write64(&self, _: u32, _: u64) {}
    }
    let rc2 = cells(2 * 4096);
    let mut r2 = CmdRing::new(&rc2, RING_PA).unwrap();
    let mut accepted = 0;
    while r2.push(&Dead, Command::inv_devtab_entry(1)).is_ok() {
        accepted += 1;
    }
    assert_eq!(accepted, 255, "256 slots, one kept empty to tell full from empty");
    assert_eq!(r2.sync(&Dead), Err(ProgramError::RingFull));
}

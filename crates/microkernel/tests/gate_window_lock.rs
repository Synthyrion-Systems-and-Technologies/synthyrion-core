// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! ARC-KERN-031 section 6b, the mechanism: the caller's memory window exists only under the kernel lock (`microkernel::WindowLock`).
//!
//! `UserSpace::read` walks the caller's page tables and THEN copies. The model below is two CPUs with the interleaving made deterministic: CPU A is in a kernel entry reading a caller's
//! record; at the moment A's walk is complete and its copy is about to start, CPU B makes its own kernel entry, which unmaps that page and gives the frame to another program (it writes
//! that program's secret into it). B's entry obeys the kernel-entry rule: it takes the lock or it waits.
//!
//! * WITHOUT the lock (the shape the boot image had: a window built by hand, nothing held) B's entry runs inside A's read and A copies the OTHER program's bytes: the defect, shown RED here
//!   as an in-test plant.
//! * WITH the lock (`WindowLock::enter` then `WindowHeld::window`) B finds the lock held and waits; A copies the caller's own bytes; B runs after A released the lock.
//!
//! HOST strength: a model of the interleaving, not two real processors. The boot image's call sites are pinned by `tests/gate_window_sites.rs`.

use microkernel::{PhysMem, UserMem, UserSpace, WindowLock};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

const P_W_U: u64 = 0b111;
const CR3: u64 = 0x1000;
const PDPT: u64 = 0x2000;
const PD: u64 = 0x3000;
const PT: u64 = 0x4000;
const FRAME: u64 = 0x1_0000;
/// The caller's virtual address of the record: PML4 index 0, PDPT index 0, PD index 2, PT index 0.
const VA: u64 = 0x40_0000;
const CALLERS: &[u8; 8] = b"CALLER..";
const SECRET: &[u8; 8] = b"SECRET!!";

/// What CPU B's kernel entry did when it was given its chance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OtherCpu {
    /// B has not been given a chance yet.
    NotYet,
    /// B took the lock, unmapped the page and reused the frame.
    Ran,
    /// B found the lock held and waits (its entry has not run).
    Waiting,
}

/// Physical memory as 4 KiB pages, plus the second CPU: its kernel entry is attempted at the first DATA read (the walk of the reading CPU is complete by then).
struct TwoCpuRam<'l> {
    pages: RefCell<BTreeMap<u64, Vec<u8>>>,
    lock: &'l WindowLock,
    other: Cell<OtherCpu>,
}

impl<'l> TwoCpuRam<'l> {
    fn new(lock: &'l WindowLock) -> Self {
        let m = TwoCpuRam { pages: RefCell::new(BTreeMap::new()), lock, other: Cell::new(OtherCpu::NotYet) };
        m.put_u64(CR3, PDPT | P_W_U);
        m.put_u64(PDPT, PD | P_W_U);
        m.put_u64(PD + 2 * 8, PT | P_W_U);
        m.put_u64(PT, FRAME | P_W_U);
        m.put(FRAME, CALLERS);
        m
    }
    fn put(&self, pa: u64, data: &[u8]) {
        let mut pages = self.pages.borrow_mut();
        let page = pages.entry(pa & !0xFFF).or_insert_with(|| vec![0u8; 4096]);
        let off = (pa & 0xFFF) as usize;
        page[off..off + data.len()].copy_from_slice(data);
    }
    fn put_u64(&self, pa: u64, v: u64) {
        self.put(pa, &v.to_le_bytes());
    }
    /// CPU B's kernel entry: unmap the caller's page and hand its frame to another program. It takes the kernel lock like every kernel entry; if the lock is held it waits.
    fn other_cpu_kernel_entry(&self) {
        match self.lock.try_enter() {
            Some(_held) => {
                self.put_u64(PT, 0);
                self.put(FRAME, SECRET);
                self.other.set(OtherCpu::Ran);
            }
            None => self.other.set(OtherCpu::Waiting),
        }
    }
}

impl PhysMem for TwoCpuRam<'_> {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        let pages = self.pages.borrow();
        let page = pages.get(&(pa & !0xFFF))?;
        let off = (pa & 0xFFF) as usize;
        Some(u64::from_le_bytes(page[off..off + 8].try_into().ok()?))
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        // the reading CPU has finished its walk and is about to copy: this is the window the second CPU needs
        if self.other.get() == OtherCpu::NotYet {
            self.other_cpu_kernel_entry();
        }
        let pages = self.pages.borrow();
        let Some(page) = pages.get(&(pa & !0xFFF)) else { return false };
        let off = (pa & 0xFFF) as usize;
        out.copy_from_slice(&page[off..off + out.len()]);
        true
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        self.put(pa, data);
        true
    }
}

#[test]
fn a_window_built_with_no_lock_copies_another_programs_frame_when_a_second_cpu_unmaps_between_the_walk_and_the_copy() {
    // PLANT (the pre-fix shape of every gate hook): the window is built by hand, no lock is held
    let lock = WindowLock::new();
    let mut ram = TwoCpuRam::new(&lock);
    let window = UserSpace { cr3: CR3, mem: &mut ram };
    let mut got = [0u8; 8];
    assert!(window.read(VA, &mut got), "the walk succeeded: the page was mapped when it was checked");
    assert_eq!(ram.other.get(), OtherCpu::Ran, "nothing stopped the second CPU's kernel entry");
    assert_eq!(&got, SECRET, "the defect: the copy read the frame AFTER it was given to another program");
}

#[test]
fn a_window_built_under_the_lock_copies_the_callers_own_bytes_and_the_second_cpu_waits() {
    let lock = WindowLock::new();
    let mut ram = TwoCpuRam::new(&lock);
    let mut got = [0u8; 8];
    {
        let held = lock.enter();
        let window = held.window(CR3, &mut ram);
        assert!(window.read(VA, &mut got));
    }
    assert_eq!(&got, CALLERS, "the copy read the caller's own frame");
    assert_eq!(ram.other.get(), OtherCpu::Waiting, "the second CPU's kernel entry found the lock held and did not run inside the read");
    // the lock is released when the entry ends: the second CPU's entry now runs, and a LATER read is refused by the walk (the page is unmapped), never served from the reused frame
    ram.other_cpu_kernel_entry();
    assert_eq!(ram.other.get(), OtherCpu::Ran, "the lock was released at the end of the first entry");
    let held = lock.enter();
    let window = held.window(CR3, &mut ram);
    let mut later = [0u8; 8];
    assert!(!window.read(VA, &mut later), "after the unmap the walk refuses the page");
    assert_eq!(later, [0u8; 8], "a refused read moves nothing");
}

#[test]
fn the_lock_is_held_from_enter_to_drop_and_excludes_a_second_entry() {
    let lock = WindowLock::new();
    {
        let _held = lock.enter();
        assert!(lock.try_enter().is_none(), "a second kernel entry cannot take the lock while the first holds it");
    }
    let again = lock.try_enter();
    assert!(again.is_some(), "the lock is free after the first entry ended");
    assert!(lock.try_enter().is_none());
    drop(again);
    assert!(lock.try_enter().is_some());
}

#[test]
fn a_write_under_the_lock_lands_in_the_callers_frame_and_the_second_cpu_waits() {
    // the same walk-then-copy shape on the write side: a record written for the caller must not land in a frame another program was just given
    let lock = WindowLock::new();
    let mut ram = TwoCpuRam::new(&lock);
    {
        let held = lock.enter();
        let mut window = held.window(CR3, &mut ram);
        let mut probe = [0u8; 8];
        assert!(window.read(VA, &mut probe), "the probe read (gives the second CPU its chance)");
        assert!(window.write(VA, b"RECORD.."));
    }
    assert_eq!(ram.other.get(), OtherCpu::Waiting);
    let pages = ram.pages.borrow();
    assert_eq!(&pages[&FRAME][..8], b"RECORD..", "the record is in the frame the caller still owns");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A scripted legacy-virtio driver for the host tests: it speaks to the device ONLY through the VMM's port-I/O exit dispatch (PCI config ports, BAR registers) and
//! builds the legacy ring layout in guest memory itself, the way a guest kernel does. HOST strength.
#![allow(dead_code)]

pub mod modern;

use synthyrion_vmhost::bus::PortBus;
use synthyrion_vmhost::mem::{FlatRam, GuestMemory};
use synthyrion_vmhost::pci::{PciDevice, PciHost};
use synthyrion_vmhost::pic::PicPair;
use synthyrion_vmhost::pit::Pit;
use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, Verdict, Vmm};
use hypervisor::runloop::GuestRegs;
use std::cell::RefCell;
use std::rc::Rc;

pub const BAR: u16 = 0xC000;
pub const SLOT: u32 = 4;
/// Where memory BAR 1 (the MSI-X table page) of the function under test is placed.
pub const MSIX_BAR: u32 = 0xFD00_0000;
pub const RAM_LEN: usize = 0x40_0000;
pub const QSIZE: u64 = 256;

pub struct Rig {
    pub vmm: Vmm,
    pub ram: FlatRam,
    next_ring: u64,
}

pub fn qual(port: u16, size: u8, is_in: bool) -> u64 {
    let enc = match size {
        1 => 0,
        2 => 1,
        _ => 3,
    };
    enc | (u64::from(is_in) << 3) | (u64::from(port) << 16)
}

impl Rig {
    /// `dev` is placed in slot [`SLOT`] with BAR 0 at [`BAR`]; `ident` comes from the transport.
    pub fn new(ident: synthyrion_vmhost::pci::PciIdent, dev: Box<dyn PciDevice>) -> Rig {
        let mut host = PciHost::new();
        host.add(SLOT as u8, ident, BAR, dev).unwrap();
        let mut vmm = Vmm::new(PortBus::new(), 0, RAM_LEN as u64);
        vmm.install_timer(PicPair::new(), Pit::new()).unwrap();
        vmm.install_pci(host).unwrap();
        Rig { vmm, ram: FlatRam::new(0, RAM_LEN), next_ring: 0x10_0000 }
    }

    /// [`Rig::new`] for a device with a capability list (a modern virtio device).
    pub fn new_with_caps(ident: synthyrion_vmhost::pci::PciIdent, caps: Vec<u8>, dev: Box<dyn PciDevice>) -> Rig {
        let mut host = PciHost::new();
        host.add_with_caps(SLOT as u8, ident, BAR, caps, dev).unwrap();
        let mut vmm = Vmm::new(PortBus::new(), 0, RAM_LEN as u64);
        vmm.install_timer(PicPair::new(), Pit::new()).unwrap();
        vmm.install_pci(host).unwrap();
        Rig { vmm, ram: FlatRam::new(0, RAM_LEN), next_ring: 0x10_0000 }
    }

    /// [`Rig::new_with_caps`] for a function with MSI-X (`nvec` vectors, memory BAR 1 at [`MSIX_BAR`]), on a machine that has a local APIC + I/O APIC (the messages land there).
    /// The local APIC is NOT software-enabled: a test does that through the APIC page like a guest.
    pub fn new_msix(ident: synthyrion_vmhost::pci::PciIdent, caps: Vec<u8>, msix: synthyrion_vmhost::msix::Msix, plant: synthyrion_vmhost::pci::PciPlant, dev: Box<dyn PciDevice>) -> Rig {
        let mut host = PciHost::new().with_plant(plant);
        host.add_with_msix(SLOT as u8, ident, BAR, caps, msix, MSIX_BAR, dev).unwrap();
        let mut vmm = Vmm::new(PortBus::new(), 0, RAM_LEN as u64).with_cpu(synthyrion_vmhost::vmm::CpuModel::Generic64);
        vmm.install_timer(PicPair::new(), Pit::new()).unwrap();
        vmm.install_apic(synthyrion_vmhost::apic_platform::ApicPlatform::new(synthyrion_vmhost::lapic::Lapic::new(), synthyrion_vmhost::ioapic::IoApic::new()));
        vmm.install_pci(host).unwrap();
        Rig { vmm, ram: FlatRam::new(0, RAM_LEN), next_ring: 0x10_0000 }
    }

    /// Claim the next ring-sized region of guest memory (page aligned).
    pub fn alloc_ring(&mut self) -> Ring {
        let r = Ring::at(self.next_ring);
        self.next_ring = r.end;
        r
    }

    fn ctx() -> ExitCtx {
        ExitCtx { regs: GuestRegs::default(), rip: 0x1000, instr_len: 1, rflags: 1 << 9 }
    }

    pub fn out(&mut self, port: u16, size: u8, val: u32) {
        let mut c = Rig::ctx();
        c.regs.rax = u64::from(val);
        assert_eq!(self.vmm.handle(GuestExit::Io { qualification: qual(port, size, false) }, &mut c), Verdict::Resume);
        self.vmm.service(&mut self.ram);
    }

    pub fn inp(&mut self, port: u16, size: u8) -> u32 {
        let mut c = Rig::ctx();
        assert_eq!(self.vmm.handle(GuestExit::Io { qualification: qual(port, size, true) }, &mut c), Verdict::Resume);
        self.vmm.service(&mut self.ram);
        c.regs.rax as u32
    }

    pub fn cfg_read(&mut self, reg: u32) -> u32 {
        self.out(0xCF8, 4, 0x8000_0000 | SLOT << 11 | reg);
        self.inp(0xCFC, 4)
    }

    pub fn cfg_write(&mut self, reg: u32, v: u32) {
        self.out(0xCF8, 4, 0x8000_0000 | SLOT << 11 | reg);
        self.out(0xCFC, 4, v);
    }

    pub fn reg_in(&mut self, off: u16, size: u8) -> u32 {
        self.inp(BAR + off, size)
    }

    pub fn reg_out(&mut self, off: u16, size: u8, v: u32) {
        self.out(BAR + off, size, v)
    }

    /// The Linux-style bring-up: ACKNOWLEDGE, DRIVER, read features, write the ones we take, set up queue 0..n-1, DRIVER_OK. Returns each queue's ring base.
    pub fn bring_up(&mut self, queues: usize, take_features: u32) -> Vec<Ring> {
        self.reg_out(18, 1, 0);
        self.reg_out(18, 1, 1);
        self.reg_out(18, 1, 3);
        let offered = self.reg_in(0, 4);
        self.reg_out(4, 4, offered & take_features);
        let mut rings = Vec::new();
        for q in 0..queues {
            self.reg_out(14, 2, q as u32);
            assert_eq!(self.reg_in(12, 2), QSIZE as u32);
            let r = Ring::at(self.next_ring);
            self.next_ring = r.end;
            self.reg_out(8, 4, (r.desc >> 12) as u32);
            rings.push(r);
        }
        self.reg_out(18, 1, 7);
        rings
    }
}

/// One legacy ring in guest memory; the driver side state (next free descriptor, avail index).
#[derive(Clone, Copy, Debug)]
pub struct Ring {
    pub desc: u64,
    pub avail: u64,
    pub used: u64,
    pub end: u64,
    pub avail_idx: u16,
    pub used_seen: u16,
    pub next_desc: u16,
}

impl Ring {
    pub fn at(desc: u64) -> Ring {
        let avail = desc + 16 * QSIZE;
        let used = (avail + 6 + 2 * QSIZE + 4095) & !4095;
        Ring { desc, avail, used, end: (used + 6 + 8 * QSIZE + 4095) & !4095, avail_idx: 0, used_seen: 0, next_desc: 0 }
    }

    pub fn set_desc(&self, ram: &mut FlatRam, i: u16, addr: u64, len: u32, flags: u16, next: u16) {
        let mut d = [0u8; 16];
        d[0..8].copy_from_slice(&addr.to_le_bytes());
        d[8..12].copy_from_slice(&len.to_le_bytes());
        d[12..14].copy_from_slice(&flags.to_le_bytes());
        d[14..16].copy_from_slice(&next.to_le_bytes());
        ram.write(self.desc + 16 * u64::from(i), &d).unwrap();
    }

    /// Chain `bufs` (addr, len, device_writable) from descriptor `first`, publish it in the avail ring. Returns the head.
    pub fn offer(&mut self, ram: &mut FlatRam, bufs: &[(u64, u32, bool)]) -> u16 {
        let head = self.next_desc;
        for (k, (addr, len, w)) in bufs.iter().enumerate() {
            let i = head + k as u16;
            let more = k + 1 < bufs.len();
            self.set_desc(ram, i, *addr, *len, (if *w { 2 } else { 0 }) | (if more { 1 } else { 0 }), i + 1);
        }
        self.next_desc = head + bufs.len() as u16;
        self.publish(ram, head);
        head
    }

    pub fn publish(&mut self, ram: &mut FlatRam, head: u16) {
        let slot = u64::from(self.avail_idx) % QSIZE;
        ram.write(self.avail + 4 + 2 * slot, &head.to_le_bytes()).unwrap();
        self.avail_idx = self.avail_idx.wrapping_add(1);
        ram.write(self.avail + 2, &self.avail_idx.to_le_bytes()).unwrap();
    }

    pub fn used_idx(&self, ram: &FlatRam) -> u16 {
        let mut b = [0u8; 2];
        ram.read(self.used + 2, &mut b).unwrap();
        u16::from_le_bytes(b)
    }

    /// The `(id, len)` of used element `n`.
    pub fn used_elem(&self, ram: &FlatRam, n: u16) -> (u32, u32) {
        let mut b = [0u8; 8];
        ram.read(self.used + 4 + 8 * (u64::from(n) % QSIZE), &mut b).unwrap();
        (u32::from_le_bytes([b[0], b[1], b[2], b[3]]), u32::from_le_bytes([b[4], b[5], b[6], b[7]]))
    }
}

pub type Shared<T> = Rc<RefCell<T>>;

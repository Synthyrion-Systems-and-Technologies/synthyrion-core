// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U5a evidence (HOST tests): the PCI configuration host and the post-exit `Vmm::service` hook, driven through the VMM's port-I/O exit dispatch exactly as a guest
//! kernel drives them (CF8/CFC for config, BAR ports for the device). HOST strength: models and verdicts, not VT-x.
//! Every property has a PLANT (a deliberately broken host) that the same assertion must convict: see `plants_convict`.

use synthyrion_vmhost::bus::{PortBus, PortDevice};
use synthyrion_vmhost::mem::{FlatRam, GuestMemory};
use synthyrion_vmhost::pci::{HostBridge, PciDevice, PciError, PciHost, PciIdent, PciPlant};
use synthyrion_vmhost::pic::PicPair;
use synthyrion_vmhost::pit::Pit;
use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, Verdict, Vmm};
use hypervisor::runloop::GuestRegs;

const IF: u64 = 1 << 9;
const BAR: u16 = 0xC040;
const MAILBOX: u64 = 0x10_0000;

/// A device with a 16-byte I/O BAR: offset 0 is a doorbell (service then reads a u32 at MAILBOX, writes it + 1 at MAILBOX + 4 and asserts the line until offset 4 is
/// read), offset 8 a scratch register.
struct Probe {
    doorbell: bool,
    level: bool,
    scratch: u32,
}

impl PciDevice for Probe {
    fn io_read(&mut self, _bar: u8, off: u32, _size: u8) -> u32 {
        match off {
            4 => {
                self.level = false; // reading the status acknowledges the interrupt
                1
            }
            8 => self.scratch,
            _ => 0,
        }
    }
    fn io_write(&mut self, _bar: u8, off: u32, _size: u8, v: u32) {
        match off {
            0 => self.doorbell = true,
            8 => self.scratch = v,
            _ => {}
        }
    }
    fn service(&mut self, mem: &mut dyn GuestMemory) -> bool {
        if self.doorbell {
            self.doorbell = false;
            let mut b = [0u8; 4];
            if mem.read(MAILBOX, &mut b).is_ok() {
                let _ = mem.write(MAILBOX + 4, &(u32::from_le_bytes(b).wrapping_add(1)).to_le_bytes());
                self.level = true;
            }
        }
        self.level
    }
}

fn ident() -> PciIdent {
    PciIdent { vendor: 0x1AF4, device: 0x1000, class: 0x078000, revision: 0, subsys_vendor: 0x1AF4, subsys_id: 3, irq: 10, bar0_size: 16 }
}

fn vmm(plant: PciPlant) -> Vmm {
    let mut host = PciHost::new().with_plant(plant);
    host.add(3, ident(), BAR, Box::new(Probe { doorbell: false, level: false, scratch: 0 })).unwrap();
    let mut v = Vmm::new(PortBus::new(), MAILBOX, 0x1000);
    v.install_timer(PicPair::new(), Pit::new()).unwrap();
    v.install_pci(host).unwrap();
    v
}

fn ctx() -> ExitCtx {
    ExitCtx { regs: GuestRegs::default(), rip: 0x1000, instr_len: 1, rflags: IF }
}

fn qual(port: u16, size: u8, is_in: bool) -> u64 {
    let enc = match size {
        1 => 0,
        2 => 1,
        _ => 3,
    };
    enc | (u64::from(is_in) << 3) | (u64::from(port) << 16)
}

fn out(v: &mut Vmm, port: u16, size: u8, val: u32) {
    let mut c = ctx();
    c.regs.rax = u64::from(val);
    assert_eq!(v.handle(GuestExit::Io { qualification: qual(port, size, false) }, &mut c), Verdict::Resume);
}

fn inp(v: &mut Vmm, port: u16, size: u8) -> u32 {
    let mut c = ctx();
    c.regs.rax = 0xDEAD_BEEF_0000_0000;
    assert_eq!(v.handle(GuestExit::Io { qualification: qual(port, size, true) }, &mut c), Verdict::Resume);
    c.regs.rax as u32
}

fn cfg_addr(dev: u32, func: u32, reg: u32) -> u32 {
    0x8000_0000 | dev << 11 | func << 8 | reg
}

fn cfg_read(v: &mut Vmm, dev: u32, func: u32, reg: u32) -> u32 {
    out(v, 0xCF8, 4, cfg_addr(dev, func, reg & !3));
    inp(v, 0xCFC, 4)
}

fn cfg_write(v: &mut Vmm, dev: u32, reg: u32, val: u32) {
    out(v, 0xCF8, 4, cfg_addr(dev, 0, reg & !3));
    out(v, 0xCFC, 4, val);
}

#[test]
fn identification_registers_read_back() {
    let mut v = vmm(PciPlant::None);
    assert_eq!(cfg_read(&mut v, 3, 0, 0), 0x1000_1AF4);
    assert_eq!(cfg_read(&mut v, 3, 0, 8), 0x0780_0000);
    assert_eq!(cfg_read(&mut v, 3, 0, 0x2C), 0x0003_1AF4);
    // narrow reads of the same dword
    out(&mut v, 0xCF8, 4, cfg_addr(3, 0, 0));
    assert_eq!(inp(&mut v, 0xCFC, 2), 0x1AF4);
    assert_eq!(inp(&mut v, 0xCFE, 2), 0x1000);
    assert_eq!(inp(&mut v, 0xCFD, 1), 0x1A);
    // the address register reads back
    assert_eq!(inp(&mut v, 0xCF8, 4), cfg_addr(3, 0, 0));
}

#[test]
fn absent_devices_read_all_ones() {
    let mut v = vmm(PciPlant::None);
    assert_eq!(cfg_read(&mut v, 0, 0, 0), 0xFFFF_FFFF); // empty slot
    assert_eq!(cfg_read(&mut v, 3, 1, 0), 0xFFFF_FFFF); // function 1 of a single-function device
    out(&mut v, 0xCF8, 4, cfg_addr(3, 0, 0) | 1 << 16); // bus 1
    assert_eq!(inp(&mut v, 0xCFC, 4), 0xFFFF_FFFF);
    out(&mut v, 0xCF8, 4, cfg_addr(3, 0, 0) & !0x8000_0000); // enable bit clear
    assert_eq!(inp(&mut v, 0xCFC, 4), 0xFFFF_FFFF);
}

#[test]
fn bar_sizing_and_reprogramming() {
    let mut v = vmm(PciPlant::None);
    assert_eq!(cfg_read(&mut v, 3, 0, 0x10), u32::from(BAR) | 1);
    cfg_write(&mut v, 3, 0x10, 0xFFFF_FFFF);
    assert_eq!(cfg_read(&mut v, 3, 0, 0x10), 0xFFFF_FFF1); // size 16: low 4 bits are the type
    cfg_write(&mut v, 3, 0x10, 0xC100);
    assert_eq!(cfg_read(&mut v, 3, 0, 0x10), 0xC101);
    // the device moved: the old window is dead, the new one answers
    out(&mut v, 0xC100 + 8, 4, 77);
    assert_eq!(inp(&mut v, 0xC100 + 8, 4), 77);
    assert_eq!(inp(&mut v, BAR + 8, 4), 0xFFFF_FFFF);
}

#[test]
fn identification_and_unknown_registers_are_read_only() {
    let mut v = vmm(PciPlant::None);
    cfg_write(&mut v, 3, 0x00, 0);
    cfg_write(&mut v, 3, 0x08, 0);
    assert_eq!(cfg_read(&mut v, 3, 0, 0), 0x1000_1AF4);
    assert_eq!(cfg_read(&mut v, 3, 0, 8), 0x0780_0000);
    // interrupt line is writable, pin is not
    assert_eq!(cfg_read(&mut v, 3, 0, 0x3C), 0x10A);
    cfg_write(&mut v, 3, 0x3C, 0xFFFF_FF05);
    assert_eq!(cfg_read(&mut v, 3, 0, 0x3C) & 0xFFFF, 0x105);
}

#[test]
fn io_decode_follows_the_command_register() {
    let mut v = vmm(PciPlant::None);
    out(&mut v, BAR + 8, 4, 5);
    assert_eq!(inp(&mut v, BAR + 8, 4), 5);
    cfg_write(&mut v, 3, 0x04, 0); // I/O space off
    assert_eq!(inp(&mut v, BAR + 8, 4), 0xFFFF_FFFF);
    cfg_write(&mut v, 3, 0x04, 0xFFFF); // only I/O + bus master stick
    assert_eq!(cfg_read(&mut v, 3, 0, 4), 5);
    assert_eq!(inp(&mut v, BAR + 8, 4), 5);
    // a BAR programmed outside the window is not decoded
    cfg_write(&mut v, 3, 0x10, 0x1000);
    assert_eq!(inp(&mut v, 0x1000 + 8, 4), 0xFFFF_FFFF);
}

#[test]
fn service_gives_the_device_guest_memory_and_raises_its_line() {
    let mut v = vmm(PciPlant::None);
    let mut ram = FlatRam::new(MAILBOX, 0x1000);
    ram.write(MAILBOX, &41u32.to_le_bytes()).unwrap();
    // nothing happens before the doorbell
    assert_eq!(v.service(&mut ram), 0);
    out(&mut v, BAR, 4, 1); // doorbell: the device cannot touch memory here
    let mut b = [0u8; 4];
    ram.read(MAILBOX + 4, &mut b).unwrap();
    assert_eq!(u32::from_le_bytes(b), 0);
    assert_eq!(v.service(&mut ram), 1);
    ram.read(MAILBOX + 4, &mut b).unwrap();
    assert_eq!(u32::from_le_bytes(b), 42);
    // level: no second raise while the line stays asserted
    assert_eq!(v.service(&mut ram), 0);
    // acknowledge (read status), then a second doorbell raises again
    assert_eq!(inp(&mut v, BAR + 4, 4), 1);
    assert_eq!(v.service(&mut ram), 0);
    out(&mut v, BAR, 4, 1);
    assert_eq!(v.service(&mut ram), 1);
}

#[test]
fn registration_refusals() {
    let mut h = PciHost::new();
    let d = || Box::new(Probe { doorbell: false, level: false, scratch: 0 });
    assert_eq!(h.add(32, ident(), BAR, d()), Err(PciError::BadSlot));
    h.add(1, ident(), BAR, d()).unwrap();
    assert_eq!(h.add(1, ident(), BAR, d()), Err(PciError::SlotTaken));
    let mut bad = ident();
    bad.bar0_size = 12;
    assert_eq!(h.add(2, bad, BAR, d()), Err(PciError::BadBar));
    bad.bar0_size = 2;
    assert_eq!(h.add(2, bad, BAR, d()), Err(PciError::BadBar));
    // a second host cannot claim the same ports
    let mut v = Vmm::new(PortBus::new(), MAILBOX, 0x1000);
    v.install_pci(PciHost::new()).unwrap();
    assert!(v.install_pci(PciHost::new()).is_err());
}

#[test]
fn plants_convict() {
    // BAR sizing without the mask
    let mut v = vmm(PciPlant::BarSizeNoMask);
    cfg_write(&mut v, 3, 0x10, 0xFFFF_FFFF);
    assert_ne!(cfg_read(&mut v, 3, 0, 0x10), 0xFFFF_FFF1, "BarSizeNoMask must break sizing");
    // function aliasing
    let mut v = vmm(PciPlant::FunctionAliases);
    assert_ne!(cfg_read(&mut v, 3, 1, 0), 0xFFFF_FFFF, "FunctionAliases must make function 1 appear");
    // absent reads zero
    let mut v = vmm(PciPlant::AbsentReadsZero);
    assert_ne!(cfg_read(&mut v, 0, 0, 0), 0xFFFF_FFFF);
    // no service
    let mut v = vmm(PciPlant::NoService);
    let mut ram = FlatRam::new(MAILBOX, 0x1000);
    out(&mut v, BAR, 4, 1);
    assert_eq!(v.service(&mut ram), 0, "NoService must leave the doorbell unanswered");
    let mut b = [0u8; 4];
    ram.read(MAILBOX + 4, &mut b).unwrap();
    assert_eq!(u32::from_le_bytes(b), 0);
    // irq never lowers: raised again on a later service although the device is quiet
    let mut v = vmm(PciPlant::IrqNeverLowers);
    let mut ram = FlatRam::new(MAILBOX, 0x1000);
    out(&mut v, BAR, 4, 1);
    assert_eq!(v.service(&mut ram), 1);
    assert_eq!(inp(&mut v, BAR + 4, 4), 1); // ack
    assert!(v.service(&mut ram) > 0, "IrqNeverLowers must re-raise a line the device lowered");
}

#[allow(dead_code)]
fn _port_device_is_object_safe(_: &dyn PortDevice) {}

#[test]
fn a_host_bridge_gives_linux_a_bus_it_accepts() {
    // Linux's pci_sanity_check wants a host bridge (class 0x0600) on bus 0: slot 0 holds one, it has no I/O BAR, and the other slots are untouched
    let mut host = PciHost::new();
    host.add(0, HostBridge::IDENT, 0, Box::new(HostBridge)).unwrap();
    host.add(3, ident(), BAR, Box::new(Probe { doorbell: false, level: false, scratch: 0 })).unwrap();
    let mut v = Vmm::new(PortBus::new(), MAILBOX, 0x1000);
    v.install_timer(PicPair::new(), Pit::new()).unwrap();
    v.install_pci(host).unwrap();
    assert_eq!(cfg_read(&mut v, 0, 0, 8) >> 8, 0x06_00_00, "class code of slot 0 is a host bridge");
    assert_eq!(cfg_read(&mut v, 0, 0, 0), 0x0008_1B36);
    cfg_write(&mut v, 0, 0x10, 0xFFFF_FFFF);
    assert_eq!(cfg_read(&mut v, 0, 0, 0x10), 0, "a bridge with no BAR reads zero there");
    assert_eq!(cfg_read(&mut v, 3, 0, 0) & 0xFFFF, 0x1AF4, "the device is still found");
    assert_eq!(cfg_read(&mut v, 1, 0, 0), 0xFFFF_FFFF);
}

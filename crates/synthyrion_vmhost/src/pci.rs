// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A PCI configuration host for the user-level VMM (F27a U5a): configuration mechanism #1 (ports 0xCF8 address / 0xCFC data), bus 0, functions 0 of devices 0..31, each with a
//! 256-byte type-0 header and up to six I/O BARs, plus the I/O window the BARs decode into. Written from the PCI Local Bus Specification's configuration header and the
//! mechanism-#1 register description (facts, not ported source).
//!
//! Devices never see guest memory from a port access (a port write has no memory handle). A device that needs memory (a virtio queue notify) records the notification in its
//! `io_write`, and [`PciHost::service`] -- which `Vmm::service` calls after each exit with the guest's memory -- gives it the memory and collects the interrupt lines to raise.
//!
//! I/O BARs decode only inside [`IO_WINDOW_FIRST`]..=[`IO_WINDOW_LAST`]: a BAR the guest programs outside it is not decoded (the access is an unclaimed port).

use crate::bus::PortDevice;
use crate::mem::GuestMemory;
use crate::msix::{self, Message, Msix};
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
use core::cell::RefCell;

pub const CONFIG_ADDRESS: u16 = 0xCF8;
pub const CONFIG_DATA: u16 = 0xCFC;
/// The first port of the window I/O BARs decode into.
pub const IO_WINDOW_FIRST: u16 = 0xC000;
/// The last port of that window (it stops short of 0xCF8).
pub const IO_WINDOW_LAST: u16 = 0xCEFF;

/// A device behind the host.
pub trait PciDevice {
    /// A read of `size` bytes at `off` inside BAR `bar`.
    fn io_read(&mut self, bar: u8, off: u32, size: u8) -> u32;
    fn io_write(&mut self, bar: u8, off: u32, size: u8, value: u32);
    /// Called with guest memory after an exit; do the queued work. Returns whether the interrupt line is asserted (level).
    fn service(&mut self, mem: &mut dyn GuestMemory) -> bool;
    /// The guest set or cleared the I/O-enable bit etc.; a device may ignore it.
    fn reset(&mut self) {}
    /// MSI-X vectors the device fired during the last service (drained by the host, which owns the table and decides whether the message may be sent).
    fn take_msix(&mut self) -> Vec<u16> {
        Vec::new()
    }
}

/// What a device is: the identification registers of the header.
#[derive(Clone, Copy, Debug)]
pub struct PciIdent {
    pub vendor: u16,
    pub device: u16,
    /// Class code, subclass, programming interface packed as `class << 16 | subclass << 8 | prog_if`.
    pub class: u32,
    pub revision: u8,
    pub subsys_vendor: u16,
    pub subsys_id: u16,
    /// The PIC line (0..15) the device is wired to; written into Interrupt Line.
    pub irq: u8,
    /// Size in bytes of the I/O BAR 0 (a power of two >= 4), or 0 for none.
    pub bar0_size: u32,
}

/// A defect to plant (a deliberately broken host) so a named test can convict it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PciPlant {
    None,
    /// BAR sizing: writing all ones reads back all ones instead of the size mask.
    BarSizeNoMask,
    /// Function numbers other than 0 alias function 0.
    FunctionAliases,
    /// An absent device reads as zero instead of all ones.
    AbsentReadsZero,
    /// `service` never reaches the devices.
    NoService,
    /// The interrupt line stays raised after the device lowers it (the controller is told on every service).
    IrqNeverLowers,
    /// The memory BAR is decoded although the guest left the Memory Space bit of the command register clear.
    MmioIgnoresMemoryEnable,
    /// The INTx line is still raised while MSI-X is enabled (the guest got the same interrupt twice).
    IntxNotDisabled,
}

struct Slot {
    ident: PciIdent,
    command: u16,
    bar0: u32,
    irq_line: u8,
    dev: Box<dyn PciDevice>,
    irq_was: bool,
    /// The capability list: the bytes of configuration space from offset [`CAP_BASE`] on (empty: no list, the header's Capabilities Pointer reads 0 and the Status list bit is clear).
    caps: Vec<u8>,
    /// MSI-X, when the function has it: the capability sits at `msix_off` (after `caps`), the table and pending bits in memory BAR 1 at `bar1`.
    msix: Option<Msix>,
    msix_off: usize,
    bar1: u32,
}

/// Where the capability list starts in the 256-byte header (the first byte after the 64-byte type-0 header).
pub const CAP_BASE: usize = 0x40;

/// The host.
pub struct PciHost {
    slots: [Option<Slot>; 32],
    addr: u32,
    plant: PciPlant,
    /// Messages MSI-X vectors produced during [`PciHost::service`] (drained by [`PciHost::take_msis`]).
    msis: Vec<Message>,
    /// Config accesses to an absent device or an unsupported bus/function.
    pub absent_accesses: u64,
}

/// A refused registration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PciError {
    BadSlot,
    SlotTaken,
    /// BAR size zero-or-not-a-power-of-two, or smaller than 4.
    BadBar,
    /// A capability list that does not fit the header.
    BadCaps,
}

impl Default for PciHost {
    fn default() -> PciHost {
        PciHost::new()
    }
}

impl PciHost {
    pub fn new() -> PciHost {
        PciHost { slots: core::array::from_fn(|_| None), addr: 0, plant: PciPlant::None, msis: Vec::new(), absent_accesses: 0 }
    }

    pub fn with_plant(mut self, p: PciPlant) -> PciHost {
        self.plant = p;
        self
    }

    /// Put `dev` in `slot` (0..31). The I/O BAR 0 starts at `bar0_base` (the firmware's assignment; a guest may reprogram it).
    pub fn add(&mut self, slot: u8, ident: PciIdent, bar0_base: u16, dev: Box<dyn PciDevice>) -> Result<(), PciError> {
        self.add_with_caps(slot, ident, bar0_base, Vec::new(), dev)
    }

    /// [`PciHost::add`] with a read-only capability list (`caps` = the config-space bytes from [`CAP_BASE`]; refused when longer than the 192 bytes the header has room for).
    pub fn add_with_caps(&mut self, slot: u8, ident: PciIdent, bar0_base: u16, caps: Vec<u8>, dev: Box<dyn PciDevice>) -> Result<(), PciError> {
        self.add_full(slot, ident, bar0_base, caps, None, dev)
    }

    /// [`PciHost::add_with_caps`] plus MSI-X: `msix` = the state, `bar1_base` the base address of memory BAR 1. The MSI-X capability is chained after the last capability in
    /// `caps` and the table and pending-bit array are served from the 4 KiB memory BAR.
    pub fn add_with_msix(&mut self, slot: u8, ident: PciIdent, bar0_base: u16, caps: Vec<u8>, msix: Msix, bar1_base: u32, dev: Box<dyn PciDevice>) -> Result<(), PciError> {
        self.add_full(slot, ident, bar0_base, caps, Some((msix, bar1_base)), dev)
    }

    fn add_full(&mut self, slot: u8, ident: PciIdent, bar0_base: u16, caps: Vec<u8>, msix: Option<(Msix, u32)>, dev: Box<dyn PciDevice>) -> Result<(), PciError> {
        let mut caps = caps;
        let mut msix_off = 0usize;
        if msix.is_some() {
            // the MSI-X capability goes after the existing ones, dword aligned; the last existing capability's `next` is patched to point at it
            while caps.len() % 4 != 0 {
                caps.push(0);
            }
            msix_off = CAP_BASE + caps.len();
            if msix_off + msix::CAP_LEN > 0x100 {
                return Err(PciError::BadCaps);
            }
            let mut at = 0usize;
            let mut hops = 0;
            while at + 1 < caps.len() && hops < 48 {
                let next = usize::from(caps[at + 1]);
                if next == 0 {
                    caps[at + 1] = msix_off as u8;
                    break;
                }
                at = match next.checked_sub(CAP_BASE) {
                    Some(a) => a,
                    None => return Err(PciError::BadCaps),
                };
                hops += 1;
            }
        }
        if caps.len() > 0x100 - CAP_BASE {
            return Err(PciError::BadCaps);
        }
        let s = self.slots.get_mut(usize::from(slot)).ok_or(PciError::BadSlot)?;
        if s.is_some() {
            return Err(PciError::SlotTaken);
        }
        if ident.bar0_size != 0 && (ident.bar0_size < 4 || !ident.bar0_size.is_power_of_two()) {
            return Err(PciError::BadBar);
        }
        let (msix, bar1) = match msix {
            Some((m, b)) => (Some(m), b & !(msix::BAR_SIZE - 1)),
            None => (None, 0),
        };
        *s = Some(Slot { ident, command: 0x0001, bar0: u32::from(bar0_base) & !(ident.bar0_size.max(1) - 1) | 1, irq_line: ident.irq, dev, irq_was: false, caps, msix, msix_off, bar1 });
        Ok(())
    }

    fn target(&self) -> Option<(usize, u8)> {
        if self.addr & 0x8000_0000 == 0 {
            return None;
        }
        let bus = (self.addr >> 16) & 0xFF;
        let dev = ((self.addr >> 11) & 0x1F) as usize;
        let func = ((self.addr >> 8) & 7) as u8;
        let reg = (self.addr & 0xFC) as u8;
        if bus != 0 || (func != 0 && self.plant != PciPlant::FunctionAliases) {
            return None;
        }
        let _ = reg;
        Some((dev, 0))
    }

    /// The 32-bit config register at the selected address, or all ones (absent).
    fn config_dword(&self, slot: &Slot, reg: u8) -> u32 {
        let id = &slot.ident;
        match reg {
            0x00 => u32::from(id.vendor) | u32::from(id.device) << 16,
            0x04 => u32::from(slot.command) | if slot.caps.is_empty() && slot.msix.is_none() { 0 } else { 0x0010 << 16 }, // status: bit 4 = a capability list exists
            0x08 => id.class << 8 | u32::from(id.revision),
            0x0C => 0, // cache line, latency, header type 0, BIST
            0x10 if id.bar0_size != 0 => slot.bar0,
            0x34 if !slot.caps.is_empty() => CAP_BASE as u32, // Capabilities Pointer
            0x34 if slot.msix.is_some() => slot.msix_off as u32,
            0x14 if slot.msix.is_some() => slot.bar1, // memory BAR 1 (32-bit, not prefetchable): the MSI-X table and pending bits
            r if slot.msix.is_some() && usize::from(r) >= slot.msix_off && usize::from(r) < slot.msix_off + msix::CAP_LEN => {
                // the last capability in the chain: next = 0
                slot.msix.as_ref().map_or(0, |m| m.cap_dword(usize::from(r) - slot.msix_off, 0))
            }
            r if usize::from(r) >= CAP_BASE && usize::from(r) < CAP_BASE + slot.caps.len() => {
                let at = usize::from(r) - CAP_BASE;
                (0..4).map(|i| u32::from(slot.caps.get(at + i).copied().unwrap_or(0)) << (8 * i)).sum()
            }
            0x2C => u32::from(id.subsys_vendor) | u32::from(id.subsys_id) << 16,
            0x3C => u32::from(slot.irq_line) | 1 << 8, // interrupt pin INTA#
            _ => 0,
        }
    }

    fn config_read(&mut self, port: u16, size: u8) -> u32 {
        let absent = if self.plant == PciPlant::AbsentReadsZero { 0 } else { u32::MAX };
        let Some((d, _)) = self.target() else {
            if self.addr & 0x8000_0000 != 0 {
                self.absent_accesses += 1;
            }
            return absent;
        };
        let reg = (self.addr & 0xFC) as u8;
        let Some(slot) = self.slots[d].as_ref() else {
            self.absent_accesses += 1;
            return absent;
        };
        let dw = self.config_dword(slot, reg);
        let shift = u32::from(port - CONFIG_DATA) * 8;
        (dw >> shift) & mask(size)
    }

    fn config_write(&mut self, port: u16, size: u8, value: u32) {
        let Some((d, _)) = self.target() else { return };
        let reg = (self.addr & 0xFC) as u8;
        let plant = self.plant;
        let Some(slot) = self.slots[d].as_mut() else { return };
        let shift = u32::from(port - CONFIG_DATA) * 8;
        let m = mask(size) << shift;
        let merged = |old: u32| (old & !m) | ((value << shift) & m);
        match reg {
            0x04 => slot.command = (merged(u32::from(slot.command)) & if slot.msix.is_some() { 0x0407 } else { 0x0005 }) as u16, // I/O space, bus master (and, with MSI-X: memory space, INTx disable); the rest reads zero
            0x14 if slot.msix.is_some() => slot.bar1 = merged(slot.bar1) & !(msix::BAR_SIZE - 1),
            r if slot.msix.is_some() && usize::from(r) >= slot.msix_off && usize::from(r) < slot.msix_off + msix::CAP_LEN => {
                let off = usize::from(r) - slot.msix_off;
                if let Some(mx) = slot.msix.as_mut() {
                    mx.cap_write(off, m, value << shift);
                }
            }
            0x10 if slot.ident.bar0_size != 0 => {
                let v = merged(slot.bar0);
                let size_mask = !(slot.ident.bar0_size - 1);
                slot.bar0 = if plant == PciPlant::BarSizeNoMask { v | 1 } else { (v & size_mask & 0xFFFF_FFFC) | 1 };
            }
            0x3C => slot.irq_line = (merged(u32::from(slot.irq_line) | 1 << 8) & 0xFF) as u8,
            _ => {} // identification and everything else is read-only
        }
    }

    fn mmio_slot(&mut self, gpa: u64) -> Option<(&mut Slot, u32)> {
        let plant = self.plant;
        for s in self.slots.iter_mut().flatten() {
            if s.msix.is_none() || (s.command & 2 == 0 && plant != PciPlant::MmioIgnoresMemoryEnable) {
                continue;
            }
            let base = u64::from(s.bar1);
            if base != 0 && gpa >= base && gpa < base + u64::from(msix::BAR_SIZE) {
                return Some((s, (gpa - base) as u32));
            }
        }
        None
    }

    /// Whether `gpa` is inside a memory BAR the guest has enabled (an MSI-X table page).
    pub fn mmio_contains(&mut self, gpa: u64) -> bool {
        self.mmio_slot(gpa).is_some()
    }

    /// A guest read of `size` bytes at `gpa` in an MSI-X memory BAR (zero when no BAR decodes it).
    pub fn mmio_read(&mut self, gpa: u64, size: u8) -> u32 {
        match self.mmio_slot(gpa) {
            Some((s, off)) => s.msix.as_ref().map_or(0, |m| m.bar_read(off, size)),
            None => 0,
        }
    }

    pub fn mmio_write(&mut self, gpa: u64, size: u8, value: u32) {
        if let Some((s, off)) = self.mmio_slot(gpa) {
            if let Some(m) = s.msix.as_mut() {
                m.bar_write(off, size, value);
            }
        }
    }

    /// The messages MSI-X vectors produced since the last call.
    pub fn take_msis(&mut self) -> Vec<Message> {
        core::mem::take(&mut self.msis)
    }

    /// The MSI-X state of the function in `slot` (diagnostics and the Linux scene's evidence).
    pub fn msix_state(&self, slot: u8) -> Option<&Msix> {
        self.slots.get(usize::from(slot))?.as_ref()?.msix.as_ref()
    }

    fn io_target(&mut self, port: u16) -> Option<(&mut Slot, u32)> {
        for s in self.slots.iter_mut().flatten() {
            if s.command & 1 == 0 || s.ident.bar0_size == 0 {
                continue;
            }
            let base = s.bar0 & !3;
            if base < u32::from(IO_WINDOW_FIRST) || base + s.ident.bar0_size - 1 > u32::from(IO_WINDOW_LAST) {
                continue;
            }
            let p = u32::from(port);
            if p >= base && p < base + s.ident.bar0_size {
                return Some((s, p - base));
            }
        }
        None
    }

    /// Give every device the guest's memory and collect the lines to raise: a line is returned once per rising edge of the device's level (and on every call under
    /// [`PciPlant::IrqNeverLowers`]).
    pub fn service(&mut self, mem: &mut dyn GuestMemory) -> Vec<u8> {
        let mut raise = Vec::new();
        if self.plant == PciPlant::NoService {
            return raise;
        }
        let never = self.plant == PciPlant::IrqNeverLowers;
        let intx_plant = self.plant == PciPlant::IntxNotDisabled;
        for s in self.slots.iter_mut().flatten() {
            let level = s.dev.service(mem);
            let msix_on = s.msix.as_ref().is_some_and(|m| m.enabled());
            // MSI-X vectors the device fired: the host owns the table and the masks (a held vector waits in the pending bits)
            if let Some(m) = s.msix.as_mut() {
                for v in s.dev.take_msix() {
                    if let Some(msg) = m.fire(v) {
                        self.msis.push(msg);
                    }
                }
                self.msis.extend(m.release());
            }
            // with MSI-X enabled the INTx line is off (PCI spec 6.8.2.2) -- and so is it when the guest set the INTx-disable bit
            let intx_off = (msix_on && !intx_plant) || s.command & 0x0400 != 0;
            let level = level && !intx_off;
            if (level && !s.irq_was) || (never && s.irq_was) {
                raise.push(s.irq_line);
            }
            s.irq_was = level || (never && s.irq_was);
        }
        raise
    }
}

const fn mask(size: u8) -> u32 {
    match size {
        1 => 0xFF,
        2 => 0xFFFF,
        _ => 0xFFFF_FFFF,
    }
}

/// Ports 0xCF8..=0xCFF of the host, shared with the I/O window.
pub struct PciConfigPorts(pub Rc<RefCell<PciHost>>);

impl PortDevice for PciConfigPorts {
    fn port_read(&mut self, port: u16, size: u8) -> u32 {
        let mut h = self.0.borrow_mut();
        if port < CONFIG_DATA {
            let shift = u32::from(port - CONFIG_ADDRESS) * 8;
            (h.addr >> shift) & mask(size)
        } else {
            h.config_read(port, size)
        }
    }

    fn port_write(&mut self, port: u16, size: u8, value: u32) {
        let mut h = self.0.borrow_mut();
        if port < CONFIG_DATA {
            let shift = u32::from(port - CONFIG_ADDRESS) * 8;
            let m = mask(size) << shift;
            h.addr = (h.addr & !m) | ((value << shift) & m);
        } else {
            h.config_write(port, size, value);
        }
    }
}

/// The I/O window: forwards a port access to whichever device's BAR 0 currently decodes it; an undecoded port reads as all ones.
pub struct PciIoWindow(pub Rc<RefCell<PciHost>>);

impl PortDevice for PciIoWindow {
    fn port_read(&mut self, port: u16, size: u8) -> u32 {
        match self.0.borrow_mut().io_target(port) {
            Some((s, off)) => s.dev.io_read(0, off, size),
            None => u32::MAX,
        }
    }

    fn port_write(&mut self, port: u16, size: u8, value: u32) {
        if let Some((s, off)) = self.0.borrow_mut().io_target(port) {
            s.dev.io_write(0, off, size, value);
        }
    }
}

/// A device shared between the host and its owner (so the owner can feed a console its input or read a disk back while the guest runs).
impl<T: PciDevice> PciDevice for Rc<RefCell<T>> {
    fn io_read(&mut self, bar: u8, off: u32, size: u8) -> u32 {
        self.borrow_mut().io_read(bar, off, size)
    }
    fn io_write(&mut self, bar: u8, off: u32, size: u8, value: u32) {
        self.borrow_mut().io_write(bar, off, size, value)
    }
    fn service(&mut self, mem: &mut dyn GuestMemory) -> bool {
        self.borrow_mut().service(mem)
    }
    fn reset(&mut self) {
        self.borrow_mut().reset()
    }
    fn take_msix(&mut self) -> Vec<u16> {
        self.borrow_mut().take_msix()
    }
}

/// A PCI host bridge at bus 0, device 0 (class 0x0600): Linux's direct configuration access (`pci_sanity_check`) refuses a bus on which it finds no host bridge, VGA device or
/// Intel/Compaq vendor id ("PCI: Fatal: No config space access function found / System does not support PCI"), so a bus of virtio devices alone is invisible to it. The class is what
/// matters; the ids are placeholders (with vendor 0x1AF4 the guest's virtio-pci driver tried to bind the bridge, seen 2026-11-01).
pub struct HostBridge;

impl HostBridge {
    pub const IDENT: PciIdent = PciIdent { vendor: 0x1B36, device: 0x0008, class: 0x06_00_00, revision: 0, subsys_vendor: 0, subsys_id: 0, irq: 0, bar0_size: 0 };
}

impl PciDevice for HostBridge {
    fn io_read(&mut self, _bar: u8, _off: u32, _size: u8) -> u32 {
        u32::MAX
    }
    fn io_write(&mut self, _bar: u8, _off: u32, _size: u8, _value: u32) {}
    fn service(&mut self, _mem: &mut dyn GuestMemory) -> bool {
        false
    }
}

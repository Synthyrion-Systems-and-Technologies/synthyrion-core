// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The LEGACY virtio-over-PCI transport (virtio 1.x spec section 4.1.4.8, "legacy interface"), BAR 0 in I/O space, written from the register table (facts, not ported
//! source). Why legacy and not virtio-mmio: the VMM has no MMIO bus (it would need instruction decoding on EPT violations), whereas port I/O exits carry everything.
//!
//! Registers (BAR 0): 0 device features (R, 32 bit) | 4 driver features (W) | 8 queue PFN (RW) | 12 queue size (R, 16) | 14 queue select (RW, 16) | 16 queue notify (W, 16) |
//! 18 status (RW, 8) | 19 ISR (R, 8, read clears) | 20.. device configuration. Queue layout is the legacy one: descriptors at `PFN << 12`, the avail ring right after
//! them, the used ring at the next 4096 boundary.
//!
//! A port access has no guest memory, so the transport only RECORDS what the driver did (a PFN written, a queue notified); [`PciDevice::service`] arms queues and runs the
//! backend with the memory. A queue error (a malformed chain, a ring outside memory) never panics and never acts on the half-read request: the device sets
//! DEVICE_NEEDS_RESET (0x40) and the ISR configuration-change bit and stops servicing that queue until the driver resets it.

use crate::mem::GuestMemory;
use crate::pci::{PciDevice, PciIdent};
use crate::virtq::{Queue, QueueError, VirtqPlant, QUEUE_NUM_MAX};
use alloc::vec::Vec;

pub const STATUS_ACKNOWLEDGE: u8 = 1;
pub const STATUS_DRIVER: u8 = 2;
pub const STATUS_DRIVER_OK: u8 = 4;
pub const STATUS_NEEDS_RESET: u8 = 0x40;
pub const STATUS_FAILED: u8 = 0x80;
pub const ISR_QUEUE: u8 = 1;
pub const ISR_CONFIG: u8 = 2;

/// The virtio vendor id and the legacy PCI device id base (0x1000 + type - 1 for the original devices; transitional ids 0x1000..=0x103F).
pub const VIRTIO_VENDOR: u16 = 0x1AF4;

/// The transitional PCI device id for a virtio device type (virtio 1.x spec 4.1.2.1): net 0x1000, block 0x1001, balloon 0x1002, console 0x1003, SCSI 0x1004, entropy 0x1005,
/// 9P 0x1009. Any other type gets 0x1000 + type - 1 inside the transitional range; a driver uses the SUBSYSTEM id as the virtio type for these ids.
pub fn transitional_pci_id(virtio_type: u32) -> u16 {
    match virtio_type {
        1 => 0x1000,
        2 => 0x1001,
        5 => 0x1002,
        3 => 0x1003,
        8 => 0x1004,
        4 => 0x1005,
        9 => 0x1009,
        t => 0x1000u16.saturating_add((t as u16).saturating_sub(1)).min(0x103F),
    }
}

/// What a virtio device does with a queue.
pub trait VirtioBackend {
    /// Virtio device type (1 net, 2 block, 3 console, ...).
    fn device_id(&self) -> u32;
    /// The PCI class code (`class << 16 | subclass << 8`).
    fn pci_class(&self) -> u32;
    /// Feature bits 0..31 on offer.
    fn features(&self) -> u32;
    fn queue_count(&self) -> usize;
    /// Read `size` bytes of device configuration at `off` (little endian; out of range reads zero).
    fn config_read(&self, off: u32, size: u8) -> u32;
    fn config_write(&mut self, _off: u32, _size: u8, _value: u32) {}
    /// Work queue `q`. Returns whether buffers were returned to the driver (an interrupt is due).
    fn process(&mut self, q: usize, queue: &mut Queue, mem: &mut dyn GuestMemory) -> Result<bool, QueueError>;
    /// Queue `q` has work without a notify (e.g. host input waiting for receive buffers).
    fn wants_service(&self, _q: usize) -> bool {
        false
    }
    fn reset(&mut self) {}
}

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VirtioPlant {
    None,
    /// A queue error is ignored instead of flagging DEVICE_NEEDS_RESET (the request is dropped silently).
    ErrorsIgnored,
    /// The ISR is not cleared by a read (the interrupt line stays asserted).
    IsrNoClear,
    /// Driver features are stored unmasked (a feature the device never offered is accepted).
    FeaturesUnmasked,
}

/// The transport around one backend.
pub struct VirtioPci<B: VirtioBackend> {
    backend: B,
    queues: Vec<Queue>,
    pfn: Vec<u32>,
    notified: Vec<bool>,
    arm_pending: Vec<bool>,
    broken: Vec<bool>,
    select: u16,
    driver_features: u32,
    status: u8,
    isr: u8,
    plant: VirtioPlant,
    /// Driver feature bits that were not on offer (masked off).
    pub rejected_feature_writes: u64,
    /// Queue errors seen, the last one kept.
    pub queue_errors: u64,
    pub last_error: Option<QueueError>,
}

impl<B: VirtioBackend> VirtioPci<B> {
    pub fn new(backend: B) -> VirtioPci<B> {
        let n = backend.queue_count();
        VirtioPci {
            backend,
            queues: (0..n).map(|_| Queue::default()).collect(),
            pfn: alloc::vec![0; n],
            notified: alloc::vec![false; n],
            arm_pending: alloc::vec![false; n],
            broken: alloc::vec![false; n],
            select: 0,
            driver_features: 0,
            status: 0,
            isr: 0,
            plant: VirtioPlant::None,
            rejected_feature_writes: 0,
            queue_errors: 0,
            last_error: None,
        }
    }

    pub fn with_plant(mut self, p: VirtioPlant) -> VirtioPci<B> {
        self.plant = p;
        self
    }

    pub fn with_queue_plant(mut self, p: VirtqPlant) -> VirtioPci<B> {
        for q in &mut self.queues {
            q.plant = p;
        }
        self
    }

    pub fn backend(&self) -> &B {
        &self.backend
    }

    pub fn backend_mut(&mut self) -> &mut B {
        &mut self.backend
    }

    /// Queue `i` as the device holds it (tests read its counters).
    pub fn queue(&self, i: usize) -> Option<&Queue> {
        self.queues.get(i)
    }

    pub fn status(&self) -> u8 {
        self.status
    }

    /// The PCI identification for this device: transitional vendor/device ids, the subsystem id naming the virtio type, BAR 0 sized for the registers + configuration.
    pub fn ident(&self, irq: u8, config_len: u32) -> PciIdent {
        let size = (20 + config_len).next_power_of_two().max(32);
        PciIdent {
            vendor: VIRTIO_VENDOR,
            device: transitional_pci_id(self.backend.device_id()),
            class: self.backend.pci_class(),
            revision: 0,
            subsys_vendor: VIRTIO_VENDOR,
            subsys_id: self.backend.device_id() as u16,
            irq,
            bar0_size: size,
        }
    }

    fn reset_all(&mut self) {
        for q in &mut self.queues {
            q.reset();
        }
        for v in [&mut self.notified, &mut self.arm_pending, &mut self.broken] {
            v.iter_mut().for_each(|b| *b = false);
        }
        self.pfn.iter_mut().for_each(|p| *p = 0);
        self.select = 0;
        self.driver_features = 0;
        self.isr = 0;
        self.backend.reset();
    }

    fn fail(&mut self, q: usize, e: QueueError) {
        self.queue_errors += 1;
        self.last_error = Some(e);
        if self.plant == VirtioPlant::ErrorsIgnored {
            return;
        }
        self.broken[q] = true;
        self.status |= STATUS_NEEDS_RESET;
        self.isr |= ISR_CONFIG;
    }
}

const fn mask(size: u8) -> u32 {
    match size {
        1 => 0xFF,
        2 => 0xFFFF,
        _ => 0xFFFF_FFFF,
    }
}

impl<B: VirtioBackend> PciDevice for VirtioPci<B> {
    fn io_read(&mut self, _bar: u8, off: u32, size: u8) -> u32 {
        let sel = usize::from(self.select);
        let v = match (off, size) {
            (0, 4) => self.backend.features(),
            (4, 4) => self.driver_features,
            (8, 4) => self.pfn.get(sel).copied().unwrap_or(0),
            (12, 2) => {
                if sel < self.queues.len() {
                    u32::from(QUEUE_NUM_MAX)
                } else {
                    0
                }
            }
            (14, 2) => u32::from(self.select),
            (16, 2) => 0,
            (18, 1) => u32::from(self.status),
            (19, 1) => {
                let v = self.isr;
                if self.plant != VirtioPlant::IsrNoClear {
                    self.isr = 0;
                }
                u32::from(v)
            }
            (o, _) if o >= 20 => self.backend.config_read(o - 20, size),
            _ => 0,
        };
        v & mask(size)
    }

    fn io_write(&mut self, _bar: u8, off: u32, size: u8, value: u32) {
        let sel = usize::from(self.select);
        match (off, size) {
            (4, 4) => {
                let offered = self.backend.features();
                if value & !offered != 0 {
                    self.rejected_feature_writes += 1;
                }
                self.driver_features = if self.plant == VirtioPlant::FeaturesUnmasked { value } else { value & offered };
            }
            (8, 4) => {
                if sel < self.queues.len() {
                    self.pfn[sel] = value;
                    self.queues[sel].reset();
                    self.broken[sel] = false;
                    self.arm_pending[sel] = value != 0;
                }
            }
            (14, 2) => self.select = value as u16,
            (16, 2) => {
                if let Some(n) = self.notified.get_mut(value as usize) {
                    *n = true;
                }
            }
            (18, 1) => {
                let v = value as u8;
                if v == 0 {
                    self.status = 0;
                    self.reset_all();
                } else {
                    // a driver may only add bits; the device-set NEEDS_RESET sticks until a reset
                    self.status = v | (self.status & STATUS_NEEDS_RESET);
                }
            }
            (o, _) if o >= 20 => self.backend.config_write(o - 20, size, value),
            _ => {}
        }
    }

    fn service(&mut self, mem: &mut dyn GuestMemory) -> bool {
        for q in 0..self.queues.len() {
            if self.arm_pending[q] {
                self.arm_pending[q] = false;
                let desc = u64::from(self.pfn[q]) << 12;
                let n = u64::from(self.queues[q].num);
                let avail = desc + 16 * n;
                let used = (avail + 6 + 2 * n + 4095) & !4095;
                let qu = &mut self.queues[q];
                qu.desc = desc;
                qu.avail = avail;
                qu.used = used;
                if let Err(e) = qu.arm(mem) {
                    self.fail(q, e);
                }
            }
            let go = core::mem::take(&mut self.notified[q]) || self.backend.wants_service(q);
            if !go || self.broken[q] || !self.queues[q].ready || self.status & STATUS_DRIVER_OK == 0 {
                continue;
            }
            match self.backend.process(q, &mut self.queues[q], mem) {
                Ok(true) => self.isr |= ISR_QUEUE,
                Ok(false) => {}
                Err(e) => self.fail(q, e),
            }
        }
        self.isr != 0
    }

    fn reset(&mut self) {
        self.status = 0;
        self.reset_all();
    }
}

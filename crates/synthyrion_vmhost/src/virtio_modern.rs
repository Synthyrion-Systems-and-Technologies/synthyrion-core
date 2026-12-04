// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The MODERN virtio-over-PCI transport (virtio 1.x spec section 4.1.4, "virtio structure PCI capabilities"), written from the register tables (facts, not ported source). The legacy
//! transport (`virtio_pci`) has one 32-bit feature word, a page-frame-number queue address and a fixed ring layout; this one has 64-bit features with the mandatory `VIRTIO_F_VERSION_1`
//! (bit 32), a features-OK handshake, per-queue size / enable / separate descriptor, driver (avail) and device (used) addresses, a notify structure with a per-queue offset, an ISR
//! structure and a device-specific configuration structure, each found by the driver through a vendor-specific PCI capability.
//!
//! Where the structures live: the VMM has no MMIO bus (it would need instruction decoding on every register access), so ALL structures sit in BAR 0, an I/O BAR (the spec allows any
//! BAR the capability names; Linux maps either kind). Layout of BAR 0 ([`BAR_SIZE`] bytes): common configuration at 0x00 (0x40 long), ISR at 0x40, device configuration at 0x48 (0x10
//! long), notify at 0x60 (4 bytes per queue, `notify_off_multiplier` = 4).
//!
//! As in the legacy transport a port access has no guest memory: writes are RECORDED (a queue enabled, a queue notified) and `service` arms queues and runs the backend with the memory.
//! A queue error flags DEVICE_NEEDS_RESET (0x40) and the configuration-change ISR bit; nothing is acted on half-read.
//!
//! PLANTS: `ModernPlant::{FeaturesOkWithoutVersion1, FeaturesUnmasked, IsrNoClear, QueueSelectIgnored}`.

use crate::mem::GuestMemory;
use crate::pci::{PciDevice, PciIdent, CAP_BASE};
use crate::virtio_pci::{VirtioBackend, ISR_CONFIG, ISR_QUEUE, STATUS_DRIVER_OK, STATUS_NEEDS_RESET, VIRTIO_VENDOR};
use crate::virtq::{Queue, QueueError, QUEUE_NUM_MAX};
use alloc::vec::Vec;

/// `VIRTIO_F_VERSION_1`, feature bit 32.
pub const F_VERSION_1: u64 = 1 << 32;
/// Ring features the transport offers for every device (spec 6): indirect descriptor tables and the used_event / avail_event notification suppression.
pub const F_INDIRECT_DESC: u64 = 1 << 28;
pub const F_EVENT_IDX: u64 = 1 << 29;
/// `VIRTIO_MSI_NO_VECTOR` (spec 4.1.4.3): no MSI-X vector assigned.
pub const NO_VECTOR: u16 = 0xFFFF;
/// Device status bits (spec 2.1).
pub const STATUS_FEATURES_OK: u8 = 8;
/// BAR 0 size and where each structure sits in it.
pub const BAR_SIZE: u32 = 0x80;
pub const COMMON_OFF: u32 = 0x00;
pub const COMMON_LEN: u32 = 0x40;
pub const ISR_OFF: u32 = 0x40;
pub const DEVICE_OFF: u32 = 0x48;
pub const DEVICE_LEN: u32 = 0x10;
pub const NOTIFY_OFF: u32 = 0x60;
pub const NOTIFY_MULT: u32 = 4;
/// Capability `cfg_type` values (spec 4.1.4).
const CFG_COMMON: u8 = 1;
const CFG_NOTIFY: u8 = 2;
const CFG_ISR: u8 = 3;
const CFG_DEVICE: u8 = 4;

/// The transitional-free modern PCI device id of a virtio device type: 0x1040 + type.
pub const fn modern_pci_id(virtio_type: u32) -> u16 {
    0x1040 + virtio_type as u16
}

/// The capability list for a modern device with `queues` queues, as the config-space bytes from [`CAP_BASE`] on: four vendor-specific capabilities (common, notify, ISR, device), each
/// pointing into BAR 0, chained by `cap_next`.
pub fn capability_bytes(queues: u32) -> Vec<u8> {
    let mut out = Vec::new();
    let caps: [(u8, u32, u32, u8); 4] = [
        (CFG_COMMON, COMMON_OFF, COMMON_LEN, 16),
        (CFG_NOTIFY, NOTIFY_OFF, queues.max(1) * NOTIFY_MULT, 20),
        (CFG_ISR, ISR_OFF, 4, 16),
        (CFG_DEVICE, DEVICE_OFF, DEVICE_LEN, 16),
    ];
    let mut at = CAP_BASE;
    for (i, (ty, off, len, caplen)) in caps.iter().enumerate() {
        let next = if i + 1 < caps.len() { at + usize::from(*caplen) } else { 0 };
        out.extend_from_slice(&[0x09, next as u8, *caplen, *ty, 0, 0, 0, 0]); // cap_vndr, cap_next, cap_len, cfg_type, bar 0, id, padding[2]
        out.extend_from_slice(&off.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
        if *ty == CFG_NOTIFY {
            out.extend_from_slice(&NOTIFY_MULT.to_le_bytes());
        }
        at += usize::from(*caplen);
    }
    out
}

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModernPlant {
    None,
    /// FEATURES_OK sticks although the driver did not accept VIRTIO_F_VERSION_1.
    FeaturesOkWithoutVersion1,
    /// Driver features are stored unmasked (a feature never offered is accepted).
    FeaturesUnmasked,
    /// The ISR is not cleared by a read.
    IsrNoClear,
    /// `queue_select` is ignored: every queue register access hits queue 0.
    QueueSelectIgnored,
    /// INDIRECT_DESC and EVENT_IDX are not offered: a guest that would use them cannot.
    RingFeaturesNotOffered,
    /// A vector number past the MSI-X table is accepted (the interrupt it names can never be sent).
    MsixVectorUnchecked,
    /// The MSI-X vectors the driver assigned are ignored: every interrupt goes through the ISR / INTx.
    MsixVectorsIgnored,
    /// EVENT_IDX is negotiated but `used_event` is ignored: every batch of used entries interrupts.
    EventIdxIgnored,
    /// EVENT_IDX is negotiated but `avail_event` is never written: the driver is told nothing about how far the device has consumed.
    AvailEventNotWritten,
}

#[derive(Clone, Copy, Default)]
struct QueueCfg {
    size: u16,
    desc: u64,
    driver: u64,
    device: u64,
    enabled: bool,
}

/// The modern transport around one backend.
pub struct VirtioPciModern<B: VirtioBackend> {
    backend: B,
    queues: Vec<Queue>,
    cfg: Vec<QueueCfg>,
    notified: Vec<bool>,
    arm_pending: Vec<bool>,
    broken: Vec<bool>,
    dev_fsel: u32,
    drv_fsel: u32,
    drv_features: u64,
    status: u8,
    select: u16,
    isr: u8,
    plant: ModernPlant,
    /// MSI-X: the table size the function offers (0 = none), the vector for configuration changes, one per queue, and the vectors fired and not yet collected by the host.
    msix_nvec: u16,
    msix_config: u16,
    vectors: Vec<u16>,
    msix_out: Vec<u16>,
    /// Driver feature bits that were not on offer (masked off).
    pub rejected_feature_writes: u64,
    pub queue_errors: u64,
    /// Queue interrupts withheld because the driver's `used_event` was not passed (EVENT_IDX).
    pub interrupts_suppressed: u64,
    /// The last 32 interrupt decisions after a queue returned buffers: `(queue, used_idx before, used_idx after, the driver's used_event, sent)`. A diagnostic for the lost-interrupt hunt: a suppressed one whose `used_event` did not ask for suppression is a device bug; a correct suppression the driver never re-polled is not.
    pub intr_log: Vec<(u8, u16, u16, u16, bool)>,
    /// Indirect tables read over the device's whole life (a device reset, which the guest does at shutdown, clears the per-queue counter but not this one).
    pub indirect_chains: u64,
    /// The driver accepted INDIRECT_DESC / EVENT_IDX at some queue arming (sticky across resets, for the Linux scene's evidence).
    pub ever_indirect_ok: bool,
    pub ever_event_idx: bool,
    pub last_error: Option<QueueError>,
}

impl<B: VirtioBackend> VirtioPciModern<B> {
    pub fn new(backend: B) -> VirtioPciModern<B> {
        let n = backend.queue_count();
        VirtioPciModern {
            backend,
            queues: (0..n).map(|_| Queue::default()).collect(),
            cfg: alloc::vec![QueueCfg { size: QUEUE_NUM_MAX, ..QueueCfg::default() }; n],
            notified: alloc::vec![false; n],
            arm_pending: alloc::vec![false; n],
            broken: alloc::vec![false; n],
            dev_fsel: 0,
            drv_fsel: 0,
            drv_features: 0,
            status: 0,
            select: 0,
            isr: 0,
            plant: ModernPlant::None,
            msix_nvec: 0,
            msix_config: NO_VECTOR,
            vectors: alloc::vec![NO_VECTOR; n],
            msix_out: Vec::new(),
            rejected_feature_writes: 0,
            queue_errors: 0,
            interrupts_suppressed: 0,
            intr_log: Vec::new(),
            indirect_chains: 0,
            ever_indirect_ok: false,
            ever_event_idx: false,
            last_error: None,
        }
    }

    pub fn with_plant(mut self, p: ModernPlant) -> VirtioPciModern<B> {
        self.plant = p;
        self
    }

    /// The function offers an MSI-X table of `nvec` vectors (the host's PCI config space carries the capability; this is the size the vector registers are checked against).
    pub fn with_msix(mut self, nvec: u16) -> VirtioPciModern<B> {
        self.msix_nvec = nvec;
        self
    }

    pub fn with_queue_plant(mut self, p: crate::virtq::VirtqPlant) -> VirtioPciModern<B> {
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

    pub fn status(&self) -> u8 {
        self.status
    }

    pub fn queue(&self, i: usize) -> Option<&Queue> {
        self.queues.get(i)
    }

    /// The features on offer: the backend's low 32 bits, `VIRTIO_F_INDIRECT_DESC`, `VIRTIO_F_EVENT_IDX` and `VIRTIO_F_VERSION_1`.
    pub fn device_features(&self) -> u64 {
        let ring = if self.plant == ModernPlant::RingFeaturesNotOffered { 0 } else { F_INDIRECT_DESC | F_EVENT_IDX };
        u64::from(self.backend.features()) | ring | F_VERSION_1
    }

    /// The PCI identification and capability list for this device (modern id 0x1040 + type, revision 1, BAR 0 an I/O BAR of [`BAR_SIZE`] bytes).
    pub fn ident(&self, irq: u8) -> (PciIdent, Vec<u8>) {
        let t = self.backend.device_id();
        (
            PciIdent { vendor: VIRTIO_VENDOR, device: modern_pci_id(t), class: self.backend.pci_class(), revision: 1, subsys_vendor: VIRTIO_VENDOR, subsys_id: t as u16, irq, bar0_size: BAR_SIZE },
            capability_bytes(self.backend.queue_count() as u32),
        )
    }

    fn sel(&self) -> usize {
        if self.plant == ModernPlant::QueueSelectIgnored {
            0
        } else {
            usize::from(self.select)
        }
    }

    fn reset_all(&mut self) {
        for q in &mut self.queues {
            q.reset();
        }
        for c in &mut self.cfg {
            *c = QueueCfg { size: QUEUE_NUM_MAX, ..QueueCfg::default() };
        }
        for v in [&mut self.notified, &mut self.arm_pending, &mut self.broken] {
            v.iter_mut().for_each(|b| *b = false);
        }
        self.dev_fsel = 0;
        self.drv_fsel = 0;
        self.drv_features = 0;
        self.select = 0;
        self.isr = 0;
        self.msix_config = NO_VECTOR;
        self.vectors.iter_mut().for_each(|v| *v = NO_VECTOR);
        self.msix_out.clear();
        self.backend.reset();
    }

    /// A vector number the driver wrote: accepted when it names a table entry, else the register reads back `NO_VECTOR` (spec 4.1.4.3.2).
    fn check_vector(&self, v: u16) -> u16 {
        if v == NO_VECTOR || (v < self.msix_nvec) || self.plant == ModernPlant::MsixVectorUnchecked {
            v
        } else {
            NO_VECTOR
        }
    }

    /// Raise an interrupt for `vector` (`NO_VECTOR` = none assigned): an MSI-X message when one is assigned, the ISR bit `isr_bit` otherwise.
    fn signal(&mut self, vector: u16, isr_bit: u8) {
        if vector != NO_VECTOR && self.plant != ModernPlant::MsixVectorsIgnored {
            self.msix_out.push(vector);
        } else {
            self.isr |= isr_bit;
        }
    }

    fn fail(&mut self, q: usize, e: QueueError) {
        self.queue_errors += 1;
        self.last_error = Some(e);
        self.broken[q] = true;
        self.status |= STATUS_NEEDS_RESET;
        let v = self.msix_config;
        self.signal(v, ISR_CONFIG);
    }

    /// The 32-bit register at 4-aligned common-configuration offset `base`.
    fn common_read32(&self, base: u32) -> u32 {
        let s = self.sel();
        let q = self.cfg.get(s).copied();
        let nq = self.queues.len() as u32;
        match base {
            0x00 => self.dev_fsel,
            0x04 => match self.dev_fsel {
                0 => self.device_features() as u32,
                1 => (self.device_features() >> 32) as u32,
                _ => 0,
            },
            0x08 => self.drv_fsel,
            0x0C => match self.drv_fsel {
                0 => self.drv_features as u32,
                1 => (self.drv_features >> 32) as u32,
                _ => 0,
            },
            0x10 => u32::from(self.msix_config) | nq << 16, // config_msix_vector, num_queues
            0x14 => u32::from(self.status) | u32::from(self.select) << 16, // device_status, config_generation (0), queue_select
            0x18 => q.map_or(0, |q| u32::from(q.size)) | u32::from(self.vectors.get(s).copied().unwrap_or(NO_VECTOR)) << 16, // queue_size (0 for a queue that does not exist), queue_msix_vector
            0x1C => q.map_or(0, |q| u32::from(q.enabled)) | (s as u32) << 16, // queue_enable, queue_notify_off (the queue's own index)
            0x20 => q.map_or(0, |q| q.desc as u32),
            0x24 => q.map_or(0, |q| (q.desc >> 32) as u32),
            0x28 => q.map_or(0, |q| q.driver as u32),
            0x2C => q.map_or(0, |q| (q.driver >> 32) as u32),
            0x30 => q.map_or(0, |q| q.device as u32),
            0x34 => q.map_or(0, |q| (q.device >> 32) as u32),
            _ => 0,
        }
    }

    /// A write of `val` (already shifted into place) under byte mask `m` to the 32-bit register at `base`.
    fn common_write32(&mut self, base: u32, m: u32, val: u32) {
        let merge = |old: u32| (old & !m) | (val & m);
        let s = self.sel();
        match base {
            0x00 => self.dev_fsel = merge(self.dev_fsel),
            0x08 => self.drv_fsel = merge(self.drv_fsel),
            0x0C => {
                let word = self.drv_fsel;
                if word > 1 {
                    return;
                }
                let shift = 32 * word;
                let old = (self.drv_features >> shift) as u32;
                let new = u64::from(merge(old));
                let offered = if self.plant == ModernPlant::FeaturesUnmasked { u64::MAX } else { self.device_features() };
                if new << shift & !offered != 0 {
                    self.rejected_feature_writes += 1;
                }
                let kept = new << shift & offered;
                self.drv_features = (self.drv_features & !(0xFFFF_FFFFu64 << shift)) | kept;
            }
            0x14 => {
                if m & 0xFF != 0 {
                    self.write_status((val & 0xFF) as u8);
                }
                if m & 0xFFFF_0000 != 0 {
                    self.select = (merge(u32::from(self.select) << 16) >> 16) as u16;
                }
            }
            0x10 => {
                if m & 0xFFFF != 0 {
                    let v = merge(u32::from(self.msix_config)) as u16;
                    self.msix_config = self.check_vector(v);
                }
            }
            0x18 => {
                if m & 0xFFFF != 0 && s < self.cfg.len() {
                    self.cfg[s].size = merge(u32::from(self.cfg[s].size)) as u16;
                }
                if m & 0xFFFF_0000 != 0 && s < self.vectors.len() {
                    let v = (merge(u32::from(self.vectors[s]) << 16) >> 16) as u16;
                    self.vectors[s] = self.check_vector(v);
                }
            }
            0x1C => {
                if m & 0xFFFF != 0 && s < self.cfg.len() {
                    let on = merge(u32::from(self.cfg[s].enabled)) as u16 != 0;
                    if on && !self.cfg[s].enabled {
                        self.cfg[s].enabled = true;
                        self.broken[s] = false;
                        self.arm_pending[s] = true;
                    } else if !on {
                        self.cfg[s].enabled = false;
                        self.queues[s].reset();
                        self.arm_pending[s] = false;
                    }
                }
            }
            0x20 | 0x24 | 0x28 | 0x2C | 0x30 | 0x34 if s < self.cfg.len() => {
                let hi = base & 4 != 0;
                let c = &mut self.cfg[s];
                let field = match base & !7 {
                    0x20 => &mut c.desc,
                    0x28 => &mut c.driver,
                    _ => &mut c.device,
                };
                let (lo_v, hi_v) = (*field as u32, (*field >> 32) as u32);
                let (lo_n, hi_n) = if hi { (lo_v, merge(hi_v)) } else { (merge(lo_v), hi_v) };
                *field = u64::from(hi_n) << 32 | u64::from(lo_n);
            }
            _ => {}
        }
    }

    fn write_status(&mut self, v: u8) {
        if v == 0 {
            self.status = 0;
            self.reset_all();
            return;
        }
        let mut v = v;
        if v & STATUS_FEATURES_OK != 0 {
            // the device validates what the driver accepted: it must have taken VERSION_1 (spec 6.1), nothing beyond the offer
            let ok = self.drv_features & F_VERSION_1 != 0 || self.plant == ModernPlant::FeaturesOkWithoutVersion1;
            let sub = self.drv_features & !self.device_features() == 0 || self.plant == ModernPlant::FeaturesUnmasked;
            if !(ok && sub) {
                v &= !STATUS_FEATURES_OK;
            }
        }
        // the device-set NEEDS_RESET sticks until a reset
        self.status = v | (self.status & STATUS_NEEDS_RESET);
    }
}

impl<B: VirtioBackend> PciDevice for VirtioPciModern<B> {
    fn io_read(&mut self, _bar: u8, off: u32, size: u8) -> u32 {
        let width = u32::from(size.clamp(1, 4));
        let mask = if width >= 4 { u32::MAX } else { (1u32 << (8 * width)) - 1 };
        if off < COMMON_OFF + COMMON_LEN {
            let base = off & !3;
            return (self.common_read32(base) >> (8 * (off & 3))) & mask;
        }
        if off == ISR_OFF {
            let v = self.isr;
            if self.plant != ModernPlant::IsrNoClear {
                self.isr = 0;
            }
            return u32::from(v);
        }
        if (DEVICE_OFF..DEVICE_OFF + DEVICE_LEN).contains(&off) {
            return self.backend.config_read(off - DEVICE_OFF, size);
        }
        0
    }

    fn io_write(&mut self, _bar: u8, off: u32, size: u8, value: u32) {
        let width = u32::from(size.clamp(1, 4));
        if off < COMMON_OFF + COMMON_LEN {
            let sh = 8 * (off & 3);
            let m = if width >= 4 { u32::MAX } else { ((1u32 << (8 * width)) - 1) << sh };
            self.common_write32(off & !3, m, value << sh);
            return;
        }
        if (DEVICE_OFF..DEVICE_OFF + DEVICE_LEN).contains(&off) {
            self.backend.config_write(off - DEVICE_OFF, size, value);
            return;
        }
        if off >= NOTIFY_OFF && off < NOTIFY_OFF + NOTIFY_MULT * self.queues.len() as u32 && (off - NOTIFY_OFF) % NOTIFY_MULT == 0 {
            // the notify address names the queue (queue_notify_off = the queue index, multiplier 4); the value written is the queue index too
            let q = ((off - NOTIFY_OFF) / NOTIFY_MULT) as usize;
            if let Some(n) = self.notified.get_mut(q) {
                *n = true;
            }
        }
    }

    fn service(&mut self, mem: &mut dyn GuestMemory) -> bool {
        // two passes: work one queue's processing creates for another (a transmitted frame whose answer is queued for the receive queue) is delivered in the same call
        for _pass in 0..2 {
            self.service_pass(mem);
        }
        self.isr != 0
    }

    fn reset(&mut self) {
        self.status = 0;
        self.reset_all();
    }

    fn take_msix(&mut self) -> Vec<u16> {
        core::mem::take(&mut self.msix_out)
    }
}

impl<B: VirtioBackend> VirtioPciModern<B> {
    fn service_pass(&mut self, mem: &mut dyn GuestMemory) {
        for q in 0..self.queues.len() {
            if self.arm_pending[q] {
                self.arm_pending[q] = false;
                let c = self.cfg[q];
                let qu = &mut self.queues[q];
                qu.num = c.size;
                qu.desc = c.desc;
                qu.avail = c.driver;
                qu.used = c.device;
                qu.indirect_ok = self.drv_features & F_INDIRECT_DESC != 0;
                qu.event_idx = self.drv_features & F_EVENT_IDX != 0;
                self.ever_indirect_ok |= qu.indirect_ok;
                self.ever_event_idx |= qu.event_idx;
                if let Err(e) = qu.arm(mem) {
                    self.fail(q, e);
                }
            }
            let go = core::mem::take(&mut self.notified[q]) || self.backend.wants_service(q);
            if !go || self.broken[q] || !self.queues[q].ready || self.status & STATUS_DRIVER_OK == 0 {
                continue;
            }
            let old_used = self.queues[q].used_idx();
            let old_ind = self.queues[q].indirect_chains;
            let res = self.backend.process(q, &mut self.queues[q], mem);
            self.indirect_chains = self.indirect_chains.wrapping_add(self.queues[q].indirect_chains.wrapping_sub(old_ind));
            match res {
                Ok(due) => {
                    // an interrupt is due when buffers went back AND (without EVENT_IDX always, with it only past the driver's used_event)
                    if due {
                        let send = self.plant == ModernPlant::EventIdxIgnored || self.queues[q].need_interrupt(mem, old_used);
                        if self.intr_log.len() >= 32 {
                            self.intr_log.remove(0);
                        }
                        let ev = self.queues[q].used_event(mem).unwrap_or(0xFFFF);
                        self.intr_log.push((q as u8, old_used, self.queues[q].used_idx(), ev, send));
                        if send {
                            let v = self.vectors[q];
                            self.signal(v, ISR_QUEUE);
                        } else {
                            self.interrupts_suppressed += 1;
                        }
                    }
                    if self.plant != ModernPlant::AvailEventNotWritten {
                        if let Err(e) = self.queues[q].publish_avail_event(mem) {
                            self.fail(q, e);
                        }
                    }
                }
                Err(e) => self.fail(q, e),
            }
        }
    }
}

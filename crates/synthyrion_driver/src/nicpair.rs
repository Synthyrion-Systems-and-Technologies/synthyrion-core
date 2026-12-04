// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! What the BCM5720 NIC domain is granted when it is PAIRED with the network-stack domain (DRV-MOVE-NET, MICROKERNEL-REAL-1).
//!
//! The kernel's host (`boot_uefi/src/netdom/bcm.rs`) builds the pairing from this plan, and `tests/nicpair.rs` builds the SAME plan on a bare [`crate::domain::DomainHost`] and
//! asks what each domain can and cannot do: one data definition, so the test cannot drift from what the kernel grants. The plan is data only (no allocation, no hardware).
//!
//! The NIC domain holds: its one PCI function; the BAR0 register pages; ONE DMA arena (the device is confined to it by VT-d, the other half of the bound); the single
//! device-private configuration register the controller's reset procedure needs (Misc Host Control, 0x68, by name). The network-stack domain holds NO hardware at all.
//! The two meet only in the shared windows and endpoints of `synthyrion_nicif`; those are granted by the kernel's scene, not here, because they are the same for every NIC.

use crate::Resource;

/// Misc Host Control (PRG 5718-PG107-R p.284): the one device-private register the reset procedure writes through configuration cycles.
pub const CFG_WRITE: (u16, u8) = (0x68, 4);
/// BAR0 of the BCM5720 is 64 KiB of registers.
pub const BAR_BYTES: u64 = 0x1_0000;
/// The controller needs `synthyrion_bcm5720::driver::layout::REQUIRED` bytes of DMA arena (0x2F000 at the time of writing); the pairing grants 48 pages.
pub const ARENA_BYTES: u64 = 48 * 4096;

/// Where the controller is and where its arena is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BcmPlan {
    pub bus: u8,
    pub dev: u8,
    pub func: u8,
    /// BAR0's physical base.
    pub bar_base: u64,
    pub dma_base: u64,
    pub dma_len: u64,
}

impl BcmPlan {
    /// The hardware grants of the NIC domain, in the order the kernel issues them (function, registers, arena).
    pub fn resources(&self) -> [Resource; 3] {
        [Resource::PciFn { bus: self.bus, dev: self.dev, func: self.func }, Resource::Mmio { base: self.bar_base, len: BAR_BYTES }, Resource::Dma { base: self.dma_base, len: self.dma_len }]
    }
}

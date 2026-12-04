// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The **real driver half** of virtio-net: the legacy (virtio 0.9.5 / transitional PCI) register
//! protocol, the split-virtqueue **shared-memory byte layout**, and the init/TX/RX state machine.
//!
//! Everything here is safe Rust over caller-provided `&mut [u8]` arenas: a virtqueue is nothing but
//! bytes in guest RAM at fixed little-endian offsets, so the entire ring discipline is host-testable.
//! The only hardware acts — port I/O to the device's legacy I/O BAR — reach the device through the
//! [`VirtioTransport`] trait, whose real implementation (and the `unsafe` it needs) lives in `synthyrion_hal`.
//!
//! Legacy register map (offsets within the I/O BAR, no MSI-X):
//! `device_features`(r32)@0x00 · `guest_features`(w32)@0x04 · `queue_pfn`(rw32)@0x08 ·
//! `queue_size`(r16)@0x0C · `queue_select`(w16)@0x0E · `queue_notify`(w16)@0x10 ·
//! `status`(rw8)@0x12 · `isr`(r8)@0x13 · device config (net: MAC ×6)@0x14.
//!
//! We negotiate `F_MAC | F_MRG_RXBUF`, so every frame is prefixed by the **12-byte** header this
//! crate already models ([`crate::VirtioNetHdr`]) in both directions, and each RX buffer stands alone.

use alloc::vec::Vec;

use crate::{VirtioNetHdr, VIRTIO_NET_HDR_LEN};

// ── PCI identity (for the bus scan in the boot image) ────────────────────────────────────────────
/// PCI vendor id of every virtio device.
pub const VIRTIO_VENDOR: u16 = 0x1AF4;
/// PCI device id of the *transitional* virtio-net device (legacy-capable; what QEMU exposes).
pub const VIRTIO_NET_DEVICE_TRANSITIONAL: u16 = 0x1000;

// ── Legacy I/O-BAR register offsets ───────────────────────────────────────────────────────────────
/// Device feature bits the device offers (read, 32-bit).
pub const REG_DEVICE_FEATURES: u16 = 0x00;
/// Feature bits the driver accepts (write, 32-bit).
pub const REG_GUEST_FEATURES: u16 = 0x04;
/// Physical page frame number (addr >> 12) of the selected queue's arena (write, 32-bit).
pub const REG_QUEUE_PFN: u16 = 0x08;
/// Entry count of the selected queue — device-fixed in the legacy interface (read, 16-bit).
pub const REG_QUEUE_SIZE: u16 = 0x0C;
/// Selects which virtqueue the PFN/size registers address (write, 16-bit).
pub const REG_QUEUE_SELECT: u16 = 0x0E;
/// Doorbell: tells the device queue N has new available buffers (write, 16-bit).
pub const REG_QUEUE_NOTIFY: u16 = 0x10;
/// Device status byte — the init handshake state machine (read/write, 8-bit).
pub const REG_STATUS: u16 = 0x12;
/// Interrupt status (read-to-ack): reading returns the pending causes AND clears them, which is
/// what de-asserts the legacy INTx line. See [`IsrStatus`] / [`VirtioNetLegacy::ack_isr`].
pub const REG_ISR: u16 = 0x13;
/// [`REG_ISR`] bit 0 — a queue has new used buffers (RX arrived or TX completed).
pub const ISR_QUEUE: u8 = 1 << 0;
/// [`REG_ISR`] bit 1 — device configuration changed.
pub const ISR_CONFIG: u8 = 1 << 1;

/// Decoded legacy ISR status byte, returned by [`VirtioNetLegacy::ack_isr`]. Because the register
/// is read-to-ack, one read both tells the handler why the line fired and de-asserts it — the
/// handler must act on every cause this value reports, it cannot re-read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IsrStatus(pub u8);

impl IsrStatus {
    /// A queue interrupt is pending: drain the used rings (RX frames and/or TX reclaims).
    pub fn queue_interrupt(&self) -> bool {
        self.0 & ISR_QUEUE != 0
    }
    /// The device changed its configuration space.
    pub fn config_change(&self) -> bool {
        self.0 & ISR_CONFIG != 0
    }
    /// Nothing was pending — the line fired for another device sharing the IRQ (or spuriously).
    pub fn is_spurious(&self) -> bool {
        self.0 & (ISR_QUEUE | ISR_CONFIG) == 0
    }
}
/// Start of the net device's config space: 6 MAC bytes (valid once F_MAC is negotiated).
pub const REG_NET_MAC: u16 = 0x14;

// ── Status handshake bits ─────────────────────────────────────────────────────────────────────────
/// Guest has noticed the device.
pub const STATUS_ACKNOWLEDGE: u8 = 1;
/// Guest has a driver for the device.
pub const STATUS_DRIVER: u8 = 2;
/// Driver is fully set up; the device may operate.
pub const STATUS_DRIVER_OK: u8 = 4;
/// Something went irrecoverably wrong on the driver side.
pub const STATUS_FAILED: u8 = 0x80;

// ── virtio-net feature bits (legacy 32-bit window) ────────────────────────────────────────────────
/// Device exposes its MAC address in config space.
pub const F_MAC: u32 = 1 << 5;
/// Mergeable RX buffers: per-frame 12-byte header carries `num_buffers`; RX buffers stand alone.
pub const F_MRG_RXBUF: u32 = 1 << 15;

// ── Split-virtqueue descriptor flags (shared with drv_blk's model; redeclared for the wire layout) ─
/// Descriptor continues into `next`.
pub const DESC_F_NEXT: u16 = 1;
/// Device writes into this buffer (RX); absent means device only reads it (TX).
pub const DESC_F_WRITE: u16 = 2;

/// Avail-ring `flags` bit: the driver sets this to ask the device NOT to interrupt when it consumes
/// buffers from this queue (pure hint — the device may still interrupt). Clear = interrupts wanted.
pub const VRING_AVAIL_F_NO_INTERRUPT: u16 = 1;

/// Largest legacy queue this driver supports (QEMU's virtio-net uses 256).
pub const MAX_QUEUE_SIZE: u16 = 256;
/// Bytes of each RX buffer: 12-byte header + a full 1514-byte Ethernet frame, with headroom.
pub const RX_BUF_LEN: usize = 2048;
/// RX buffers posted to the device (descriptor ids `0..RX_BUF_COUNT` of the RX queue).
pub const RX_BUF_COUNT: usize = 16;
/// Concurrent in-flight TX frames (each takes a 2-descriptor chain and one staging buffer).
pub const TX_SLOTS: usize = 4;
/// Bytes of each TX staging buffer: 12-byte header + frame.
pub const TX_BUF_LEN: usize = 2048;

/// The device speaks through 8/16/32-bit reads/writes at offsets inside its legacy I/O BAR. The real
/// implementation (x86 `in`/`out`, unsafe) lives in `synthyrion_hal`; tests use an in-memory mock.
pub trait VirtioTransport {
    fn read8(&mut self, off: u16) -> u8;
    fn write8(&mut self, off: u16, v: u8);
    fn read16(&mut self, off: u16) -> u16;
    fn write16(&mut self, off: u16, v: u16);
    fn read32(&mut self, off: u16) -> u32;
    fn write32(&mut self, off: u16, v: u32);
}

/// Byte offsets of the three regions of a LEGACY split virtqueue inside its page-aligned arena:
/// descriptor table at 0, avail ring right after it, used ring on the next 4096-byte boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VirtqLayout {
    /// Queue entry count the layout was computed for.
    pub queue_size: u16,
    /// Offset of the descriptor table (always 0; 16 bytes per entry).
    pub desc: usize,
    /// Offset of the avail ring: `flags`(2) + `idx`(2) + `ring[q]`(2 each) + `used_event`(2).
    pub avail: usize,
    /// Offset of the used ring: `flags`(2) + `idx`(2) + `ring[q]`(8 each) + `avail_event`(2).
    pub used: usize,
    /// Total bytes of arena the queue occupies.
    pub total: usize,
}

impl VirtqLayout {
    /// Compute the legacy layout for a queue of `queue_size` entries.
    pub const fn for_size(queue_size: u16) -> VirtqLayout {
        let q = queue_size as usize;
        let desc_bytes = 16 * q;
        let avail_bytes = 2 + 2 + 2 * q + 2;
        let used_start = (desc_bytes + avail_bytes + 4095) & !4095;
        let used_bytes = 2 + 2 + 8 * q + 2;
        VirtqLayout {
            queue_size,
            desc: 0,
            avail: desc_bytes,
            used: used_start,
            total: used_start + used_bytes,
        }
    }
}

/// Arena bytes needed to host any queue this driver accepts (size ≤ [`MAX_QUEUE_SIZE`]).
pub const QUEUE_ARENA_LEN: usize = VirtqLayout::for_size(MAX_QUEUE_SIZE).total;

// ── little-endian slice helpers ───────────────────────────────────────────────────────────────────
fn put16(mem: &mut [u8], off: usize, v: u16) {
    mem[off..off + 2].copy_from_slice(&v.to_le_bytes());
}
fn put32(mem: &mut [u8], off: usize, v: u32) {
    mem[off..off + 4].copy_from_slice(&v.to_le_bytes());
}
fn put64(mem: &mut [u8], off: usize, v: u64) {
    mem[off..off + 8].copy_from_slice(&v.to_le_bytes());
}
fn get16(mem: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([mem[off], mem[off + 1]])
}
fn get32(mem: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([mem[off], mem[off + 1], mem[off + 2], mem[off + 3]])
}

/// Safe accessor over one virtqueue's shared arena: writes descriptors and the avail ring, reads the
/// used ring — nothing but explicit little-endian byte manipulation, so it is fully host-testable.
pub struct VirtqRing<'a> {
    mem: &'a mut [u8],
    layout: VirtqLayout,
    base_pa: u64,
    avail_idx: u16,
}

impl core::fmt::Debug for VirtqRing<'_> {
    // Compact by hand: deriving would dump the whole multi-KiB arena into every failed assert.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("VirtqRing")
            .field("layout", &self.layout)
            .field("base_pa", &self.base_pa)
            .field("avail_idx", &self.avail_idx)
            .finish_non_exhaustive()
    }
}

impl<'a> VirtqRing<'a> {
    /// Wrap `mem` (physical base `base_pa`, which the device will DMA against) as a queue of
    /// `queue_size` entries. Fails if the arena is too small, misaligned, or the size unsupported.
    pub fn new(mem: &'a mut [u8], queue_size: u16, base_pa: u64) -> Result<VirtqRing<'a>, InitError> {
        if queue_size == 0 || queue_size > MAX_QUEUE_SIZE || !queue_size.is_power_of_two() {
            return Err(InitError::BadQueueSize(queue_size));
        }
        if base_pa & 0xFFF != 0 {
            return Err(InitError::UnalignedArena);
        }
        let layout = VirtqLayout::for_size(queue_size);
        if mem.len() < layout.total {
            return Err(InitError::ArenaTooSmall);
        }
        mem[..layout.total].fill(0);
        Ok(VirtqRing { mem, layout, base_pa, avail_idx: 0 })
    }

    /// The page frame number the legacy `queue_pfn` register wants.
    pub fn pfn(&self) -> u32 {
        (self.base_pa >> 12) as u32
    }

    /// Write descriptor `i`: buffer physical address, length, flags, chain link.
    pub fn write_desc(&mut self, i: u16, addr: u64, len: u32, flags: u16, next: u16) {
        let off = self.layout.desc + 16 * i as usize;
        put64(self.mem, off, addr);
        put32(self.mem, off + 8, len);
        put16(self.mem, off + 12, flags);
        put16(self.mem, off + 14, next);
    }

    /// Read descriptor `i` back as `(addr, len, flags, next)` — used by tests and TX reclaim.
    pub fn read_desc(&self, i: u16) -> (u64, u32, u16, u16) {
        let off = self.layout.desc + 16 * i as usize;
        let addr = u64::from_le_bytes(self.mem[off..off + 8].try_into().unwrap_or([0; 8]));
        (addr, get32(self.mem, off + 8), get16(self.mem, off + 12), get16(self.mem, off + 14))
    }

    /// Publish descriptor-chain head `head` to the device: ring slot, then the idx barrier write.
    pub fn push_avail(&mut self, head: u16) {
        let q = self.layout.queue_size as usize;
        let slot = self.layout.avail + 4 + 2 * (self.avail_idx as usize % q);
        put16(self.mem, slot, head);
        self.avail_idx = self.avail_idx.wrapping_add(1);
        let idx_off = self.layout.avail + 2;
        put16(self.mem, idx_off, self.avail_idx);
    }

    /// The avail index the driver has published so far.
    pub fn avail_idx(&self) -> u16 {
        self.avail_idx
    }

    /// The device's used index (how many chains it has consumed/returned).
    pub fn used_idx(&self) -> u16 {
        get16(self.mem, self.layout.used + 2)
    }

    /// Used-ring element for absolute completion number `n` (the driver's running counter):
    /// `(head descriptor id, bytes written)`.
    pub fn used_elem(&self, n: u16) -> (u32, u32) {
        let q = self.layout.queue_size as usize;
        let off = self.layout.used + 4 + 8 * (n as usize % q);
        (get32(self.mem, off), get32(self.mem, off + 4))
    }

    /// Device-model stand-in: publish a used element `(head, len)` and advance the used index, exactly as
    /// a conforming device would after servicing a chain. Host tests and device models (the virtio-blk
    /// driver's `emulate_device`) use it; a real driver never calls it.
    pub fn model_push_used(&mut self, head: u32, len: u32) {
        let q = self.layout.queue_size as usize;
        let idx = self.used_idx();
        let off = self.layout.used + 4 + 8 * (idx as usize % q);
        put32(self.mem, off, head);
        put32(self.mem, off + 4, len);
        put16(self.mem, self.layout.used + 2, idx.wrapping_add(1));
    }

    /// The computed layout (for tests / diagnostics).
    pub fn layout(&self) -> VirtqLayout {
        self.layout
    }

    /// Write the avail ring's `flags` word (offset 0 of the avail ring). The only defined legacy
    /// bit is [`VRING_AVAIL_F_NO_INTERRUPT`]; the device reads this on each pass, so no doorbell.
    pub fn set_avail_flags(&mut self, flags: u16) {
        put16(self.mem, self.layout.avail, flags);
    }

    /// Read the avail ring's `flags` word back.
    pub fn avail_flags(&self) -> u16 {
        get16(self.mem, self.layout.avail)
    }
}

/// Why bring-up failed. The driver writes [`STATUS_FAILED`] to the device before returning these.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitError {
    /// The device does not offer a feature this driver requires (`F_MAC | F_MRG_RXBUF`).
    MissingFeatures(u32),
    /// A queue reported size 0 (absent), > [`MAX_QUEUE_SIZE`], or not a power of two.
    BadQueueSize(u16),
    /// A queue or buffer arena is smaller than the negotiated queue needs.
    ArenaTooSmall,
    /// A queue arena's physical base is not 4096-byte aligned (the legacy PFN register needs pages).
    UnalignedArena,
}

/// Why a transmit was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TxError {
    /// Frame (plus 12-byte header) exceeds [`TX_BUF_LEN`].
    FrameTooBig,
    /// All [`TX_SLOTS`] staging slots are in flight and none has completed yet.
    Busy,
}

/// Caller-owned DMA memory the NIC operates on. `*_pa` are the physical addresses of the same
/// regions (identical to the virtual address under the boot identity map; arbitrary in tests).
pub struct NicMem<'a> {
    /// RX virtqueue arena (≥ [`QUEUE_ARENA_LEN`] bytes, physically page-aligned).
    pub rx_queue: &'a mut [u8],
    /// Physical base of `rx_queue`.
    pub rx_queue_pa: u64,
    /// TX virtqueue arena (≥ [`QUEUE_ARENA_LEN`] bytes, physically page-aligned).
    pub tx_queue: &'a mut [u8],
    /// Physical base of `tx_queue`.
    pub tx_queue_pa: u64,
    /// RX frame buffers: [`RX_BUF_COUNT`] × [`RX_BUF_LEN`] contiguous bytes.
    pub rx_bufs: &'a mut [u8],
    /// Physical base of `rx_bufs`.
    pub rx_bufs_pa: u64,
    /// TX staging buffers: [`TX_SLOTS`] × [`TX_BUF_LEN`] contiguous bytes.
    pub tx_bufs: &'a mut [u8],
    /// Physical base of `tx_bufs`.
    pub tx_bufs_pa: u64,
}

/// The transport-only first half of bring-up, shared by [`VirtioNetLegacy::init`] and [`handshake`]:
/// reset -> ACKNOWLEDGE -> DRIVER -> read the offered features (a 32-bit read) -> write the accepted
/// ones (a 32-bit write). Returns the negotiated set, or tells the device it FAILED and says why.
///
/// It exists as its own function so that the driver which runs at CPL 3 (KERN-STEP-4) executes THIS code,
/// not a lookalike: the 8-, 16- and 32-bit accesses it makes are the ones the word/long port-I/O gate has
/// to carry.
pub fn negotiate<T: VirtioTransport>(t: &mut T) -> Result<u32, InitError> {
    t.write8(REG_STATUS, 0); // reset
    t.write8(REG_STATUS, STATUS_ACKNOWLEDGE);
    t.write8(REG_STATUS, STATUS_ACKNOWLEDGE | STATUS_DRIVER);

    let offered = t.read32(REG_DEVICE_FEATURES);
    let want = F_MAC | F_MRG_RXBUF;
    if offered & want != want {
        t.write8(REG_STATUS, STATUS_FAILED);
        return Err(InitError::MissingFeatures(offered));
    }
    t.write32(REG_GUEST_FEATURES, want);
    Ok(want)
}

/// What [`handshake`] observed of a live device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handshake {
    /// Features the device offered (the 32-bit read at [`REG_DEVICE_FEATURES`]).
    pub offered: u32,
    /// Features negotiated.
    pub negotiated: u32,
    /// The status byte read back after ACKNOWLEDGE|DRIVER.
    pub status: u8,
    /// Queue 0 (RX) and queue 1 (TX) entry counts, each a 16-bit read after a 16-bit select write.
    pub rx_queue_size: u16,
    pub tx_queue_size: u16,
    /// The MAC from device config space, six 8-bit reads.
    pub mac: [u8; 6],
}

/// Everything a driver learns about a legacy virtio-net device WITHOUT posting a queue: [`negotiate`],
/// select and size both queues, read the MAC, read the status back, then RELEASE the device
/// (`status = 0`). Touches the registers with every width the legacy BAR defines — 8, 16 and 32 bits —
/// and gives the device no memory to DMA, so it is safe to run from a driver that holds a port window
/// and nothing else. A queue size the layout cannot host is an error, as in [`VirtioNetLegacy::init`].
pub fn handshake<T: VirtioTransport>(t: &mut T) -> Result<Handshake, InitError> {
    let offered_before = t.read32(REG_DEVICE_FEATURES);
    let negotiated = negotiate(t)?;
    let status = t.read8(REG_STATUS);
    let mut sizes = [0u16; 2];
    for (q, slot) in sizes.iter_mut().enumerate() {
        t.write16(REG_QUEUE_SELECT, q as u16);
        let n = t.read16(REG_QUEUE_SIZE);
        if n == 0 || n > MAX_QUEUE_SIZE || !n.is_power_of_two() {
            t.write8(REG_STATUS, STATUS_FAILED);
            return Err(InitError::BadQueueSize(n));
        }
        *slot = n;
    }
    let mut mac = [0u8; 6];
    for (i, b) in mac.iter_mut().enumerate() {
        *b = t.read8(REG_NET_MAC + i as u16);
    }
    t.write8(REG_STATUS, 0); // release: nothing was posted, so nothing is left running
    Ok(Handshake { offered: offered_before, negotiated, status, rx_queue_size: sizes[0], tx_queue_size: sizes[1], mac })
}

/// A live legacy virtio-net device: negotiated, queues posted, `DRIVER_OK`. Works polled
/// ([`Self::poll_rx`] / [`Self::transmit`]) or interrupt-driven ([`Self::handle_interrupt`] from
/// the IRQ handler, with [`Self::set_rx_interrupt`] / [`Self::set_tx_interrupt`] as hints).
pub struct VirtioNetLegacy<'a> {
    rx: VirtqRing<'a>,
    tx: VirtqRing<'a>,
    rx_bufs: &'a mut [u8],
    rx_bufs_pa: u64,
    tx_bufs: &'a mut [u8],
    tx_bufs_pa: u64,
    /// MAC the device reported in config space.
    pub mac: [u8; 6],
    /// Features actually negotiated.
    pub negotiated: u32,
    rx_seen: u16,
    tx_seen: u16,
    tx_free: [bool; TX_SLOTS],
}

impl core::fmt::Debug for VirtioNetLegacy<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("VirtioNetLegacy")
            .field("mac", &self.mac)
            .field("negotiated", &self.negotiated)
            .field("rx_seen", &self.rx_seen)
            .field("tx_seen", &self.tx_seen)
            .finish_non_exhaustive()
    }
}

impl<'a> VirtioNetLegacy<'a> {
    /// Full legacy bring-up: reset → ACKNOWLEDGE → DRIVER → feature negotiation → queue 0 (RX,
    /// pre-posted buffers) → queue 1 (TX) → DRIVER_OK → read MAC. On any failure the device is told
    /// via [`STATUS_FAILED`] and the error returned.
    pub fn init<T: VirtioTransport>(t: &mut T, mem: NicMem<'a>) -> Result<VirtioNetLegacy<'a>, InitError> {
        let want = negotiate(t)?;

        if mem.rx_bufs.len() < RX_BUF_COUNT * RX_BUF_LEN || mem.tx_bufs.len() < TX_SLOTS * TX_BUF_LEN {
            t.write8(REG_STATUS, STATUS_FAILED);
            return Err(InitError::ArenaTooSmall);
        }

        // Queue 0: RX. Build the ring, pre-post every RX buffer as a device-writable descriptor.
        t.write16(REG_QUEUE_SELECT, 0);
        let rx_size = t.read16(REG_QUEUE_SIZE);
        let mut rx = match VirtqRing::new(mem.rx_queue, rx_size, mem.rx_queue_pa) {
            Ok(r) => r,
            Err(e) => {
                t.write8(REG_STATUS, STATUS_FAILED);
                return Err(e);
            }
        };
        let post = RX_BUF_COUNT.min(rx_size as usize);
        for i in 0..post {
            rx.write_desc(i as u16, mem.rx_bufs_pa + (i * RX_BUF_LEN) as u64, RX_BUF_LEN as u32, DESC_F_WRITE, 0);
            rx.push_avail(i as u16);
        }
        t.write32(REG_QUEUE_PFN, rx.pfn());

        // Queue 1: TX.
        t.write16(REG_QUEUE_SELECT, 1);
        let tx_size = t.read16(REG_QUEUE_SIZE);
        let tx = match VirtqRing::new(mem.tx_queue, tx_size, mem.tx_queue_pa) {
            Ok(r) => r,
            Err(e) => {
                t.write8(REG_STATUS, STATUS_FAILED);
                return Err(e);
            }
        };
        t.write32(REG_QUEUE_PFN, tx.pfn());

        t.write8(REG_STATUS, STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_DRIVER_OK);

        let mut mac = [0u8; 6];
        for (i, b) in mac.iter_mut().enumerate() {
            *b = t.read8(REG_NET_MAC + i as u16);
        }

        Ok(VirtioNetLegacy {
            rx,
            tx,
            rx_bufs: mem.rx_bufs,
            rx_bufs_pa: mem.rx_bufs_pa,
            tx_bufs: mem.tx_bufs,
            tx_bufs_pa: mem.tx_bufs_pa,
            mac,
            negotiated: want,
            rx_seen: 0,
            tx_seen: 0,
            tx_free: [true; TX_SLOTS],
        })
    }

    /// Reclaim TX staging slots whose chains the device has marked used.
    fn reclaim_tx(&mut self) {
        while self.tx_seen != self.tx.used_idx() {
            let (head, _) = self.tx.used_elem(self.tx_seen);
            let slot = (head / 2) as usize;
            if slot < TX_SLOTS {
                self.tx_free[slot] = true;
            }
            self.tx_seen = self.tx_seen.wrapping_add(1);
        }
    }

    /// Transmit one Ethernet frame: stage `12-byte header + frame` in a free slot, publish the
    /// 2-descriptor chain (header, payload), ring the TX doorbell.
    pub fn transmit<T: VirtioTransport>(&mut self, t: &mut T, frame: &[u8]) -> Result<(), TxError> {
        if VIRTIO_NET_HDR_LEN + frame.len() > TX_BUF_LEN {
            return Err(TxError::FrameTooBig);
        }
        self.reclaim_tx();
        let slot = match self.tx_free.iter().position(|&f| f) {
            Some(s) => s,
            None => return Err(TxError::Busy),
        };
        self.tx_free[slot] = false;

        let base = slot * TX_BUF_LEN;
        let hdr = VirtioNetHdr { num_buffers: 1, ..VirtioNetHdr::default() };
        self.tx_bufs[base..base + VIRTIO_NET_HDR_LEN].copy_from_slice(&hdr.to_bytes());
        self.tx_bufs[base + VIRTIO_NET_HDR_LEN..base + VIRTIO_NET_HDR_LEN + frame.len()].copy_from_slice(frame);

        let d0 = (slot * 2) as u16; // header descriptor
        let d1 = d0 + 1; // payload descriptor
        let pa = self.tx_bufs_pa + base as u64;
        self.tx.write_desc(d0, pa, VIRTIO_NET_HDR_LEN as u32, DESC_F_NEXT, d1);
        self.tx.write_desc(d1, pa + VIRTIO_NET_HDR_LEN as u64, frame.len() as u32, 0, 0);
        self.tx.push_avail(d0);
        t.write16(REG_QUEUE_NOTIFY, 1);
        Ok(())
    }

    /// Poll for one received frame. Returns the Ethernet frame with the 12-byte virtio header
    /// stripped, and re-posts the buffer to the device. `None` if nothing arrived (or the frame was
    /// undecodable / spanned multiple buffers, which our buffer size prevents for real MTUs).
    pub fn poll_rx<T: VirtioTransport>(&mut self, t: &mut T) -> Option<Vec<u8>> {
        if self.rx_seen == self.rx.used_idx() {
            return None;
        }
        let (head, written) = self.rx.used_elem(self.rx_seen);
        self.rx_seen = self.rx_seen.wrapping_add(1);

        let slot = head as usize;
        let mut out = None;
        if slot < RX_BUF_COUNT && (written as usize) <= RX_BUF_LEN {
            let base = slot * RX_BUF_LEN;
            let buf = &self.rx_bufs[base..base + written as usize];
            if let Some(h) = VirtioNetHdr::parse(buf) {
                // With F_MRG_RXBUF a frame may span buffers; ours are 2048 bytes, so any standard
                // frame fits in one. Anything else is dropped rather than mis-assembled.
                if h.num_buffers <= 1 && written as usize > VIRTIO_NET_HDR_LEN {
                    out = Some(buf[VIRTIO_NET_HDR_LEN..].to_vec());
                }
            }
        }

        // Re-post the buffer so the device always has RX capacity, and ring the RX doorbell.
        if slot < RX_BUF_COUNT {
            self.rx.write_desc(
                head as u16,
                self.rx_bufs_pa + (slot * RX_BUF_LEN) as u64,
                RX_BUF_LEN as u32,
                DESC_F_WRITE,
                0,
            );
            self.rx.push_avail(head as u16);
            t.write16(REG_QUEUE_NOTIFY, 0);
        }
        out
    }

    /// Read-and-acknowledge the legacy ISR register. One read reports every pending cause AND
    /// de-asserts the INTx line, so the caller must act on the whole returned value — a re-read
    /// would show zero. Safe to call from a polled loop too (a zero read is harmless).
    pub fn ack_isr<T: VirtioTransport>(&mut self, t: &mut T) -> IsrStatus {
        IsrStatus(t.read8(REG_ISR))
    }

    /// Ask the device to (not) interrupt when it consumes RX buffers. Pure avail-ring hint —
    /// frames still land and [`Self::poll_rx`] still drains them either way.
    pub fn set_rx_interrupt(&mut self, wanted: bool) {
        self.rx.set_avail_flags(if wanted { 0 } else { VRING_AVAIL_F_NO_INTERRUPT });
    }

    /// Ask the device to (not) interrupt on TX completions. Drivers typically suppress these and
    /// reclaim lazily in [`Self::transmit`]; RX interrupts stay on for latency.
    pub fn set_tx_interrupt(&mut self, wanted: bool) {
        self.tx.set_avail_flags(if wanted { 0 } else { VRING_AVAIL_F_NO_INTERRUPT });
    }

    /// Interrupt service entry point: acknowledge the ISR, then act on every cause it reported —
    /// reclaim completed TX slots and drain all pending RX frames (bounded by the posted-buffer
    /// count, so the loop cannot spin). Returns the decoded status plus the received frames;
    /// `config_change` is left to the caller (re-read config space if it cares).
    pub fn handle_interrupt<T: VirtioTransport>(&mut self, t: &mut T) -> (IsrStatus, Vec<Vec<u8>>) {
        let isr = self.ack_isr(t);
        let mut frames = Vec::new();
        if isr.queue_interrupt() {
            self.reclaim_tx();
            while let Some(f) = self.poll_rx(t) {
                frames.push(f);
            }
        }
        (isr, frames)
    }

    /// RX ring accessor for tests/diagnostics.
    pub fn rx_ring(&self) -> &VirtqRing<'a> {
        &self.rx
    }

    /// TX ring accessor for tests/diagnostics.
    pub fn tx_ring(&self) -> &VirtqRing<'a> {
        &self.tx
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;

    /// In-memory legacy virtio-net device model: a register file plus enough behavior to check the
    /// driver's handshake — records every status write and doorbell ring, serves per-queue sizes.
    struct MockDev {
        features: u32,
        queue_sizes: [u16; 2],
        selected: u16,
        status_writes: Vec<u8>,
        guest_features: u32,
        pfns: [u32; 2],
        notifies: Vec<u16>,
        mac: [u8; 6],
        /// Pending ISR causes; reading REG_ISR returns AND clears them (read-to-ack), like hardware.
        isr: u8,
    }

    impl MockDev {
        fn new() -> MockDev {
            MockDev {
                features: F_MAC | F_MRG_RXBUF | (1 << 0) | (1 << 16), // extra bits the driver must NOT accept
                queue_sizes: [256, 256],
                selected: 0,
                status_writes: Vec::new(),
                guest_features: 0,
                pfns: [0; 2],
                notifies: Vec::new(),
                mac: [0x52, 0x54, 0x00, 0x12, 0x34, 0x56],
                isr: 0,
            }
        }
    }

    impl VirtioTransport for MockDev {
        fn read8(&mut self, off: u16) -> u8 {
            match off {
                REG_STATUS => *self.status_writes.last().unwrap_or(&0),
                REG_ISR => core::mem::take(&mut self.isr), // read-to-ack
                _ if (REG_NET_MAC..REG_NET_MAC + 6).contains(&off) => self.mac[(off - REG_NET_MAC) as usize],
                _ => 0,
            }
        }
        fn write8(&mut self, off: u16, v: u8) {
            if off == REG_STATUS {
                self.status_writes.push(v);
            }
        }
        fn read16(&mut self, off: u16) -> u16 {
            match off {
                REG_QUEUE_SIZE => self.queue_sizes[self.selected as usize % 2],
                _ => 0,
            }
        }
        fn write16(&mut self, off: u16, v: u16) {
            match off {
                REG_QUEUE_SELECT => self.selected = v,
                REG_QUEUE_NOTIFY => self.notifies.push(v),
                _ => {}
            }
        }
        fn read32(&mut self, off: u16) -> u32 {
            match off {
                REG_DEVICE_FEATURES => self.features,
                _ => 0,
            }
        }
        fn write32(&mut self, off: u16, v: u32) {
            match off {
                REG_GUEST_FEATURES => self.guest_features = v,
                REG_QUEUE_PFN => self.pfns[self.selected as usize % 2] = v,
                _ => {}
            }
        }
    }

    /// Heap-backed DMA arenas with fake (aligned) physical addresses for the ring math.
    struct Arenas {
        rx_q: Vec<u8>,
        tx_q: Vec<u8>,
        rx_b: Vec<u8>,
        tx_b: Vec<u8>,
    }
    const RXQ_PA: u64 = 0x0010_0000;
    const TXQ_PA: u64 = 0x0020_0000;
    const RXB_PA: u64 = 0x0030_0000;
    const TXB_PA: u64 = 0x0040_0000;

    impl Arenas {
        fn new() -> Arenas {
            Arenas {
                rx_q: vec![0u8; QUEUE_ARENA_LEN],
                tx_q: vec![0u8; QUEUE_ARENA_LEN],
                rx_b: vec![0u8; RX_BUF_COUNT * RX_BUF_LEN],
                tx_b: vec![0u8; TX_SLOTS * TX_BUF_LEN],
            }
        }
        fn mem(&mut self) -> NicMem<'_> {
            NicMem {
                rx_queue: &mut self.rx_q,
                rx_queue_pa: RXQ_PA,
                tx_queue: &mut self.tx_q,
                tx_queue_pa: TXQ_PA,
                rx_bufs: &mut self.rx_b,
                rx_bufs_pa: RXB_PA,
                tx_bufs: &mut self.tx_b,
                tx_bufs_pa: TXB_PA,
            }
        }
    }

    // ── handshake (KERN-STEP-4: the part of the driver that runs at CPL 3) ───────────────────────────

    #[test]
    fn handshake_uses_all_three_widths_and_releases_the_device() {
        let mut d = MockDev::new();
        let h = handshake(&mut d).unwrap();
        assert_eq!(h.negotiated, F_MAC | F_MRG_RXBUF);
        assert_eq!(h.offered, d.features, "the feature read is the device's, not the negotiated set");
        assert_eq!(h.status, STATUS_ACKNOWLEDGE | STATUS_DRIVER);
        assert_eq!((h.rx_queue_size, h.tx_queue_size), (256, 256));
        assert_eq!(h.mac, [0x52, 0x54, 0x00, 0x12, 0x34, 0x56]);
        assert_eq!(d.guest_features, F_MAC | F_MRG_RXBUF, "only the accepted features are written back");
        assert_eq!(d.status_writes.last(), Some(&0), "released: nothing was posted so nothing may be left running");
        assert!(!d.status_writes.contains(&STATUS_DRIVER_OK), "a handshake must never reach DRIVER_OK");
        assert!(d.pfns == [0; 2], "no queue was posted");
    }

    #[test]
    fn handshake_fails_the_device_on_a_missing_feature_or_a_bad_queue() {
        let mut d = MockDev::new();
        d.features = F_MAC; // no MRG_RXBUF
        assert_eq!(handshake(&mut d), Err(InitError::MissingFeatures(F_MAC)));
        assert_eq!(d.status_writes.last(), Some(&STATUS_FAILED));
        let mut d = MockDev::new();
        d.queue_sizes = [256, 100]; // TX queue not a power of two
        assert_eq!(handshake(&mut d), Err(InitError::BadQueueSize(100)));
        assert_eq!(d.status_writes.last(), Some(&STATUS_FAILED));
        let mut d = MockDev::new();
        d.queue_sizes = [0, 256]; // absent RX queue
        assert_eq!(handshake(&mut d), Err(InitError::BadQueueSize(0)));
    }

    #[test]
    fn init_still_negotiates_through_the_shared_function() {
        let mut d = MockDev::new();
        let mut a = Arenas::new();
        let nic = VirtioNetLegacy::init(&mut d, a.mem()).unwrap();
        assert_eq!(nic.negotiated, F_MAC | F_MRG_RXBUF);
        assert_eq!(d.status_writes[..3], [0, STATUS_ACKNOWLEDGE, STATUS_ACKNOWLEDGE | STATUS_DRIVER]);
        assert_eq!(d.status_writes.last(), Some(&(STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_DRIVER_OK)));
    }

    // ── layout ────────────────────────────────────────────────────────────────────────────────────

    #[test]
    fn layout_for_256_matches_legacy_spec() {
        let l = VirtqLayout::for_size(256);
        assert_eq!(l.desc, 0);
        assert_eq!(l.avail, 16 * 256); // 4096
        // avail = 4 + 2*256 + 2 = 518 bytes → desc+avail = 4614 → used on next page boundary
        assert_eq!(l.used, 8192);
        assert_eq!(l.total, 8192 + 4 + 8 * 256 + 2); // 10246
        assert!(QUEUE_ARENA_LEN >= l.total);
    }

    #[test]
    fn layout_small_queue() {
        let l = VirtqLayout::for_size(8);
        assert_eq!(l.avail, 128);
        // desc(128) + avail(4+16+2=22) = 150 → used at 4096
        assert_eq!(l.used, 4096);
        assert_eq!(l.total, 4096 + 4 + 64 + 2);
    }

    // ── ring primitives ───────────────────────────────────────────────────────────────────────────

    #[test]
    fn ring_rejects_bad_geometry() {
        let mut m = vec![0u8; QUEUE_ARENA_LEN];
        assert_eq!(VirtqRing::new(&mut m, 0, 0x1000).unwrap_err(), InitError::BadQueueSize(0));
        assert_eq!(VirtqRing::new(&mut m, 512, 0x1000).unwrap_err(), InitError::BadQueueSize(512));
        assert_eq!(VirtqRing::new(&mut m, 100, 0x1000).unwrap_err(), InitError::BadQueueSize(100)); // not pow2
        assert_eq!(VirtqRing::new(&mut m, 256, 0x1001).unwrap_err(), InitError::UnalignedArena);
        let mut small = vec![0u8; 64];
        assert_eq!(VirtqRing::new(&mut small, 256, 0x1000).unwrap_err(), InitError::ArenaTooSmall);
    }

    #[test]
    fn ring_descriptor_roundtrip_and_wire_bytes() {
        let mut m = vec![0u8; QUEUE_ARENA_LEN];
        let mut r = VirtqRing::new(&mut m, 256, 0x7000).unwrap();
        assert_eq!(r.pfn(), 0x7);
        r.write_desc(3, 0xDE_AD_BE_EF_00, 1514, DESC_F_NEXT, 4);
        assert_eq!(r.read_desc(3), (0xDE_AD_BE_EF_00, 1514, DESC_F_NEXT, 4));
        // wire bytes at desc[3] are exact little-endian
        let off = 16 * 3;
        assert_eq!(&m[off..off + 8], &0xDE_AD_BE_EF_00u64.to_le_bytes());
        assert_eq!(&m[off + 8..off + 12], &1514u32.to_le_bytes());
        assert_eq!(&m[off + 12..off + 14], &DESC_F_NEXT.to_le_bytes());
        assert_eq!(&m[off + 14..off + 16], &4u16.to_le_bytes());
    }

    #[test]
    fn ring_avail_publish_bumps_idx_and_writes_slot() {
        let mut m = vec![0u8; QUEUE_ARENA_LEN];
        let mut r = VirtqRing::new(&mut m, 256, 0x1000).unwrap();
        r.push_avail(7);
        r.push_avail(9);
        assert_eq!(r.avail_idx(), 2);
        let l = r.layout();
        // avail.idx at +2, ring slots at +4
        assert_eq!(get16(&m, l.avail + 2), 2);
        assert_eq!(get16(&m, l.avail + 4), 7);
        assert_eq!(get16(&m, l.avail + 6), 9);
    }

    #[test]
    fn ring_used_read() {
        let mut m = vec![0u8; QUEUE_ARENA_LEN];
        let r = VirtqRing::new(&mut m, 256, 0x1000).unwrap();
        let l = r.layout();
        // the "device" reports one completion: head desc 5, 60 bytes written
        put16(&mut m, l.used + 2, 1);
        put32(&mut m, l.used + 4, 5);
        put32(&mut m, l.used + 8, 60);
        let r = VirtqRing { mem: &mut m, layout: l, base_pa: 0x1000, avail_idx: 0 };
        assert_eq!(r.used_idx(), 1);
        assert_eq!(r.used_elem(0), (5, 60));
    }

    // ── init handshake ────────────────────────────────────────────────────────────────────────────

    #[test]
    fn init_full_handshake() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();

        // status ceremony in order: reset, ACK, ACK|DRIVER, ACK|DRIVER|DRIVER_OK
        assert_eq!(
            dev.status_writes,
            vec![
                0,
                STATUS_ACKNOWLEDGE,
                STATUS_ACKNOWLEDGE | STATUS_DRIVER,
                STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_DRIVER_OK
            ]
        );
        // only the wanted features accepted — the device's extra bits must be dropped
        assert_eq!(dev.guest_features, F_MAC | F_MRG_RXBUF);
        assert_eq!(nic.negotiated, F_MAC | F_MRG_RXBUF);
        // both queue PFNs registered
        assert_eq!(dev.pfns[0], (RXQ_PA >> 12) as u32);
        assert_eq!(dev.pfns[1], (TXQ_PA >> 12) as u32);
        // MAC read from config space
        assert_eq!(nic.mac, [0x52, 0x54, 0x00, 0x12, 0x34, 0x56]);
        // RX buffers pre-posted: avail idx == RX_BUF_COUNT, each desc device-writable at its buffer
        assert_eq!(nic.rx_ring().avail_idx(), RX_BUF_COUNT as u16);
        for i in 0..RX_BUF_COUNT as u16 {
            let (addr, len, flags, _) = nic.rx_ring().read_desc(i);
            assert_eq!(addr, RXB_PA + i as u64 * RX_BUF_LEN as u64);
            assert_eq!(len, RX_BUF_LEN as u32);
            assert_eq!(flags, DESC_F_WRITE);
        }
    }

    #[test]
    fn init_refuses_missing_features_and_marks_failed() {
        let mut dev = MockDev::new();
        dev.features = F_MAC; // no MRG_RXBUF
        let mut ar = Arenas::new();
        let err = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap_err();
        assert_eq!(err, InitError::MissingFeatures(F_MAC));
        assert_eq!(dev.status_writes.last(), Some(&STATUS_FAILED));
    }

    #[test]
    fn init_refuses_absent_queue() {
        let mut dev = MockDev::new();
        dev.queue_sizes = [0, 256];
        let mut ar = Arenas::new();
        assert_eq!(VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap_err(), InitError::BadQueueSize(0));
        assert_eq!(dev.status_writes.last(), Some(&STATUS_FAILED));
    }

    // ── TX ────────────────────────────────────────────────────────────────────────────────────────

    #[test]
    fn transmit_stages_header_chain_and_rings_doorbell() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();
        dev.notifies.clear();

        let frame = [0xEEu8; 60];
        nic.transmit(&mut dev, &frame).unwrap();

        // 2-descriptor chain: [12-byte header] -> [frame]
        let (a0, l0, f0, n0) = nic.tx_ring().read_desc(0);
        let (a1, l1, f1, _) = nic.tx_ring().read_desc(1);
        assert_eq!((a0, l0, f0, n0), (TXB_PA, VIRTIO_NET_HDR_LEN as u32, DESC_F_NEXT, 1));
        assert_eq!((a1, l1, f1), (TXB_PA + VIRTIO_NET_HDR_LEN as u64, 60, 0));
        assert_eq!(nic.tx_ring().avail_idx(), 1);
        // TX doorbell (queue 1) rung exactly once
        assert_eq!(dev.notifies, vec![1]);
        // staged bytes: valid 12-byte header (num_buffers=1) followed by the frame
        let hdr = VirtioNetHdr::parse(&ar.tx_b[..VIRTIO_NET_HDR_LEN]).unwrap();
        assert_eq!(hdr.num_buffers, 1);
        assert_eq!(hdr.gso_type, crate::VIRTIO_NET_HDR_GSO_NONE);
        assert_eq!(&ar.tx_b[VIRTIO_NET_HDR_LEN..VIRTIO_NET_HDR_LEN + 60], &frame[..]);
    }

    #[test]
    fn transmit_all_slots_busy_then_reclaim() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();

        for _ in 0..TX_SLOTS {
            nic.transmit(&mut dev, &[1, 2, 3]).unwrap();
        }
        assert_eq!(nic.transmit(&mut dev, &[9]).unwrap_err(), TxError::Busy);

        // the device completes the first chain (head desc 0) → its slot becomes reusable
        let l = nic.tx_ring().layout();
        put16(nic.tx.mem, l.used + 2, 1);
        put32(nic.tx.mem, l.used + 4, 0);
        nic.transmit(&mut dev, &[9]).unwrap();
    }

    #[test]
    fn transmit_rejects_oversize_frame() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();
        let big = vec![0u8; TX_BUF_LEN]; // + 12-byte header > TX_BUF_LEN
        assert_eq!(nic.transmit(&mut dev, &big).unwrap_err(), TxError::FrameTooBig);
    }

    // ── RX ────────────────────────────────────────────────────────────────────────────────────────

    /// Simulate the device delivering `frame` into RX buffer `slot`.
    fn deliver(nic: &mut VirtioNetLegacy<'_>, slot: usize, frame: &[u8], used_count: u16) {
        let hdr = VirtioNetHdr { num_buffers: 1, ..VirtioNetHdr::default() };
        let base = slot * RX_BUF_LEN;
        nic.rx_bufs[base..base + VIRTIO_NET_HDR_LEN].copy_from_slice(&hdr.to_bytes());
        nic.rx_bufs[base + VIRTIO_NET_HDR_LEN..base + VIRTIO_NET_HDR_LEN + frame.len()].copy_from_slice(frame);
        let l = nic.rx.layout();
        let n = used_count.wrapping_sub(1);
        let off = l.used + 4 + 8 * (n as usize % l.queue_size as usize);
        put32(nic.rx.mem, off, slot as u32);
        put32(nic.rx.mem, off + 4, (VIRTIO_NET_HDR_LEN + frame.len()) as u32);
        put16(nic.rx.mem, l.used + 2, used_count);
    }

    #[test]
    fn poll_rx_strips_header_and_reposts_buffer() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();
        dev.notifies.clear();

        assert_eq!(nic.poll_rx(&mut dev), None); // nothing yet

        let frame = [0xABu8; 42];
        deliver(&mut nic, 3, &frame, 1);

        let got = nic.poll_rx(&mut dev).expect("frame");
        assert_eq!(got, &frame[..]);
        // buffer 3 re-posted: avail advanced past the initial RX_BUF_COUNT posts, RX doorbell rung
        assert_eq!(nic.rx_ring().avail_idx(), RX_BUF_COUNT as u16 + 1);
        assert_eq!(dev.notifies, vec![0]);
        // drained
        assert_eq!(nic.poll_rx(&mut dev), None);
    }

    #[test]
    fn poll_rx_two_frames_in_order() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();

        deliver(&mut nic, 0, &[0x11; 20], 1);
        deliver(&mut nic, 1, &[0x22; 30], 2);
        assert_eq!(nic.poll_rx(&mut dev).unwrap(), vec![0x11; 20]);
        assert_eq!(nic.poll_rx(&mut dev).unwrap(), vec![0x22; 30]);
        assert_eq!(nic.poll_rx(&mut dev), None);
    }

    #[test]
    fn poll_rx_drops_multibuffer_frame_but_reposts() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();

        // a (theoretical) frame spanning 2 buffers — must be dropped, not mis-assembled
        let hdr = VirtioNetHdr { num_buffers: 2, ..VirtioNetHdr::default() };
        nic.rx_bufs[..VIRTIO_NET_HDR_LEN].copy_from_slice(&hdr.to_bytes());
        let l = nic.rx.layout();
        put32(nic.rx.mem, l.used + 4, 0);
        put32(nic.rx.mem, l.used + 8, RX_BUF_LEN as u32);
        put16(nic.rx.mem, l.used + 2, 1);

        assert_eq!(nic.poll_rx(&mut dev), None);
        assert_eq!(nic.rx_ring().avail_idx(), RX_BUF_COUNT as u16 + 1); // still re-posted
    }

    // ── interrupts ────────────────────────────────────────────────────────────────────────────────

    #[test]
    fn ack_isr_is_read_to_ack() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();

        dev.isr = ISR_QUEUE | ISR_CONFIG;
        let isr = nic.ack_isr(&mut dev);
        assert!(isr.queue_interrupt());
        assert!(isr.config_change());
        assert!(!isr.is_spurious());
        // the read cleared the register — a second ack sees nothing (spurious)
        assert!(nic.ack_isr(&mut dev).is_spurious());
    }

    #[test]
    fn interrupt_suppression_writes_avail_flags_wire_bytes() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();

        // default: interrupts wanted on both rings (flags word = 0)
        assert_eq!(nic.rx_ring().avail_flags(), 0);
        assert_eq!(nic.tx_ring().avail_flags(), 0);

        nic.set_tx_interrupt(false);
        nic.set_rx_interrupt(false);
        assert_eq!(nic.tx_ring().avail_flags(), VRING_AVAIL_F_NO_INTERRUPT);
        assert_eq!(nic.rx_ring().avail_flags(), VRING_AVAIL_F_NO_INTERRUPT);
        // exact wire bytes: LE u16 at avail+0
        let l = nic.tx_ring().layout();
        assert_eq!(&nic.tx.mem[l.avail..l.avail + 2], &1u16.to_le_bytes());

        nic.set_rx_interrupt(true);
        assert_eq!(nic.rx_ring().avail_flags(), 0);
    }

    #[test]
    fn handle_interrupt_drains_rx_and_reclaims_tx() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();

        // occupy every TX slot, then have the device complete chain 0 (head desc 0)
        for _ in 0..TX_SLOTS {
            nic.transmit(&mut dev, &[1, 2, 3]).unwrap();
        }
        assert_eq!(nic.transmit(&mut dev, &[9]).unwrap_err(), TxError::Busy);
        let l = nic.tx_ring().layout();
        put16(nic.tx.mem, l.used + 2, 1);
        put32(nic.tx.mem, l.used + 4, 0);

        // two RX frames pending, line asserted for queue activity
        deliver(&mut nic, 0, &[0x11; 20], 1);
        deliver(&mut nic, 1, &[0x22; 30], 2);
        dev.isr = ISR_QUEUE;

        let (isr, frames) = nic.handle_interrupt(&mut dev);
        assert!(isr.queue_interrupt());
        assert_eq!(frames, vec![vec![0x11; 20], vec![0x22; 30]]);
        // TX slot 0 was reclaimed inside the handler — transmit succeeds again
        nic.transmit(&mut dev, &[9]).unwrap();
        // everything drained: nothing further pending
        assert_eq!(nic.poll_rx(&mut dev), None);
    }

    #[test]
    fn handle_interrupt_spurious_touches_nothing() {
        let mut dev = MockDev::new();
        let mut ar = Arenas::new();
        let mut nic = VirtioNetLegacy::init(&mut dev, ar.mem()).unwrap();

        // a frame IS pending, but the ISR reports no cause (shared-line neighbor fired) —
        // the handler must not consume work it was not signalled for
        deliver(&mut nic, 0, &[0x33; 10], 1);
        let (isr, frames) = nic.handle_interrupt(&mut dev);
        assert!(isr.is_spurious());
        assert!(frames.is_empty());
        // the frame is still there for the real signal / poll path
        assert_eq!(nic.poll_rx(&mut dev).unwrap(), vec![0x33; 10]);
    }
}

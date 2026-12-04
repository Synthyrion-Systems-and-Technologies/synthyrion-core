// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — virtio-net header + TX/RX frame-queue model (`drv_net`).
//!
//! The **virtio-NET-specific safe half** of a virtio network driver (SYNTHYRION_KERNEL_BOM.md — `drv_net`:
//! virtio-net for QEMU, then e1000). Every frame a virtio-net device transfers is prefixed by a small
//! **virtio-net header** carrying offload metadata (checksum offload, GSO/TSO segmentation hints); this
//! crate models that 12-byte modern header's exact little-endian byte layout ([`VirtioNetHdr`]) plus a
//! simple [`NetQueues`] model of the device's TX and RX frame rings — the bookkeeping a driver does to
//! hand frames to the device and take received frames back for the network stack.
//!
//! The generic **split-virtqueue** mechanics (descriptor table, available/used rings, chain alloc/reap)
//! already live in `drv_blk`; this crate deliberately does **not** re-implement them and keeps to the
//! parts that are specific to networking.
//!
//! Pure **safe Rust** — `#![forbid(unsafe_code)]`. What is *deliberately not here*: the real DMA (handing
//! the device physical addresses), the MMIO **doorbell** write that notifies the device of new frames, and
//! the memory barriers — those are `unsafe` hardware pokes that live in `synthyrion_hal`. This crate is a
//! standalone, allocation-only model with no dependency on other workspace crates.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::collections::VecDeque;
use alloc::vec::Vec;

pub mod driver;

/// Header flag: the driver/device must compute/complete the partial checksum described by
/// `csum_start`/`csum_offset` for this frame (checksum offload on transmit).
pub const VIRTIO_NET_HDR_F_NEEDS_CSUM: u8 = 1;
/// Header flag: the device has validated the received frame's checksum; the stack may trust it.
pub const VIRTIO_NET_HDR_F_DATA_VALID: u8 = 2;

/// GSO type: no generic segmentation offload — the frame is a single, complete packet.
pub const VIRTIO_NET_HDR_GSO_NONE: u8 = 0;
/// GSO type: TCP segmentation over IPv4 (TSOv4).
pub const GSO_TCPV4: u8 = 1;
/// GSO type: UDP fragmentation offload (UFO).
pub const GSO_UDP: u8 = 3;
/// GSO type: TCP segmentation over IPv6 (TSOv6).
pub const GSO_TCPV6: u8 = 4;

/// The 12-byte **modern** virtio-net header that prefixes every frame on the wire. All multi-byte fields
/// are **little-endian**. Layout: `flags`(1) + `gso_type`(1) + `hdr_len`(2) + `gso_size`(2) +
/// `csum_start`(2) + `csum_offset`(2) + `num_buffers`(2) = 12 bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VirtioNetHdr {
    /// [`VIRTIO_NET_HDR_F_NEEDS_CSUM`] / [`VIRTIO_NET_HDR_F_DATA_VALID`] offload flags.
    pub flags: u8,
    /// GSO type: [`VIRTIO_NET_HDR_GSO_NONE`] / [`GSO_TCPV4`] / [`GSO_UDP`] / [`GSO_TCPV6`].
    pub gso_type: u8,
    /// Length of the protocol headers (ethernet + IP + L4) preceding the segmented payload.
    pub hdr_len: u16,
    /// Maximum segment size for GSO (bytes of payload per emitted segment).
    pub gso_size: u16,
    /// Offset from the start of the frame at which checksumming begins (valid with `NEEDS_CSUM`).
    pub csum_start: u16,
    /// Offset from `csum_start` at which the 16-bit checksum is stored (valid with `NEEDS_CSUM`).
    pub csum_offset: u16,
    /// Number of merged RX buffers this frame spans (mergeable-rxbuf feature); 1 when not merged.
    pub num_buffers: u16,
}

/// Length of the modern virtio-net header in bytes.
pub const VIRTIO_NET_HDR_LEN: usize = 12;

impl VirtioNetHdr {
    /// Serialize to the 12-byte little-endian on-wire layout.
    pub fn to_bytes(&self) -> [u8; 12] {
        let mut out = [0u8; 12];
        out[0] = self.flags;
        out[1] = self.gso_type;
        out[2..4].copy_from_slice(&self.hdr_len.to_le_bytes());
        out[4..6].copy_from_slice(&self.gso_size.to_le_bytes());
        out[6..8].copy_from_slice(&self.csum_start.to_le_bytes());
        out[8..10].copy_from_slice(&self.csum_offset.to_le_bytes());
        out[10..12].copy_from_slice(&self.num_buffers.to_le_bytes());
        out
    }

    /// Parse a 12-byte little-endian header off the front of `bytes`. Returns `None` if fewer than 12
    /// bytes are available.
    pub fn parse(bytes: &[u8]) -> Option<VirtioNetHdr> {
        if bytes.len() < VIRTIO_NET_HDR_LEN {
            return None;
        }
        Some(VirtioNetHdr {
            flags: bytes[0],
            gso_type: bytes[1],
            hdr_len: u16::from_le_bytes([bytes[2], bytes[3]]),
            gso_size: u16::from_le_bytes([bytes[4], bytes[5]]),
            csum_start: u16::from_le_bytes([bytes[6], bytes[7]]),
            csum_offset: u16::from_le_bytes([bytes[8], bytes[9]]),
            num_buffers: u16::from_le_bytes([bytes[10], bytes[11]]),
        })
    }

    /// True if the `NEEDS_CSUM` flag is set — the checksum described by `csum_start`/`csum_offset` must
    /// still be completed.
    pub fn needs_csum(&self) -> bool {
        self.flags & VIRTIO_NET_HDR_F_NEEDS_CSUM != 0
    }

    /// Build a frame buffer: the 12-byte header serialized, immediately followed by `payload`.
    pub fn frame_with_hdr(&self, payload: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(VIRTIO_NET_HDR_LEN + payload.len());
        out.extend_from_slice(&self.to_bytes());
        out.extend_from_slice(payload);
        out
    }
}

/// A simple model of a virtio-net device's TX and RX frame rings: two bounded FIFO queues of complete
/// frames (each including its virtio-net header). The driver enqueues frames to transmit and drains
/// received frames; when a ring is full the frame is refused rather than growing without bound.
pub struct NetQueues {
    tx: VecDeque<Vec<u8>>,
    rx: VecDeque<Vec<u8>>,
    capacity: usize,
}

impl NetQueues {
    /// Create TX and RX rings each holding at most `capacity` frames.
    pub fn new(capacity: usize) -> NetQueues {
        NetQueues {
            tx: VecDeque::new(),
            rx: VecDeque::new(),
            capacity,
        }
    }

    /// Enqueue a frame the driver wants transmitted. Returns `false` (dropping the frame) if the TX ring
    /// is full.
    pub fn queue_tx(&mut self, frame: Vec<u8>) -> bool {
        if self.tx.len() >= self.capacity {
            return false;
        }
        self.tx.push_back(frame);
        true
    }

    /// Take the next frame to hand to the device for transmit (FIFO), or `None` if the TX ring is empty.
    pub fn take_tx(&mut self) -> Option<Vec<u8>> {
        self.tx.pop_front()
    }

    /// Deliver a frame the device received into the RX ring. Returns `false` (dropping the frame) if the
    /// RX ring is full.
    pub fn deliver_rx(&mut self, frame: Vec<u8>) -> bool {
        if self.rx.len() >= self.capacity {
            return false;
        }
        self.rx.push_back(frame);
        true
    }

    /// Pop the next received frame for the network stack (FIFO), or `None` if the RX ring is empty.
    pub fn recv(&mut self) -> Option<Vec<u8>> {
        self.rx.pop_front()
    }

    /// Number of frames currently queued for transmit.
    pub fn tx_len(&self) -> usize {
        self.tx.len()
    }

    /// Number of received frames currently waiting for the stack.
    pub fn rx_len(&self) -> usize {
        self.rx.len()
    }

    /// The maximum number of frames each ring can hold.
    pub fn capacity(&self) -> usize {
        self.capacity
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn virtio_net_hdr_roundtrip_little_endian() {
        let h = VirtioNetHdr {
            flags: VIRTIO_NET_HDR_F_NEEDS_CSUM,
            gso_type: GSO_TCPV4,
            hdr_len: 54,
            gso_size: 1448,
            csum_start: 34,
            csum_offset: 16,
            num_buffers: 1,
        };
        let bytes = h.to_bytes();

        // Byte-exact little-endian layout.
        assert_eq!(bytes[0], VIRTIO_NET_HDR_F_NEEDS_CSUM);
        assert_eq!(bytes[1], GSO_TCPV4);
        assert_eq!(&bytes[2..4], &54u16.to_le_bytes());
        assert_eq!(&bytes[4..6], &1448u16.to_le_bytes());
        assert_eq!(&bytes[6..8], &34u16.to_le_bytes());
        assert_eq!(&bytes[8..10], &16u16.to_le_bytes());
        assert_eq!(&bytes[10..12], &1u16.to_le_bytes());
        // hdr_len = 54 is little-endian: low byte first.
        assert_eq!(bytes[2], 54);
        assert_eq!(bytes[3], 0);

        // parse recovers every field.
        let back = VirtioNetHdr::parse(&bytes).unwrap();
        assert_eq!(back, h);
        assert_eq!(back.flags, VIRTIO_NET_HDR_F_NEEDS_CSUM);
        assert_eq!(back.gso_type, GSO_TCPV4);
        assert_eq!(back.hdr_len, 54);
        assert_eq!(back.gso_size, 1448);
        assert_eq!(back.csum_start, 34);
        assert_eq!(back.csum_offset, 16);
        assert_eq!(back.num_buffers, 1);
    }

    #[test]
    fn parse_too_short_returns_none() {
        let bytes = [0u8; 11]; // < 12
        assert!(VirtioNetHdr::parse(&bytes).is_none());
        // exactly 12 bytes parses.
        let exact = [0u8; 12];
        assert!(VirtioNetHdr::parse(&exact).is_some());
    }

    #[test]
    fn needs_csum_flag() {
        let with = VirtioNetHdr {
            flags: VIRTIO_NET_HDR_F_NEEDS_CSUM,
            ..Default::default()
        };
        assert!(with.needs_csum());

        // DATA_VALID alone does not mean NEEDS_CSUM.
        let valid = VirtioNetHdr {
            flags: VIRTIO_NET_HDR_F_DATA_VALID,
            ..Default::default()
        };
        assert!(!valid.needs_csum());

        let none = VirtioNetHdr::default();
        assert!(!none.needs_csum());
    }

    #[test]
    fn gso_type_constants() {
        assert_eq!(VIRTIO_NET_HDR_GSO_NONE, 0);
        assert_eq!(GSO_TCPV4, 1);
        assert_eq!(GSO_UDP, 3);
        assert_eq!(GSO_TCPV6, 4);
    }

    #[test]
    fn tx_queue_fifo_and_full() {
        let mut q = NetQueues::new(2);
        assert_eq!(q.capacity(), 2);
        assert_eq!(q.tx_len(), 0);
        assert!(q.queue_tx(alloc::vec![1, 2, 3]));
        assert!(q.queue_tx(alloc::vec![4, 5]));
        assert_eq!(q.tx_len(), 2);
        // ring full -> refused, frame dropped.
        assert!(!q.queue_tx(alloc::vec![6]));
        assert_eq!(q.tx_len(), 2);
        // FIFO order out.
        assert_eq!(q.take_tx(), Some(alloc::vec![1, 2, 3]));
        assert_eq!(q.take_tx(), Some(alloc::vec![4, 5]));
        assert_eq!(q.take_tx(), None);
        // after draining, room again.
        assert!(q.queue_tx(alloc::vec![7]));
        assert_eq!(q.tx_len(), 1);
    }

    #[test]
    fn rx_queue_fifo_and_full() {
        let mut q = NetQueues::new(2);
        assert_eq!(q.rx_len(), 0);
        assert!(q.deliver_rx(alloc::vec![0xA]));
        assert!(q.deliver_rx(alloc::vec![0xB]));
        assert_eq!(q.rx_len(), 2);
        // ring full -> refused.
        assert!(!q.deliver_rx(alloc::vec![0xC]));
        assert_eq!(q.rx_len(), 2);
        // FIFO order to the stack.
        assert_eq!(q.recv(), Some(alloc::vec![0xA]));
        assert_eq!(q.recv(), Some(alloc::vec![0xB]));
        assert_eq!(q.recv(), None);
    }

    #[test]
    fn tx_and_rx_are_independent() {
        let mut q = NetQueues::new(1);
        assert!(q.queue_tx(alloc::vec![0x11]));
        // TX full does not block RX.
        assert!(q.deliver_rx(alloc::vec![0x22]));
        assert_eq!(q.tx_len(), 1);
        assert_eq!(q.rx_len(), 1);
        assert_eq!(q.take_tx(), Some(alloc::vec![0x11]));
        assert_eq!(q.recv(), Some(alloc::vec![0x22]));
    }

    #[test]
    fn frame_with_hdr_prepends_twelve_bytes() {
        let h = VirtioNetHdr {
            flags: VIRTIO_NET_HDR_F_NEEDS_CSUM,
            gso_type: GSO_TCPV4,
            hdr_len: 54,
            gso_size: 1448,
            csum_start: 34,
            csum_offset: 16,
            num_buffers: 1,
        };
        let payload = [0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0x11];
        let frame = h.frame_with_hdr(&payload);

        assert_eq!(frame.len(), VIRTIO_NET_HDR_LEN + payload.len());
        assert_eq!(frame.len(), 12 + 6);
        // first 12 bytes are the header.
        assert_eq!(&frame[..12], &h.to_bytes());
        // remaining bytes are the payload verbatim.
        assert_eq!(&frame[12..], &payload);

        // round-trips: parse the header back off the front.
        let back = VirtioNetHdr::parse(&frame).unwrap();
        assert_eq!(back, h);
    }
}

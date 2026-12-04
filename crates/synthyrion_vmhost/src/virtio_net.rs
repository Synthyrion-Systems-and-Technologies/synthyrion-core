// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The virtio network device (virtio 1.x spec section 5.1) for the MODERN transport: queue 0 receiveq, queue 1 transmitq, no control queue, features `VIRTIO_NET_F_MAC` and
//! `VIRTIO_NET_F_STATUS` (plus the transport's `VIRTIO_F_VERSION_1`); no checksum / TSO / mergeable-buffer offloads, so every frame is complete and every buffer holds a whole frame.
//! With VERSION_1 the header in front of every frame is the 12-byte `virtio_net_hdr_v1` (flags, gso_type, hdr_len, gso_size, csum_start, csum_offset, num_buffers); the device writes it zero
//! with `num_buffers` = 1 on receive (spec 5.1.6.4) and ignores it on transmit (no offload was negotiated).
//!
//! The wire is simulated: the transmitted frame goes to a [`Gateway`](crate::netsim::Gateway) that answers ARP and ICMP echo, and the answer is queued for the receiveq. Guest-controlled
//! sizes: a transmit chain longer than a frame can be is consumed and dropped (counted), a receive buffer too small for the frame drops the frame (counted); nothing is read or written
//! outside the chain.

use crate::mem::GuestMemory;
use crate::netsim::Gateway;
use crate::virtio_pci::VirtioBackend;
use crate::virtq::{Queue, QueueError};
use alloc::collections::VecDeque;
use alloc::vec::Vec;

pub const DEVICE_ID: u32 = 1;
pub const RECEIVEQ: usize = 0;
pub const TRANSMITQ: usize = 1;
/// `VIRTIO_NET_F_MAC` (bit 5) and `VIRTIO_NET_F_STATUS` (bit 16).
pub const F_MAC: u32 = 1 << 5;
pub const F_STATUS: u32 = 1 << 16;
/// `VIRTIO_NET_S_LINK_UP`.
pub const S_LINK_UP: u16 = 1;
/// The v1 header length.
pub const HDR_LEN: usize = 12;
/// The largest Ethernet frame accepted (without the FCS): a 64 KiB bound well above any MTU this device advertises.
pub const MAX_FRAME: usize = 65535;
/// Frames waiting for receive buffers.
pub const RX_BACKLOG: usize = 256;

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NetPlant {
    None,
    /// A received frame is returned with the used length of the frame only (the 12-byte header is not counted): the driver trims 12 bytes of payload.
    RxLengthWithoutHeader,
    /// Transmitted frames are not handed to the wire.
    TxDropped,
    /// The oversize check is removed: a chain longer than any frame is read in full (bounded only by the chain).
    NoTxSizeCheck,
}

pub struct VirtioNet {
    mac: [u8; 6],
    rx: VecDeque<Vec<u8>>,
    tx_log: Vec<Vec<u8>>,
    pub gateway: Option<Gateway>,
    plant: NetPlant,
    pub tx_frames: u64,
    pub rx_frames: u64,
    /// Frames dropped: too short to hold a header, longer than [`MAX_FRAME`].
    pub tx_dropped: u64,
    /// Received frames dropped: the receive buffer was too small, or the backlog was full.
    pub rx_dropped: u64,
}

impl VirtioNet {
    pub fn new(mac: [u8; 6]) -> VirtioNet {
        VirtioNet { mac, rx: VecDeque::new(), tx_log: Vec::new(), gateway: None, plant: NetPlant::None, tx_frames: 0, rx_frames: 0, tx_dropped: 0, rx_dropped: 0 }
    }

    pub fn with_gateway(mut self, g: Gateway) -> VirtioNet {
        self.gateway = Some(g);
        self
    }

    pub fn with_plant(mut self, p: NetPlant) -> VirtioNet {
        self.plant = p;
        self
    }

    pub fn mac(&self) -> [u8; 6] {
        self.mac
    }

    /// A frame from the wire for the guest.
    pub fn push_rx(&mut self, frame: Vec<u8>) {
        if self.rx.len() >= RX_BACKLOG {
            self.rx_dropped += 1;
            return;
        }
        self.rx.push_back(frame);
    }

    /// Every frame the guest has transmitted since the last call.
    pub fn take_tx(&mut self) -> Vec<Vec<u8>> {
        core::mem::take(&mut self.tx_log)
    }
}

impl VirtioBackend for VirtioNet {
    fn device_id(&self) -> u32 {
        DEVICE_ID
    }
    fn pci_class(&self) -> u32 {
        0x02_00_00
    }
    fn features(&self) -> u32 {
        F_MAC | F_STATUS
    }
    fn queue_count(&self) -> usize {
        2
    }
    /// Device configuration: `mac[6]` at 0, `status` (u16, link up) at 6.
    fn config_read(&self, off: u32, size: u8) -> u32 {
        let mut cfg = [0u8; 8];
        cfg[..6].copy_from_slice(&self.mac);
        cfg[6..8].copy_from_slice(&S_LINK_UP.to_le_bytes());
        let mut v = 0u32;
        for i in 0..u32::from(size.min(4)) {
            let b = off.checked_add(i).and_then(|o| cfg.get(o as usize)).copied().unwrap_or(0);
            v |= u32::from(b) << (8 * i);
        }
        v
    }
    fn wants_service(&self, q: usize) -> bool {
        q == RECEIVEQ && !self.rx.is_empty()
    }

    fn process(&mut self, q: usize, queue: &mut Queue, mem: &mut dyn GuestMemory) -> Result<bool, QueueError> {
        let mut returned = false;
        match q {
            TRANSMITQ => {
                while let Some(chain) = queue.pop(mem)? {
                    if chain.writable_len() != 0 {
                        return Err(QueueError::BadOrder); // a transmit buffer is device-readable only
                    }
                    let total = chain.readable_len();
                    let too_big = total > (HDR_LEN + MAX_FRAME) as u64 && self.plant != NetPlant::NoTxSizeCheck;
                    if total < HDR_LEN as u64 || too_big {
                        self.tx_dropped += 1;
                    } else {
                        let n = (total - HDR_LEN as u64) as usize;
                        let mut frame = alloc::vec![0u8; 0];
                        let mut got = 0usize;
                        let mut buf = [0u8; 4096];
                        while got < n {
                            let want = (n - got).min(4096);
                            let r = chain.read_at(mem, (HDR_LEN + got) as u64, &mut buf[..want])?;
                            if r == 0 {
                                break;
                            }
                            frame.extend_from_slice(&buf[..r]);
                            got += r;
                        }
                        self.tx_frames += 1;
                        if self.plant != NetPlant::TxDropped {
                            if let Some(g) = self.gateway.as_mut() {
                                if let Some(reply) = g.handle(&frame) {
                                    if self.rx.len() < RX_BACKLOG {
                                        self.rx.push_back(reply);
                                    } else {
                                        self.rx_dropped += 1;
                                    }
                                }
                            }
                            self.tx_log.push(frame);
                        }
                    }
                    queue.push_used(mem, chain.head, 0)?;
                    returned = true;
                }
            }
            RECEIVEQ => {
                while !self.rx.is_empty() {
                    let Some(chain) = queue.pop(mem)? else { break };
                    if chain.readable_len() != 0 {
                        return Err(QueueError::BadOrder); // a receive buffer is device-writable only
                    }
                    let frame = self.rx.pop_front().unwrap_or_default();
                    let need = (HDR_LEN + frame.len()) as u64;
                    if chain.writable_len() < need {
                        self.rx_dropped += 1;
                        queue.push_used(mem, chain.head, 0)?;
                    } else {
                        let mut hdr = [0u8; HDR_LEN];
                        hdr[10..12].copy_from_slice(&1u16.to_le_bytes()); // num_buffers = 1
                        chain.write_at(mem, 0, &hdr)?;
                        chain.write_at(mem, HDR_LEN as u64, &frame)?;
                        self.rx_frames += 1;
                        let used = if self.plant == NetPlant::RxLengthWithoutHeader { frame.len() } else { HDR_LEN + frame.len() };
                        queue.push_used(mem, chain.head, used as u32)?;
                    }
                    returned = true;
                }
            }
            _ => {}
        }
        Ok(returned)
    }
}

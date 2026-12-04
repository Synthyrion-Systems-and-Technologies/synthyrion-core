// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The virtio block device (virtio 1.x spec section 5.2) over a [`FlatRam`] disk image: one request queue, 512-byte sectors, and three optional features: SEG_MAX (the driver may send up to [`SEG_MAX`] data segments per request), FLUSH (the driver may send flush requests, which the device counts) and RO (when the disk is read-only). A request is a chain
//! `[header: type u32, reserved u32, sector u64 (device-readable)] [data buffers] [status byte (device-writable, last)]`.
//!
//! Request-level problems the DRIVER can cause -- a sector range outside the disk, a data length that is not a whole number of sectors, an unknown request type -- are
//! answered in the status byte (IOERR / UNSUPP) with the disk untouched. A chain that is not shaped like a request at all (no header, no status byte) is a QUEUE
//! error: the transport flags DEVICE_NEEDS_RESET. All sector arithmetic is `checked_*`.

use crate::mem::{FlatRam, GuestMemory};
use crate::virtio_pci::VirtioBackend;
use crate::virtq::{Queue, QueueError};

pub const DEVICE_ID: u32 = 2;
pub const SECTOR: u64 = 512;
pub const T_IN: u32 = 0;
pub const T_OUT: u32 = 1;
pub const T_FLUSH: u32 = 4;
pub const T_GET_ID: u32 = 8;
/// Feature bits (virtio 1.x spec 5.2.3): SEG_MAX (config `seg_max` is valid), RO (the device is read-only), FLUSH (flush requests are supported).
pub const F_SEG_MAX: u32 = 1 << 2;
pub const F_RO: u32 = 1 << 5;
pub const F_FLUSH: u32 = 1 << 9;
/// The most data segments one request may carry, advertised in the config space (a request is then header + at most this many + status descriptors, well inside a queue).
pub const SEG_MAX: u32 = 64;
pub const S_OK: u8 = 0;
pub const S_IOERR: u8 = 1;
pub const S_UNSUPP: u8 = 2;
/// The identification string `GET_ID` returns (20 bytes, zero padded).
pub const DEVICE_SERIAL: &[u8] = b"SYNT-VIRTIO-BLK";

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlkPlant {
    None,
    /// The sector range is not checked up front, and a disk access that then fails is swallowed: the request is reported as served.
    NoRangeCheck,
    /// A write is acknowledged but not stored.
    WriteDropped,
    /// Reads return the sector one past the one asked for.
    ReadOffByOne,
    /// A write request type is served even for a read-only disk.
    ReadOnlyIgnored,
    /// No optional feature is offered (a driver then never sends flushes and never splits a request into segments).
    FeaturesNotOffered,
    /// The advertised `seg_max` reads zero although SEG_MAX is offered.
    SegMaxZero,
    /// A read-only disk does not advertise RO (the driver mounts it read-write and its writes are refused one by one).
    ReadOnlyNotAdvertised,
}

pub struct VirtioBlk {
    disk: FlatRam,
    read_only: bool,
    plant: BlkPlant,
    pub reads: u64,
    pub writes: u64,
    pub refused: u64,
    /// Flush requests served.
    pub flushes: u64,
}

impl VirtioBlk {
    /// A device over `disk` (its length is rounded DOWN to whole sectors for the advertised capacity).
    pub fn new(disk: FlatRam) -> VirtioBlk {
        VirtioBlk { disk, read_only: false, plant: BlkPlant::None, reads: 0, writes: 0, refused: 0, flushes: 0 }
    }

    pub fn read_only(mut self) -> VirtioBlk {
        self.read_only = true;
        self
    }

    pub fn with_plant(mut self, p: BlkPlant) -> VirtioBlk {
        self.plant = p;
        self
    }

    /// Capacity in sectors.
    pub fn capacity(&self) -> u64 {
        self.disk.len() / SECTOR
    }

    pub fn disk(&self) -> &FlatRam {
        &self.disk
    }

    pub fn disk_mut(&mut self) -> &mut FlatRam {
        &mut self.disk
    }

    /// Serve one request; returns `(status, bytes written into the guest including the status byte)`.
    fn serve(&mut self, chain: &crate::virtq::Chain, mem: &mut dyn GuestMemory) -> Result<(u8, u32), QueueError> {
        let rl = chain.readable_len();
        let wl = chain.writable_len();
        if rl < 16 || wl < 1 {
            return Err(QueueError::BadOrder);
        }
        let mut h = [0u8; 16];
        chain.read_at(mem, 0, &mut h)?;
        let ty = u32::from_le_bytes([h[0], h[1], h[2], h[3]]);
        let sector = u64::from_le_bytes([h[8], h[9], h[10], h[11], h[12], h[13], h[14], h[15]]);
        let (status, wrote) = self.request(chain, mem, ty, sector, rl - 16, wl - 1)?;
        chain.write_at(mem, wl - 1, &[status])?;
        Ok((status, wrote + 1))
    }

    /// `data_in` = bytes of device-readable data after the header, `data_out` = device-writable bytes before the status byte.
    fn request(&mut self, chain: &crate::virtq::Chain, mem: &mut dyn GuestMemory, ty: u32, sector: u64, data_in: u64, data_out: u64) -> Result<(u8, u32), QueueError> {
        let unchecked = self.plant == BlkPlant::NoRangeCheck;
        match ty {
            T_IN | T_OUT => {
                let writing = ty == T_OUT;
                let len = if writing { data_in } else { data_out };
                if (writing && data_out != 0) || (!writing && data_in != 0) || len % SECTOR != 0 {
                    self.refused += 1;
                    return Ok((S_IOERR, 0));
                }
                if writing && self.read_only && self.plant != BlkPlant::ReadOnlyIgnored {
                    self.refused += 1;
                    return Ok((S_IOERR, 0));
                }
                let start = sector.checked_mul(SECTOR);
                let end = start.and_then(|s| s.checked_add(len));
                let (Some(start), Some(end)) = (start, end) else {
                    self.refused += 1;
                    return Ok((S_IOERR, 0));
                };
                if end > self.disk.len() && !unchecked {
                    self.refused += 1;
                    return Ok((S_IOERR, 0));
                }
                let start = if ty == T_IN && self.plant == BlkPlant::ReadOffByOne { start + SECTOR } else { start };
                let mut done = 0u64;
                let mut buf = [0u8; 4096];
                while done < len {
                    let n = (len - done).min(4096) as usize;
                    let at = self.disk.base() + start + done;
                    if writing {
                        let got = chain.read_at(mem, 16 + done, &mut buf[..n])?;
                        if got != n {
                            return Err(QueueError::OutOfRange);
                        }
                        if self.plant != BlkPlant::WriteDropped && self.disk.write(at, &buf[..n]).is_err() {
                            self.refused += 1;
                            return Ok((S_IOERR, 0));
                        }
                    } else {
                        if self.disk.read(at, &mut buf[..n]).is_err() {
                            if unchecked {
                                // the planted defect: the failed access is swallowed and the request reported as served
                                done += n as u64;
                                continue;
                            }
                            self.refused += 1;
                            return Ok((S_IOERR, done as u32));
                        }
                        if chain.write_at(mem, done, &buf[..n])? != n {
                            return Err(QueueError::OutOfRange);
                        }
                    }
                    done += n as u64;
                }
                if writing {
                    self.writes += 1;
                    Ok((S_OK, 0))
                } else {
                    self.reads += 1;
                    Ok((S_OK, u32::try_from(len).map_err(|_| QueueError::LengthOverflow)?))
                }
            }
            T_FLUSH => {
                self.flushes += 1;
                Ok((S_OK, 0))
            }
            T_GET_ID => {
                let mut id = [0u8; 20];
                id[..DEVICE_SERIAL.len()].copy_from_slice(DEVICE_SERIAL);
                let n = data_out.min(20) as usize;
                chain.write_at(mem, 0, &id[..n])?;
                Ok((S_OK, n as u32))
            }
            _ => {
                self.refused += 1;
                Ok((S_UNSUPP, 0))
            }
        }
    }
}

impl VirtioBackend for VirtioBlk {
    fn device_id(&self) -> u32 {
        DEVICE_ID
    }
    fn pci_class(&self) -> u32 {
        0x01_80_00
    }
    fn features(&self) -> u32 {
        if self.plant == BlkPlant::FeaturesNotOffered {
            return 0;
        }
        F_SEG_MAX | F_FLUSH | if self.read_only && self.plant != BlkPlant::ReadOnlyNotAdvertised { F_RO } else { 0 }
    }
    fn queue_count(&self) -> usize {
        1
    }
    /// Configuration: `capacity` (u64, sectors) at offset 0, `size_max` (zero: not offered) at 8, `seg_max` at 12.
    fn config_read(&self, off: u32, size: u8) -> u32 {
        let mut cfg = [0u8; 16];
        cfg[0..8].copy_from_slice(&self.capacity().to_le_bytes());
        let seg = if self.plant == BlkPlant::SegMaxZero { 0 } else { SEG_MAX };
        cfg[12..16].copy_from_slice(&seg.to_le_bytes());
        let cap = cfg;
        let mut v = 0u32;
        for i in 0..u32::from(size.min(4)) {
            let b = off.checked_add(i).and_then(|o| cap.get(o as usize)).copied().unwrap_or(0);
            v |= u32::from(b) << (8 * i);
        }
        v
    }

    fn process(&mut self, q: usize, queue: &mut Queue, mem: &mut dyn GuestMemory) -> Result<bool, QueueError> {
        if q != 0 {
            return Ok(false);
        }
        let mut returned = false;
        while let Some(chain) = queue.pop(mem)? {
            let (_, wrote) = self.serve(&chain, mem)?;
            queue.push_used(mem, chain.head, wrote)?;
            returned = true;
        }
        Ok(returned)
    }
}

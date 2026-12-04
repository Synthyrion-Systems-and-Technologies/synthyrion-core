// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Split virtqueues (virtio 1.x spec section 2.7), read out of guest memory through [`GuestMemory`]. Written from the specification's layout tables (facts, not ported
//! source). EVERY value read from the rings is guest-controlled: a head past the queue size, a chain longer than the queue (a loop), a buffer outside guest memory, a
//! length that overflows, an INDIRECT descriptor the driver was never allowed to use or a malformed indirect table -- each is a named [`QueueError`], never a panic, and the device model then flags the device as needing
//! reset (spec 2.1.2 DEVICE_NEEDS_RESET) instead of acting on a half-read request.

use crate::mem::{GuestMemory, MemError};
use alloc::vec::Vec;

pub const DESC_F_NEXT: u16 = 1;
pub const DESC_F_WRITE: u16 = 2;
pub const DESC_F_INDIRECT: u16 = 4;

/// Largest queue size this transport offers (a power of two, spec 2.7: at most 32768).
pub const QUEUE_NUM_MAX: u16 = 256;

/// Why a queue operation was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueueError {
    /// `QueueNum` zero, above the maximum, or not a power of two.
    BadSize,
    /// A ring address is not aligned as the spec requires (desc 16, avail 2, used 4).
    Misaligned,
    /// A ring, a descriptor or a buffer lies (partly) outside guest memory, or its arithmetic overflowed.
    OutOfRange,
    /// `avail.idx` is further ahead of what we consumed than the queue is long.
    AvailOverrun,
    /// An avail ring entry names a descriptor index >= the queue size.
    BadHead,
    /// A `next` index >= the queue size.
    BadNext,
    /// The chain is longer than the queue: a loop.
    ChainLoop,
    /// An INDIRECT descriptor although the driver did not accept VIRTIO_F_INDIRECT_DESC.
    Indirect,
    /// A malformed indirect table (spec 2.7.5.3): INDIRECT together with NEXT, a length that is zero, not a multiple of 16 or longer than the queue, an INDIRECT entry inside the
    /// table, or a table entry whose `next` leaves the table.
    IndirectTable,
    /// The sum of the buffer lengths overflowed.
    LengthOverflow,
    /// Buffers in an order the device cannot accept (a device-readable buffer after a device-writable one).
    BadOrder,
    /// The queue is not ready.
    NotReady,
}

impl From<MemError> for QueueError {
    fn from(_: MemError) -> QueueError {
        QueueError::OutOfRange
    }
}

/// One buffer of a chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Buf {
    pub addr: u64,
    pub len: u32,
    /// Device-writable (the device may write it, the driver reads it back).
    pub write: bool,
}

/// A descriptor chain taken from the avail ring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chain {
    /// The head descriptor index, to be returned in the used ring.
    pub head: u16,
    pub bufs: Vec<Buf>,
}

impl Chain {
    /// Total bytes in the device-readable buffers.
    pub fn readable_len(&self) -> u64 {
        self.bufs.iter().filter(|b| !b.write).map(|b| u64::from(b.len)).sum()
    }
    /// Total bytes in the device-writable buffers.
    pub fn writable_len(&self) -> u64 {
        self.bufs.iter().filter(|b| b.write).map(|b| u64::from(b.len)).sum()
    }

    /// The `(guest address, length)` pieces covering bytes `[skip, skip + n)` of the concatenation of the readable (`write == false`) or writable buffers.
    /// Fewer than `n` bytes in total when the buffers end first.
    fn pieces(&self, write: bool, skip: u64, n: u64) -> Result<Vec<(u64, usize)>, QueueError> {
        let mut out = Vec::new();
        let mut pos: u64 = 0; // start of this buffer within the concatenation
        let mut want_from = skip;
        let mut left = n;
        for b in self.bufs.iter().filter(|b| b.write == write) {
            if left == 0 {
                break;
            }
            let len = u64::from(b.len);
            let end = pos.checked_add(len).ok_or(QueueError::LengthOverflow)?;
            if want_from < end {
                let off = want_from - pos;
                let take = core::cmp::min(len - off, left);
                out.push((b.addr.checked_add(off).ok_or(QueueError::OutOfRange)?, take as usize));
                want_from += take;
                left -= take;
            }
            pos = end;
        }
        Ok(out)
    }

    /// Copy up to `out.len()` bytes out of the readable buffers, starting at byte `skip` of their concatenation. Returns the bytes copied.
    pub fn read_at(&self, mem: &dyn GuestMemory, skip: u64, out: &mut [u8]) -> Result<usize, QueueError> {
        let mut done = 0usize;
        for (a, n) in self.pieces(false, skip, out.len() as u64)? {
            mem.read(a, &mut out[done..done + n])?;
            done += n;
        }
        Ok(done)
    }

    /// Copy `data` into the writable buffers, starting at byte `skip` of their concatenation. Returns the bytes written.
    pub fn write_at(&self, mem: &mut dyn GuestMemory, skip: u64, data: &[u8]) -> Result<usize, QueueError> {
        let mut done = 0usize;
        for (a, n) in self.pieces(true, skip, data.len() as u64)? {
            mem.write(a, &data[done..done + n])?;
            done += n;
        }
        Ok(done)
    }
}

/// A defect to plant so a named test can convict it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VirtqPlant {
    None,
    /// The chain-length limit is half the queue size: a legal chain that uses every descriptor is wrongly refused.
    ChainCapTooSmall,
    /// The loop check is removed: a looping chain is walked until a 65,536-step safety stop instead of being refused after `num` descriptors. [`Queue::walked`] shows it.
    NoLoopCheck,
    /// The buffer range is not checked against guest memory when the chain is read.
    NoBufferBounds,
    /// The head and next indices are not checked against the queue size.
    NoHeadCheck,
    /// An INDIRECT descriptor is accepted although the driver never negotiated the feature.
    IndirectNotNegotiated,
    /// The buffers named by an indirect table are not checked against guest memory.
    IndirectNoBounds,
    /// An INDIRECT entry inside an indirect table is taken as an ordinary buffer instead of refused.
    IndirectNested,
    /// The indirect table length is not checked (zero, not a multiple of 16, longer than the queue).
    IndirectLenUnchecked,
}

/// One split virtqueue as the device sees it.
#[derive(Clone, Debug)]
pub struct Queue {
    pub num: u16,
    pub ready: bool,
    pub desc: u64,
    pub avail: u64,
    pub used: u64,
    last_avail: u16,
    /// The device owns `used.idx`: it counts here and never trusts what the guest left in the ring memory.
    used_idx: u16,
    /// Descriptors read from the descriptor table so far (a counter for tests: a refused loop must stop after at most `num` of them).
    pub walked: u64,
    /// The driver accepted VIRTIO_F_INDIRECT_DESC (set by the transport before the queue is armed).
    pub indirect_ok: bool,
    /// The driver accepted VIRTIO_F_EVENT_IDX: `used_event` / `avail_event` are in use (set by the transport before the queue is armed).
    pub event_idx: bool,
    /// Indirect tables accepted and read so far (a counter for the Linux scene: the guest really used them).
    pub indirect_chains: u64,
    pub plant: VirtqPlant,
}

impl Default for Queue {
    fn default() -> Queue {
        Queue { num: QUEUE_NUM_MAX, ready: false, desc: 0, avail: 0, used: 0, last_avail: 0, used_idx: 0, walked: 0, indirect_ok: false, event_idx: false, indirect_chains: 0, plant: VirtqPlant::None }
    }
}

fn probe(mem: &dyn GuestMemory, addr: u64, len: u64) -> Result<(), QueueError> {
    if len == 0 {
        return Ok(());
    }
    let last = addr.checked_add(len - 1).ok_or(QueueError::OutOfRange)?;
    let mut b = [0u8; 1];
    mem.read(addr, &mut b)?;
    mem.read(last, &mut b)?;
    Ok(())
}

fn rd16(mem: &dyn GuestMemory, a: u64) -> Result<u16, QueueError> {
    let mut b = [0u8; 2];
    mem.read(a, &mut b)?;
    Ok(u16::from_le_bytes(b))
}

impl Queue {
    pub fn reset(&mut self) {
        let plant = self.plant;
        *self = Queue::default();
        self.plant = plant;
    }

    /// Validate the configuration the driver wrote and arm the queue (`QueueReady = 1`). Nothing is read from the rings yet.
    pub fn arm(&mut self, mem: &dyn GuestMemory) -> Result<(), QueueError> {
        if self.num == 0 || self.num > QUEUE_NUM_MAX || !self.num.is_power_of_two() {
            return Err(QueueError::BadSize);
        }
        if self.desc % 16 != 0 || self.avail % 2 != 0 || self.used % 4 != 0 {
            return Err(QueueError::Misaligned);
        }
        let n = u64::from(self.num);
        probe(mem, self.desc, 16 * n)?;
        probe(mem, self.avail, 6 + 2 * n)?;
        probe(mem, self.used, 6 + 8 * n)?;
        self.last_avail = 0;
        self.used_idx = 0;
        self.ready = true;
        Ok(())
    }

    /// Take the next chain from the avail ring, or `None` when the driver has offered nothing new. On an error the entry is NOT consumed.
    pub fn pop(&mut self, mem: &dyn GuestMemory) -> Result<Option<Chain>, QueueError> {
        if !self.ready {
            return Err(QueueError::NotReady);
        }
        let idx = rd16(mem, self.avail.checked_add(2).ok_or(QueueError::OutOfRange)?)?;
        if idx == self.last_avail {
            return Ok(None);
        }
        if idx.wrapping_sub(self.last_avail) > self.num {
            return Err(QueueError::AvailOverrun);
        }
        let slot = u64::from(self.last_avail % self.num);
        let head = rd16(mem, self.avail + 4 + 2 * slot)?;
        if head >= self.num && self.plant != VirtqPlant::NoHeadCheck {
            return Err(QueueError::BadHead);
        }
        let chain = self.walk(mem, head)?;
        self.last_avail = self.last_avail.wrapping_add(1);
        Ok(Some(chain))
    }

    fn walk(&mut self, mem: &dyn GuestMemory, head: u16) -> Result<Chain, QueueError> {
        let cap = match self.plant {
            VirtqPlant::ChainCapTooSmall => usize::from(self.num) / 2,
            VirtqPlant::NoLoopCheck => 1 << 16,
            _ => usize::from(self.num),
        };
        let mut bufs = Vec::new();
        let mut cur = head;
        let mut total: u64 = 0;
        let mut seen_write = false;
        loop {
            if bufs.len() >= cap {
                return Err(QueueError::ChainLoop);
            }
            if cur >= self.num && self.plant != VirtqPlant::NoHeadCheck {
                return Err(QueueError::BadNext);
            }
            let d = self.desc.checked_add(16 * u64::from(cur)).ok_or(QueueError::OutOfRange)?;
            let mut raw = [0u8; 16];
            mem.read(d, &mut raw)?;
            self.walked += 1;
            let addr = u64::from_le_bytes([raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7]]);
            let len = u32::from_le_bytes([raw[8], raw[9], raw[10], raw[11]]);
            let flags = u16::from_le_bytes([raw[12], raw[13]]);
            let next = u16::from_le_bytes([raw[14], raw[15]]);
            if flags & DESC_F_INDIRECT != 0 {
                if !self.indirect_ok && self.plant != VirtqPlant::IndirectNotNegotiated {
                    return Err(QueueError::Indirect);
                }
                // spec 2.7.5.3: an indirect descriptor names a table of descriptors and ends the chain (it cannot carry NEXT)
                if flags & DESC_F_NEXT != 0 {
                    return Err(QueueError::IndirectTable);
                }
                self.walk_table(mem, addr, len, &mut bufs, &mut total, &mut seen_write)?;
                break;
            }
            let write = flags & DESC_F_WRITE != 0;
            if !write && seen_write {
                return Err(QueueError::BadOrder);
            }
            seen_write |= write;
            total = total.checked_add(u64::from(len)).ok_or(QueueError::LengthOverflow)?;
            if self.plant != VirtqPlant::NoBufferBounds {
                probe(mem, addr, u64::from(len))?;
            }
            bufs.push(Buf { addr, len, write });
            if flags & DESC_F_NEXT == 0 {
                break;
            }
            cur = next;
        }
        let _ = total;
        Ok(Chain { head, bufs })
    }

    /// Read the indirect table at `addr` (`len` bytes, 16 per descriptor) into `bufs`. Every value in it is guest-controlled, like the main table: the length must be a
    /// non-zero multiple of 16 and at most one queue's worth of entries, the table lies inside guest memory, a `next` leaves the table only as an error, a chain longer than the
    /// table is a loop, and an INDIRECT entry inside a table is refused (no nesting).
    fn walk_table(&mut self, mem: &dyn GuestMemory, addr: u64, len: u32, bufs: &mut Vec<Buf>, total: &mut u64, seen_write: &mut bool) -> Result<(), QueueError> {
        let unchecked = self.plant == VirtqPlant::IndirectLenUnchecked;
        if !unchecked && (len == 0 || len % 16 != 0 || len / 16 > u32::from(self.num)) {
            return Err(QueueError::IndirectTable);
        }
        let count = (len / 16) as usize;
        if self.plant != VirtqPlant::IndirectNoBounds {
            probe(mem, addr, u64::from(len))?;
        }
        self.indirect_chains = self.indirect_chains.wrapping_add(1);
        let mut cur: u16 = 0;
        let mut steps = 0usize;
        loop {
            if usize::from(cur) >= count {
                return Err(QueueError::IndirectTable);
            }
            if steps >= count || steps >= usize::from(QUEUE_NUM_MAX) {
                return Err(QueueError::ChainLoop);
            }
            steps += 1;
            let d = addr.checked_add(16 * u64::from(cur)).ok_or(QueueError::OutOfRange)?;
            let mut raw = [0u8; 16];
            mem.read(d, &mut raw)?;
            self.walked += 1;
            let a = u64::from_le_bytes([raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7]]);
            let l = u32::from_le_bytes([raw[8], raw[9], raw[10], raw[11]]);
            let flags = u16::from_le_bytes([raw[12], raw[13]]);
            let next = u16::from_le_bytes([raw[14], raw[15]]);
            if flags & DESC_F_INDIRECT != 0 && self.plant != VirtqPlant::IndirectNested {
                return Err(QueueError::IndirectTable);
            }
            let write = flags & DESC_F_WRITE != 0;
            if !write && *seen_write {
                return Err(QueueError::BadOrder);
            }
            *seen_write |= write;
            *total = total.checked_add(u64::from(l)).ok_or(QueueError::LengthOverflow)?;
            probe(mem, a, u64::from(l))?;
            bufs.push(Buf { addr: a, len: l, write });
            if flags & DESC_F_NEXT == 0 {
                return Ok(());
            }
            cur = next;
        }
    }

    /// How many available entries the device has consumed so far (its own count, mod 2^16): the lost-interrupt hunt compares it with the driver's `avail.idx`.
    pub fn last_avail(&self) -> u16 {
        self.last_avail
    }

    /// How many used entries the device has returned so far (its own count, mod 2^16).
    pub fn used_idx(&self) -> u16 {
        self.used_idx
    }

    /// `VRING_USED_EVENT` (spec 2.7.7.2): the driver's "interrupt me when `used.idx` passes this" value, in the avail ring after its entries.
    pub fn used_event(&self, mem: &dyn GuestMemory) -> Result<u16, QueueError> {
        rd16(mem, self.avail.checked_add(4 + 2 * u64::from(self.num)).ok_or(QueueError::OutOfRange)?)
    }

    /// Whether the used entries added since `old_used` need an interrupt. Without EVENT_IDX every addition does; with it only when `used_event` was passed:
    /// `(new - event - 1) < (new - old)` in 16-bit arithmetic (spec 2.7.7.2).
    pub fn need_interrupt(&self, mem: &dyn GuestMemory, old_used: u16) -> bool {
        let new = self.used_idx;
        if new == old_used {
            return false;
        }
        if !self.event_idx {
            return true;
        }
        match self.used_event(mem) {
            Ok(ev) => new.wrapping_sub(ev).wrapping_sub(1) < new.wrapping_sub(old_used),
            Err(_) => true, // an unreadable event word never suppresses an interrupt
        }
    }

    /// `VRING_AVAIL_EVENT` (spec 2.7.7.1): tell the driver how far we have consumed, so it notifies only for buffers beyond that. Written in the used ring after its entries.
    pub fn publish_avail_event(&self, mem: &mut dyn GuestMemory) -> Result<(), QueueError> {
        if !self.event_idx {
            return Ok(());
        }
        let at = self.used.checked_add(4 + 8 * u64::from(self.num)).ok_or(QueueError::OutOfRange)?;
        mem.write(at, &self.last_avail.to_le_bytes())?;
        Ok(())
    }

    /// Return a chain to the driver: one used-ring element `{id, len}` and then `used.idx` + 1 (in that order, spec 2.7.8).
    pub fn push_used(&mut self, mem: &mut dyn GuestMemory, head: u16, written: u32) -> Result<(), QueueError> {
        if !self.ready {
            return Err(QueueError::NotReady);
        }
        let idx = self.used_idx;
        let slot = u64::from(idx % self.num);
        let e = self.used + 4 + 8 * slot;
        let mut el = [0u8; 8];
        el[0..4].copy_from_slice(&u32::from(head).to_le_bytes());
        el[4..8].copy_from_slice(&written.to_le_bytes());
        mem.write(e, &el)?;
        mem.write(self.used + 2, &idx.wrapping_add(1).to_le_bytes())?;
        self.used_idx = idx.wrapping_add(1);
        Ok(())
    }

    /// Whether the driver has offered something we have not taken (without consuming it).
    pub fn has_pending(&self, mem: &dyn GuestMemory) -> bool {
        self.ready && rd16(mem, self.avail + 2).is_ok_and(|i| i != self.last_avail)
    }
}

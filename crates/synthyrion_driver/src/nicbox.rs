// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The NIC-domain MAILBOX** (DOM-BCM5720, MICROKERNEL-REAL-1, 2026-10-19): the layout of the one shared window between the kernel (ring 0, which owns the network
//! stack for now) and a ring-3 NIC driver domain, and the pure decisions both ends make about it.
//!
//! Frames do not travel in 16-byte IPC messages: both parties hold ONE shared window (`synthyrion_driver::domain::SharedWin`), the kernel writes transmit slots and reads
//! receive slots, the domain does the opposite. Everything the kernel reads out of the window was written by a domain that may be buggy or hostile, so every value
//! it takes from here goes through a function in this file first:
//!
//! * a ring index is a free-running `u32` counter; [`pending`] says how many slots lie between the two counters and says `Corrupt` when the producer claims more
//!   slots than the ring holds (a lying or wrapped index), instead of letting the consumer walk off the ring;
//! * a received frame's length is [`rx_len_ok`]: at least an Ethernet header, at most the slot's data area and the maximum frame the NIC can deliver;
//! * the diagnostic text the domain publishes is bounded by [`diag_len`] and printable-only by [`diag_char`].
//!
//! Layout (byte offsets into the window; all fields little endian, naturally aligned; `K` = written by the kernel, `D` = written by the domain):
//!
//! | offset | size | field | writer |
//! |---|---|---|---|
//! | 0x000 | 8 | magic [`MAGIC`] | D (on every start) |
//! | 0x008 | 4 | state ([`STATE_BOOTING`] ..) | D |
//! | 0x00C | 4 | error code ([`ERR_NONE`] ..) | D |
//! | 0x010 | 8 | station MAC (6 bytes + 2 pad) | D |
//! | 0x018 | 4 | link: speed in Mb/s, bit 31 = full duplex | D |
//! | 0x01C | 4 | epoch: bumped by every start of the domain | D |
//! | 0x020 | 4 | request generation (a bring-up is requested by bumping it) | K |
//! | 0x024 | 4 | acknowledged generation | D |
//! | 0x028 | 4 | receive enable (0/1) | K |
//! | 0x02C | 4 | bring-up report ([`OFF_REPORT`]) | D |
//! | 0x030 | 8 | heartbeat (laps run) | D |
//! | 0x038 | 4 | transmit producer counter | K |
//! | 0x03C | 4 | transmit consumer counter | D |
//! | 0x040 | 4 | receive producer counter | D |
//! | 0x044 | 4 | receive consumer counter | K |
//! | 0x050 | 8 x 4 | statistics ([`STAT_TX_OK`] ..) | D |
//! | 0x0F8 | 4 | diagnostic text length | D |
//! | 0x100 | 512 | diagnostic text | D |
//! | 0x1000 | 16 x 0x800 | transmit slots | K (len, data) / D (status) |
//! | 0x9000 | 32 x 0x800 | receive slots | D |
//!
//! A slot is `len: u32`, `status: u32`, then up to [`SLOT_DATA`] bytes of frame.

/// `"BMCBOX01"` read as a little-endian u64.
pub const MAGIC: u64 = u64::from_le_bytes(*b"BMCBOX01");

pub const OFF_MAGIC: usize = 0x000;
pub const OFF_STATE: usize = 0x008;
pub const OFF_ERR: usize = 0x00C;
pub const OFF_MAC: usize = 0x010;
pub const OFF_LINK: usize = 0x018;
pub const OFF_EPOCH: usize = 0x01C;
pub const OFF_REQ: usize = 0x020;
pub const OFF_ACK: usize = 0x024;
pub const OFF_RXEN: usize = 0x028;
/// Bring-up report word (domain): `mps` in bits 0..16 (the PCIe max payload the driver used), `rx_posted` in bits 16..31, bit 31 = the MAC saw link up.
pub const OFF_REPORT: usize = 0x02C;
pub const OFF_BEAT: usize = 0x030;
pub const OFF_TX_PROD: usize = 0x038;
pub const OFF_TX_CONS: usize = 0x03C;
pub const OFF_RX_PROD: usize = 0x040;
pub const OFF_RX_CONS: usize = 0x044;
pub const OFF_STATS: usize = 0x050;
pub const OFF_DIAG_LEN: usize = 0x0F8;
pub const OFF_DIAG: usize = 0x100;
pub const DIAG_MAX: usize = 512;
pub const TX_BASE: usize = 0x1000;
pub const SLOT_BYTES: usize = 0x800;
pub const SLOT_HDR: usize = 8;
/// Frame bytes one slot can carry.
pub const SLOT_DATA: usize = SLOT_BYTES - SLOT_HDR;
pub const N_TX: usize = 16;
pub const N_RX: usize = 32;
pub const RX_BASE: usize = TX_BASE + N_TX * SLOT_BYTES;
/// Bytes the layout uses.
pub const USED_BYTES: usize = RX_BASE + N_RX * SLOT_BYTES;
/// Pages the window is allocated with (a little spare).
pub const WINDOW_PAGES: usize = 32;
pub const WINDOW_BYTES: usize = WINDOW_PAGES * 4096;

/// The largest frame the controller delivers (`synthyrion_bcm5720::driver::MAX_FRAME`) and the smallest valid Ethernet frame header.
pub const MAX_FRAME: usize = 1514;
pub const ETH_HDR: usize = 14;

pub const STATE_NONE: u32 = 0;
pub const STATE_BOOTING: u32 = 1;
pub const STATE_UP: u32 = 2;
pub const STATE_FAILED: u32 = 3;

pub const ERR_NONE: u32 = 0;
/// Bring-up failed (the domain's driver returned an error; the text is in the diagnostic area).
pub const ERR_BRING_UP: u32 = 1;
/// The domain was not granted what it needs (a BAR, an arena, the window, a PCI function).
pub const ERR_NO_GRANT: u32 = 2;

pub const SLOT_FREE: u32 = 0;
pub const SLOT_QUEUED: u32 = 1;
pub const SLOT_DONE_OK: u32 = 2;
pub const SLOT_DONE_ERR: u32 = 3;

pub const STAT_TX_OK: usize = 0;
pub const STAT_TX_ERR: usize = 1;
pub const STAT_RX_OK: usize = 2;
pub const STAT_RX_DROP: usize = 3;
pub const STAT_RX_FULL: usize = 4;
pub const STAT_BAD_TX: usize = 5;
pub const STAT_RESTARTS: usize = 6;
pub const STAT_SPARE: usize = 7;
pub const N_STATS: usize = 8;

/// The byte offset of transmit slot `i` (the counter, taken modulo the ring).
pub const fn tx_slot(counter: u32) -> usize {
    TX_BASE + (counter as usize % N_TX) * SLOT_BYTES
}

/// The byte offset of receive slot `i` (the counter, taken modulo the ring).
pub const fn rx_slot(counter: u32) -> usize {
    RX_BASE + (counter as usize % N_RX) * SLOT_BYTES
}

/// How many slots lie between a producer and a consumer counter of a ring of `n` slots.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pending {
    /// `0..=n` slots are waiting.
    Count(u32),
    /// The producer claims more than the ring can hold: the index is corrupt (or the consumer is behind by more than a lap). Nothing may be consumed on its word.
    Corrupt,
}

/// Slots waiting between free-running counters `prod` and `cons` of a ring of `n` slots (wrapping arithmetic: the counters are `u32`s that wrap).
pub const fn pending(prod: u32, cons: u32, n: usize) -> Pending {
    let d = prod.wrapping_sub(cons);
    if d as usize > n {
        Pending::Corrupt
    } else {
        Pending::Count(d)
    }
}

/// May the producer add one slot (the ring has room)?
pub const fn has_room(prod: u32, cons: u32, n: usize) -> bool {
    match pending(prod, cons, n) {
        Pending::Count(c) => (c as usize) < n,
        Pending::Corrupt => false,
    }
}

/// Is a received frame of `len` bytes, as the DOMAIN claims it, acceptable to the kernel?
pub const fn rx_len_ok(len: u32) -> bool {
    let l = len as usize;
    l >= ETH_HDR && l <= MAX_FRAME && l <= SLOT_DATA
}

/// Is a frame the kernel is about to queue for transmission of an acceptable length?
pub const fn tx_len_ok(len: usize) -> bool {
    len >= ETH_HDR && len <= MAX_FRAME && len <= SLOT_DATA
}

/// The diagnostic length the kernel will read, whatever the domain wrote.
pub const fn diag_len(claimed: u32) -> usize {
    if claimed as usize > DIAG_MAX {
        DIAG_MAX
    } else {
        claimed as usize
    }
}

/// The byte the kernel prints for a diagnostic byte the domain wrote: printable ASCII as it is, anything else as `?` (a domain must not be able to put a control
/// sequence on the kernel's console or in the report it sends to the storage server).
pub const fn diag_char(b: u8) -> u8 {
    if b >= 0x20 && b < 0x7F {
        b
    } else {
        b'?'
    }
}

/// Is `state` one the protocol defines?
pub const fn state_valid(state: u32) -> bool {
    state <= STATE_FAILED
}

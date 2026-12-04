// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A scripted MODERN (virtio 1.x) driver for the host tests, shared by the virtio-net tests and the modern console / block tests: the Linux-style bring-up (reset, ACKNOWLEDGE,
//! DRIVER, 64-bit feature negotiation, FEATURES_OK and its read-back, per-queue size / address / enable, DRIVER_OK) written against the common-configuration registers in BAR 0.
//! It speaks to the device ONLY through the VMM's port-I/O exit dispatch (see `super::Rig`). HOST strength.
#![allow(dead_code)]

use super::{Ring, Rig, QSIZE};
use synthyrion_vmhost::virtio_modern::NOTIFY_OFF;

// common-configuration registers (BAR 0 offsets)
pub const DFSEL: u16 = 0x00;
pub const DF: u16 = 0x04;
pub const GFSEL: u16 = 0x08;
pub const GF: u16 = 0x0C;
pub const NUMQ: u16 = 0x12;
pub const STATUS: u16 = 0x14;
pub const QSEL: u16 = 0x16;
pub const QSIZE_R: u16 = 0x18;
pub const QENABLE: u16 = 0x1C;
pub const QNOTIFY_OFF: u16 = 0x1E;
pub const QDESC: u16 = 0x20;
pub const QDRIVER: u16 = 0x28;
pub const QDEVICE: u16 = 0x30;

pub const ACK: u32 = 1;
pub const DRIVER: u32 = 2;
pub const DRIVER_OK: u32 = 4;
pub const FEATURES_OK: u32 = 8;

pub fn set_addr(r: &mut Rig, reg: u16, v: u64) {
    r.reg_out(reg, 4, v as u32);
    r.reg_out(reg + 4, 4, (v >> 32) as u32);
}

/// The Linux-style modern bring-up: reset, ACKNOWLEDGE, DRIVER, read the 64-bit features, accept `accept` (masked by the driver to what it understands), FEATURES_OK and read it back,
/// then size / address / enable each queue, then DRIVER_OK. Returns the rings and the final status readback.
pub fn bring_up(r: &mut Rig, accept: u64) -> (Vec<Ring>, u32) {
    r.reg_out(STATUS, 1, 0);
    r.reg_out(STATUS, 1, ACK);
    r.reg_out(STATUS, 1, ACK | DRIVER);
    r.reg_out(DFSEL, 4, 0);
    let lo = u64::from(r.reg_in(DF, 4));
    r.reg_out(DFSEL, 4, 1);
    let hi = u64::from(r.reg_in(DF, 4));
    let offered = hi << 32 | lo;
    let take = offered & accept;
    r.reg_out(GFSEL, 4, 0);
    r.reg_out(GF, 4, take as u32);
    r.reg_out(GFSEL, 4, 1);
    r.reg_out(GF, 4, (take >> 32) as u32);
    r.reg_out(STATUS, 1, ACK | DRIVER | FEATURES_OK);
    let after = r.reg_in(STATUS, 1);
    let mut rings = Vec::new();
    if after & FEATURES_OK != 0 {
        let nq = r.reg_in(NUMQ, 2);
        for q in 0..nq {
            r.reg_out(QSEL, 2, q);
            assert_eq!(r.reg_in(QSIZE_R, 2), QSIZE as u32);
            assert_eq!(r.reg_in(QNOTIFY_OFF, 2), q, "queue_notify_off is the queue's index");
            let ring = r.alloc_ring();
            r.reg_out(QSIZE_R, 2, QSIZE as u32);
            set_addr(r, QDESC, ring.desc);
            set_addr(r, QDRIVER, ring.avail);
            set_addr(r, QDEVICE, ring.used);
            r.reg_out(QENABLE, 2, 1);
            rings.push(ring);
        }
        r.reg_out(STATUS, 1, ACK | DRIVER | FEATURES_OK | DRIVER_OK);
    }
    (rings, after)
}

/// The ring features the transport offers for every device (spec 6): INDIRECT_DESC (bit 28) and EVENT_IDX (bit 29), as the low 32 bits of the 64-bit feature word.
pub const RING_FEATURES: u32 = 1 << 28 | 1 << 29;
/// Every offered feature EXCEPT EVENT_IDX: a plain driver that leaves notification suppression off, so the interrupt-after-every-return tests stay meaningful.
pub const ALL: u64 = u64::MAX & !(1 << 29);
/// Every offered feature, EVENT_IDX included.
pub const ALL_RING: u64 = u64::MAX;

pub fn notify(r: &mut Rig, q: u32) {
    r.reg_out(NOTIFY_OFF as u16 + 4 * q as u16, 2, q);
}


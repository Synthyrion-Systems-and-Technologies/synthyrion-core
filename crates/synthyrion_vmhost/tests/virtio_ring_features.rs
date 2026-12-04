// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a (b3) HOST tests: the two ring features the modern transport offers every device -- VIRTIO_F_INDIRECT_DESC (spec 2.7.5.3, a descriptor that names a table of
//! descriptors) and VIRTIO_F_EVENT_IDX (spec 2.7.7, `used_event` suppresses interrupts, `avail_event` tells the driver how far the device has consumed) -- driven by the
//! scripted modern driver (`common::modern`) against the console and the block device. HOST strength; the Linux-uses-them run is separate VM evidence.
//! EVERY value in an indirect table is guest-controlled and refused by name (see `bad_indirect_tables_are_refused_by_name`). Every property has a PLANT that the same
//! assertion must convict: see `plants_convict`.

mod common;

use synthyrion_vmhost::mem::{FlatRam, GuestMemory};
use synthyrion_vmhost::virtio_blk::{VirtioBlk, S_OK, T_IN};
use synthyrion_vmhost::virtio_console::VirtioConsole;
use synthyrion_vmhost::virtio_modern::{ModernPlant, VirtioPciModern, F_EVENT_IDX, F_INDIRECT_DESC, ISR_OFF};
use synthyrion_vmhost::virtio_pci::{ISR_QUEUE, STATUS_NEEDS_RESET};
use synthyrion_vmhost::virtq::{QueueError, VirtqPlant};
use common::modern::*;
use common::{Ring, Rig, Shared, QSIZE, RAM_LEN};
use std::cell::RefCell;
use std::rc::Rc;

type Con = Shared<VirtioPciModern<VirtioConsole>>;

const BUF: u64 = 0x2000;
const IND: u64 = 0x6000;
const NEXT: u16 = 1;
const WRITE: u16 = 2;
const INDIRECT: u16 = 4;
const NO_INDIRECT: u64 = ALL_RING & !F_INDIRECT_DESC;

fn con_with(dev: VirtioPciModern<VirtioConsole>) -> (Rig, Con) {
    let (ident, caps) = dev.ident(10);
    let dev = Rc::new(RefCell::new(dev));
    (Rig::new_with_caps(ident, caps, Box::new(dev.clone())), dev)
}

fn con() -> (Rig, Con) {
    con_with(VirtioPciModern::new(VirtioConsole::new()))
}

/// Write an indirect table of `entries` (addr, len, flags, next) at `at`.
fn table(r: &mut Rig, at: u64, entries: &[(u64, u32, u16, u16)]) {
    for (i, (addr, len, flags, next)) in entries.iter().enumerate() {
        let mut d = [0u8; 16];
        d[0..8].copy_from_slice(&addr.to_le_bytes());
        d[8..12].copy_from_slice(&len.to_le_bytes());
        d[12..14].copy_from_slice(&flags.to_le_bytes());
        d[14..16].copy_from_slice(&next.to_le_bytes());
        r.ram.write(at + 16 * i as u64, &d).unwrap();
    }
}

/// Publish descriptor 0 as an indirect head naming the table at `at` of `tlen` bytes, with `flags`, and notify queue `q`.
fn send_indirect(r: &mut Rig, ring: &mut Ring, q: u32, at: u64, tlen: u32, flags: u16) {
    ring.set_desc(&mut r.ram, 0, at, tlen, flags, 0);
    ring.publish(&mut r.ram, 0);
    notify(r, q);
}

fn status(r: &mut Rig) -> u8 {
    r.reg_in(STATUS, 1) as u8
}

fn set_used_event(r: &mut Rig, ring: &Ring, v: u16) {
    r.ram.write(ring.avail + 4 + 2 * QSIZE, &v.to_le_bytes()).unwrap();
}

fn avail_event(r: &Rig, ring: &Ring) -> u16 {
    let mut b = [0u8; 2];
    r.ram.read(ring.used + 4 + 8 * QSIZE, &mut b).unwrap();
    u16::from_le_bytes(b)
}

fn isr(r: &mut Rig) -> u32 {
    r.reg_in(ISR_OFF as u16, 1)
}

// ---- INDIRECT ----

#[test]
fn the_ring_features_are_on_offer_and_a_driver_may_take_them_or_leave_them() {
    let (mut r, _d) = con();
    r.reg_out(DFSEL, 4, 0);
    let offered = r.reg_in(DF, 4);
    assert_ne!(offered & (F_INDIRECT_DESC as u32), 0, "INDIRECT_DESC is offered");
    assert_ne!(offered & (F_EVENT_IDX as u32), 0, "EVENT_IDX is offered");
    let (_q, after) = bring_up(&mut r, NO_INDIRECT);
    assert_ne!(after & FEATURES_OK, 0, "a driver that leaves INDIRECT_DESC out is still accepted");
}

#[test]
fn an_indirect_table_is_read_as_one_chain() {
    let (mut r, dev) = con();
    let (mut q, _) = bring_up(&mut r, ALL);
    r.ram.write(BUF, b"Hello, ").unwrap();
    r.ram.write(BUF + 0x100, b"SYNT\n").unwrap();
    table(&mut r, IND, &[(BUF, 7, NEXT, 1), (BUF + 0x100, 5, 0, 0)]);
    send_indirect(&mut r, &mut q[1], 1, IND, 32, INDIRECT);
    assert_eq!(dev.borrow_mut().backend_mut().take_output(), b"Hello, SYNT\n");
    assert_eq!(q[1].used_idx(&r.ram), 1);
    assert_eq!(q[1].used_elem(&r.ram, 0), (0, 0));
    assert_eq!(dev.borrow().queue(1).unwrap().walked, 3, "the head and the two table entries were read, nothing else");
    assert_eq!(dev.borrow().queue_errors, 0);
    assert_eq!(dev.borrow().queue(1).unwrap().indirect_chains, 1, "one indirect table was read");
    assert_eq!(dev.borrow().indirect_chains, 1, "and counted over the device's life");
    // the reserved WRITE flag on the indirect head itself is ignored (spec 2.7.5.3.1): the same kind of chain is read, not refused
    r.ram.write(BUF, b"B").unwrap();
    r.ram.write(BUF + 0x100, b"A").unwrap();
    table(&mut r, IND, &[(BUF, 1, NEXT, 1), (BUF + 0x100, 1, 0, 0)]);
    send_indirect(&mut r, &mut q[1], 1, IND, 32, INDIRECT | WRITE);
    assert_eq!(dev.borrow_mut().backend_mut().take_output(), b"BA");
    assert_eq!(dev.borrow().queue_errors, 0, "the reserved WRITE flag on the head does not make it an error");
    // the guest resets the device at shutdown: the per-queue counter goes, the lifetime evidence stays
    r.reg_out(STATUS, 1, 0);
    assert_eq!(dev.borrow().queue(1).unwrap().indirect_chains, 0);
    assert_eq!((dev.borrow().indirect_chains, dev.borrow().ever_indirect_ok), (2, true), "a reset must not erase the evidence that the guest used indirect tables");
}

#[test]
fn a_block_request_can_be_one_indirect_table() {
    let mut disk = FlatRam::new(0, 64 * 512);
    for s in 0..64u64 {
        disk.write(s * 512, &[s as u8; 512]).unwrap();
    }
    let dev = VirtioPciModern::new(VirtioBlk::new(disk));
    let (ident, caps) = dev.ident(11);
    let dev = Rc::new(RefCell::new(dev));
    let mut r = Rig::new_with_caps(ident, caps, Box::new(dev.clone()));
    let (mut q, _) = bring_up(&mut r, ALL);
    let (hdr, data, stat) = (0x2000u64, 0x3000u64, 0x2F00u64);
    let mut h = [0u8; 16];
    h[0..4].copy_from_slice(&T_IN.to_le_bytes());
    h[8..16].copy_from_slice(&9u64.to_le_bytes());
    r.ram.write(hdr, &h).unwrap();
    r.ram.write(stat, &[0xEE]).unwrap();
    table(&mut r, IND, &[(hdr, 16, NEXT, 1), (data, 512, NEXT | WRITE, 2), (stat, 1, WRITE, 0)]);
    send_indirect(&mut r, &mut q[0], 0, IND, 48, INDIRECT);
    let mut st = [0u8; 1];
    r.ram.read(stat, &mut st).unwrap();
    assert_eq!(st[0], S_OK);
    let mut d = vec![0u8; 512];
    r.ram.read(data, &mut d).unwrap();
    assert_eq!(d, vec![9u8; 512]);
    assert_eq!(q[0].used_elem(&r.ram, 0).1, 513);
}

/// One malformed indirect submission on the console transmit queue: it must be refused by NAME with DEVICE_NEEDS_RESET, nothing transmitted, nothing returned.
fn refuse(accept: u64, why: QueueError, build: impl FnOnce(&mut Rig, &mut Ring)) {
    let (mut r, dev) = con();
    let (mut q, _) = bring_up(&mut r, accept);
    r.ram.write(BUF, b"leak").unwrap();
    build(&mut r, &mut q[1]);
    assert_ne!(status(&mut r) & STATUS_NEEDS_RESET, 0, "{why:?}: not flagged");
    assert_eq!(dev.borrow().last_error, Some(why), "{why:?}: wrong error");
    assert!(dev.borrow().backend().output().is_empty(), "{why:?}: acted on a bad chain");
    assert_eq!(q[1].used_idx(&r.ram), 0, "{why:?}: returned a bad chain");
}

#[test]
fn bad_indirect_tables_are_refused_by_name() {
    // the driver never accepted INDIRECT_DESC
    refuse(NO_INDIRECT, QueueError::Indirect, |r, q| {
        table(r, IND, &[(BUF, 4, 0, 0)]);
        send_indirect(r, q, 1, IND, 16, INDIRECT);
    });
    // INDIRECT together with NEXT (spec 2.7.5.3.1)
    refuse(ALL, QueueError::IndirectTable, |r, q| {
        table(r, IND, &[(BUF, 4, 0, 0)]);
        send_indirect(r, q, 1, IND, 16, INDIRECT | NEXT);
    });
    // a length of zero, not a multiple of 16, longer than the queue
    for tlen in [0u32, 24, 16 * 257] {
        refuse(ALL, QueueError::IndirectTable, |r, q| {
            table(r, IND, &[(BUF, 4, 0, 0)]);
            send_indirect(r, q, 1, IND, tlen, INDIRECT);
        });
    }
    // an INDIRECT entry inside the table (no nesting)
    refuse(ALL, QueueError::IndirectTable, |r, q| {
        table(r, IND, &[(BUF, 16, INDIRECT, 0)]);
        send_indirect(r, q, 1, IND, 16, INDIRECT);
    });
    // a `next` that leaves the table
    refuse(ALL, QueueError::IndirectTable, |r, q| {
        table(r, IND, &[(BUF, 4, NEXT, 5)]);
        send_indirect(r, q, 1, IND, 16, INDIRECT);
    });
    // a loop inside the table
    refuse(ALL, QueueError::ChainLoop, |r, q| {
        table(r, IND, &[(BUF, 4, NEXT, 0)]);
        send_indirect(r, q, 1, IND, 16, INDIRECT);
    });
    // the table itself lies partly outside guest memory (its first entry is readable)
    refuse(ALL, QueueError::OutOfRange, |r, q| {
        let at = RAM_LEN as u64 - 16;
        table(r, at, &[(BUF, 4, 0, 0)]);
        send_indirect(r, q, 1, at, 32, INDIRECT);
    });
    // a buffer named by the table lies outside guest memory
    refuse(ALL, QueueError::OutOfRange, |r, q| {
        table(r, IND, &[(0x7000_0000, 16, 0, 0)]);
        send_indirect(r, q, 1, IND, 16, INDIRECT);
    });
    // a device-readable buffer after a device-writable one
    refuse(ALL, QueueError::BadOrder, |r, q| {
        table(r, IND, &[(BUF, 4, WRITE | NEXT, 1), (BUF, 4, 0, 0)]);
        send_indirect(r, q, 1, IND, 32, INDIRECT);
    });
}

// ---- EVENT_IDX ----

#[test]
fn used_event_suppresses_the_interrupt_and_avail_event_tells_the_driver_how_far_the_device_has_consumed() {
    let (mut r, dev) = con();
    let (mut q, _) = bring_up(&mut r, ALL_RING);
    r.ram.write(BUF, b"x").unwrap();
    // the driver asks to be interrupted only when used.idx passes 1: the first return (0 -> 1) is silent
    set_used_event(&mut r, &q[1], 1);
    q[1].offer(&mut r.ram, &[(BUF, 1, false)]);
    notify(&mut r, 1);
    assert_eq!(q[1].used_idx(&r.ram), 1, "the buffer is returned");
    assert_eq!(isr(&mut r), 0, "but no interrupt: used_event was not passed");
    assert_eq!(avail_event(&r, &q[1]), 1, "avail_event says one buffer was consumed");
    assert_eq!(dev.borrow().interrupts_suppressed, 1, "and the withheld interrupt is counted");
    // the second return (1 -> 2) passes used_event = 1: interrupt
    q[1].offer(&mut r.ram, &[(BUF, 1, false)]);
    notify(&mut r, 1);
    assert_eq!(isr(&mut r), u32::from(ISR_QUEUE), "used_event passed: interrupt");
    assert_eq!(avail_event(&r, &q[1]), 2);
    // a later return with used_event far ahead is silent again
    set_used_event(&mut r, &q[1], 100);
    q[1].offer(&mut r.ram, &[(BUF, 1, false)]);
    notify(&mut r, 1);
    assert_eq!(isr(&mut r), 0);
    assert_eq!(dev.borrow().backend().output().len(), 3, "suppressed interrupts never lose data");
}

#[test]
fn without_event_idx_every_return_interrupts_and_avail_event_is_left_alone() {
    let (mut r, _d) = con();
    let (mut q, _) = bring_up(&mut r, ALL); // EVENT_IDX not accepted
    r.ram.write(BUF, b"x").unwrap();
    set_used_event(&mut r, &q[1], 100); // ignored: the feature is off
    q[1].offer(&mut r.ram, &[(BUF, 1, false)]);
    notify(&mut r, 1);
    assert_eq!(isr(&mut r), u32::from(ISR_QUEUE), "without EVENT_IDX every return interrupts");
    assert_eq!(avail_event(&r, &q[1]), 0, "and the device does not write avail_event");
}

// ---- plants ----

/// A console transmit of the bytes "x" with EVENT_IDX on and `used_event` = 100 (so an honest device stays silent): returns the ISR and the avail_event.
fn event_run(dev: VirtioPciModern<VirtioConsole>) -> (u32, u16) {
    let (mut r, _d) = con_with(dev);
    let (mut q, _) = bring_up(&mut r, ALL_RING);
    r.ram.write(BUF, b"x").unwrap();
    set_used_event(&mut r, &q[1], 100);
    q[1].offer(&mut r.ram, &[(BUF, 1, false)]);
    notify(&mut r, 1);
    let ev = avail_event(&r, &q[1]);
    (isr(&mut r), ev)
}

/// Run the indirect submission `build` on a console carrying the queue plant `p` (None = honest) and report whether the console transmitted the bytes "leak".
fn accepted(p: VirtqPlant, accept: u64, build: impl FnOnce(&mut Rig, &mut Ring)) -> bool {
    let (mut r, dev) = con_with(VirtioPciModern::new(VirtioConsole::new()).with_queue_plant(p));
    let (mut q, _) = bring_up(&mut r, accept);
    r.ram.write(BUF, b"leak").unwrap();
    build(&mut r, &mut q[1]);
    let out = dev.borrow().backend().output().to_vec();
    out == b"leak"
}

#[test]
fn plants_convict() {
    // honest baseline of the event run: silent, avail_event = 1
    assert_eq!(event_run(VirtioPciModern::new(VirtioConsole::new())), (0, 1));
    // neither ring feature is offered at all
    let (mut r, _d) = con_with(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::RingFeaturesNotOffered));
    r.reg_out(DFSEL, 4, 0);
    assert_eq!(r.reg_in(DF, 4) & RING_FEATURES, 0, "RingFeaturesNotOffered must withdraw INDIRECT_DESC and EVENT_IDX from the offer");
    // EVENT_IDX negotiated but used_event ignored: the return interrupts although the driver asked for silence
    let (isr_v, _) = event_run(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::EventIdxIgnored));
    assert_ne!(isr_v, 0, "EventIdxIgnored must interrupt despite used_event");
    // avail_event never written
    let (_, ev) = event_run(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::AvailEventNotWritten));
    assert_ne!(ev, 1, "AvailEventNotWritten must leave avail_event stale");

    // an indirect head is taken although the driver never negotiated the feature
    assert!(
        accepted(VirtqPlant::IndirectNotNegotiated, NO_INDIRECT, |r, q| {
            table(r, IND, &[(BUF, 4, 0, 0)]);
            send_indirect(r, q, 1, IND, 16, INDIRECT);
        }),
        "IndirectNotNegotiated must accept an indirect head nobody negotiated"
    );
    // a table that runs past guest memory is read without the bounds check (its first entry is readable and ends the chain)
    assert!(
        accepted(VirtqPlant::IndirectNoBounds, ALL, |r, q| {
            let at = RAM_LEN as u64 - 16;
            table(r, at, &[(BUF, 4, 0, 0)]);
            send_indirect(r, q, 1, at, 32, INDIRECT);
        }),
        "IndirectNoBounds must accept a table that runs past guest memory"
    );
    // an INDIRECT entry inside a table is taken as an ordinary buffer
    assert!(
        accepted(VirtqPlant::IndirectNested, ALL, |r, q| {
            table(r, IND, &[(BUF, 4, INDIRECT, 0)]);
            send_indirect(r, q, 1, IND, 16, INDIRECT);
        }),
        "IndirectNested must accept a nested indirect entry"
    );
    // a table length that is not a multiple of 16 is accepted
    assert!(
        accepted(VirtqPlant::IndirectLenUnchecked, ALL, |r, q| {
            table(r, IND, &[(BUF, 4, 0, 0)]);
            send_indirect(r, q, 1, IND, 24, INDIRECT);
        }),
        "IndirectLenUnchecked must accept a length that is not a multiple of 16"
    );
    // and the honest device refuses each of those (the same submissions, no plant)
    assert!(!accepted(VirtqPlant::None, NO_INDIRECT, |r, q| {
        table(r, IND, &[(BUF, 4, 0, 0)]);
        send_indirect(r, q, 1, IND, 16, INDIRECT);
    }));
    assert!(!accepted(VirtqPlant::None, ALL, |r, q| {
        table(r, IND, &[(BUF, 4, 0, 0)]);
        send_indirect(r, q, 1, IND, 24, INDIRECT);
    }));
}

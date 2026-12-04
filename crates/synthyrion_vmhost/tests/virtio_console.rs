// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U5 evidence (HOST tests): the legacy virtio-pci transport and the virtio console, driven by a scripted driver THROUGH the VMM's port-I/O exits and the PCI host
//! (see `common`). HOST strength. Malformed rings are guest-controlled input: each must be refused (DEVICE_NEEDS_RESET), never panic, and never be acted on partway.
//! Every property has a PLANT that the same assertion must convict: see `plants_convict`.

mod common;

use synthyrion_vmhost::mem::GuestMemory;
use synthyrion_vmhost::virtio_console::{ConsolePlant, VirtioConsole, TX_CAP};
use synthyrion_vmhost::virtio_pci::{VirtioPci, VirtioPlant, ISR_CONFIG, ISR_QUEUE, STATUS_NEEDS_RESET};
use synthyrion_vmhost::virtq::{Queue, QueueError, VirtqPlant};
use common::{Ring, Rig, Shared, QSIZE};
use std::cell::RefCell;
use std::rc::Rc;

type Dev = Shared<VirtioPci<VirtioConsole>>;

fn rig_with(dev: VirtioPci<VirtioConsole>) -> (Rig, Dev) {
    let ident = dev.ident(10, 0);
    let dev = Rc::new(RefCell::new(dev));
    (Rig::new(ident, Box::new(dev.clone())), dev)
}

fn rig() -> (Rig, Dev) {
    rig_with(VirtioPci::new(VirtioConsole::new()))
}

const BUF: u64 = 0x2000;
const TX_NOTIFY: u32 = 1;

fn send(r: &mut Rig, tx: &mut Ring, bufs: &[(u64, u32, bool)]) -> u16 {
    let h = tx.offer(&mut r.ram, bufs);
    r.reg_out(16, 2, TX_NOTIFY);
    h
}

#[test]
fn the_device_identifies_itself_and_negotiates_no_features() {
    let (mut r, dev) = rig();
    assert_eq!(r.cfg_read(0), 0x1003_1AF4); // the transitional id of a console
    assert_eq!(r.cfg_read(8) >> 8, 0x078000);
    assert_eq!(r.cfg_read(0x2C), 0x0003_1AF4); // subsystem id = virtio device type 3
    assert_eq!(r.cfg_read(0x10), u32::from(common::BAR) | 1);
    r.reg_out(18, 1, 0);
    r.reg_out(18, 1, 3);
    assert_eq!(r.reg_in(0, 4), 0);
    r.reg_out(4, 4, 0xFFFF_FFFF); // the driver claims features that were never offered
    assert_eq!(r.reg_in(4, 4), 0);
    assert_eq!(dev.borrow().rejected_feature_writes, 1);
    // queue sizes: both queues exist, a third does not
    r.reg_out(14, 2, 1);
    assert_eq!(r.reg_in(12, 2), 256);
    r.reg_out(14, 2, 2);
    assert_eq!(r.reg_in(12, 2), 0);
}

#[test]
fn transmit_reaches_the_host_and_the_buffer_returns_with_an_interrupt_status() {
    let (mut r, dev) = rig();
    let mut q = r.bring_up(2, 0);
    r.ram.write(BUF, b"Hello, ").unwrap();
    r.ram.write(BUF + 0x100, b"SYNT\n").unwrap();
    let head = send(&mut r, &mut q[1], &[(BUF, 7, false), (BUF + 0x100, 5, false)]);
    assert_eq!(dev.borrow_mut().backend_mut().take_output(), b"Hello, SYNT\n");
    assert_eq!(q[1].used_idx(&r.ram), 1);
    assert_eq!(q[1].used_elem(&r.ram, 0), (u32::from(head), 0));
    assert_eq!(r.reg_in(19, 1), u32::from(ISR_QUEUE)); // read clears
    assert_eq!(r.reg_in(19, 1), 0);
    // many sends wrap the used index
    for i in 0..600u32 {
        r.ram.write(BUF, &[b'a' + (i % 26) as u8]).unwrap();
        // reuse descriptor 0/1 by resetting the driver's free pointer
        q[1].next_desc = 0;
        send(&mut r, &mut q[1], &[(BUF, 1, false)]);
    }
    assert_eq!(dev.borrow().backend().output().len(), 600);
    assert_eq!(q[1].used_idx(&r.ram), 601);
}

#[test]
fn receive_fills_the_buffers_the_driver_posted_and_waits_when_there_are_none() {
    let (mut r, dev) = rig();
    let mut q = r.bring_up(2, 0);
    dev.borrow_mut().backend_mut().push_input(b"typed input");
    // no buffer posted: the input stays queued, nothing breaks
    r.reg_out(16, 2, 0);
    assert_eq!(q[0].used_idx(&r.ram), 0);
    // post a 4-byte and a 100-byte buffer chain: 11 bytes arrive split across them
    let head = q[0].offer(&mut r.ram, &[(0x3000, 4, true), (0x3100, 100, true)]);
    r.reg_out(16, 2, 0);
    let mut b = [0u8; 4];
    r.ram.read(0x3000, &mut b).unwrap();
    assert_eq!(&b, b"type");
    let mut b = [0u8; 7];
    r.ram.read(0x3100, &mut b).unwrap();
    assert_eq!(&b, b"d input");
    assert_eq!(q[0].used_elem(&r.ram, 0), (u32::from(head), 11));
    // later input needs a new buffer; it is delivered without any notify (the next exit services it)
    dev.borrow_mut().backend_mut().push_input(b"more");
    q[0].next_desc = 10;
    q[0].offer(&mut r.ram, &[(0x3200, 16, true)]);
    r.reg_in(18, 1); // any exit
    assert_eq!(q[0].used_idx(&r.ram), 2);
    assert_eq!(q[0].used_elem(&r.ram, 1).1, 4);
}

#[test]
fn a_huge_transmit_chain_is_read_in_pieces_and_capped() {
    let (mut r, dev) = rig();
    let mut q = r.bring_up(2, 0);
    let len = 0x20_0000u32; // 2 MiB inside the 4 MiB guest RAM
    assert!(u64::from(len) > TX_CAP);
    send(&mut r, &mut q[1], &[(0x20_0000, len, false)]);
    assert_eq!(dev.borrow().backend().output().len() as u64, TX_CAP);
    assert_eq!(dev.borrow().backend().tx_truncated, 1);
    assert_eq!(q[1].used_idx(&r.ram), 1, "the chain is still returned");
    assert_eq!(dev.borrow().status() & STATUS_NEEDS_RESET, 0);
}

fn needs_reset(r: &mut Rig, dev: &Dev) -> bool {
    let s = r.reg_in(18, 1) as u8;
    assert_eq!(s & STATUS_NEEDS_RESET != 0, dev.borrow().status() & STATUS_NEEDS_RESET != 0);
    s & STATUS_NEEDS_RESET != 0
}

/// Offer one malformed transmit chain built by `build` and check it is refused: NEEDS_RESET, the config-change ISR bit, no output, nothing returned.
fn refuse(build: impl FnOnce(&mut Rig, &mut Ring), why: QueueError) {
    let (mut r, dev) = rig();
    let mut q = r.bring_up(2, 0);
    r.ram.write(BUF, b"leak").unwrap();
    build(&mut r, &mut q[1]);
    r.reg_out(16, 2, TX_NOTIFY);
    assert!(needs_reset(&mut r, &dev), "{why:?}: not flagged");
    assert_eq!(dev.borrow().last_error, Some(why));
    assert_eq!(r.reg_in(19, 1) & u32::from(ISR_CONFIG), u32::from(ISR_CONFIG));
    assert!(dev.borrow().backend().output().is_empty(), "{why:?}: acted on a bad chain");
    assert_eq!(q[1].used_idx(&r.ram), 0, "{why:?}: returned a bad chain");
    // the other queue is still alive after the device is reset
    r.reg_out(18, 1, 0);
    assert!(!needs_reset(&mut r, &dev));
    let mut q = r.bring_up(2, 0);
    send(&mut r, &mut q[1], &[(BUF, 4, false)]);
    assert_eq!(dev.borrow().backend().output(), b"leak");
}

#[test]
fn malformed_chains_are_refused_not_panicked_on() {
    // head past the queue size
    refuse(|r, q| q.publish(&mut r.ram, 5000), QueueError::BadHead);
    // a next index past the queue size
    refuse(|r, q| { q.set_desc(&mut r.ram, 0, BUF, 4, 1, 4000); q.publish(&mut r.ram, 0); }, QueueError::BadNext);
    // a two-descriptor loop
    refuse(
        |r, q| {
            q.set_desc(&mut r.ram, 0, BUF, 4, 1, 1);
            q.set_desc(&mut r.ram, 1, BUF, 4, 1, 0);
            q.publish(&mut r.ram, 0);
        },
        QueueError::ChainLoop,
    );
    // a buffer that starts outside guest memory
    refuse(|r, q| { q.offer(&mut r.ram, &[(BUF, 4, false), (0x7000_0000, 16, false)]); }, QueueError::OutOfRange);
    // a buffer whose end overflows the address space
    refuse(|r, q| { q.offer(&mut r.ram, &[(BUF, 4, false), (u64::MAX - 3, 100, false)]); }, QueueError::OutOfRange);
    // a wild buffer behind a huge valid one the device would never read that far into: still refused up front
    refuse(|r, q| { q.offer(&mut r.ram, &[(0x20_0000, 0x20_0000, false), (0x7000_0000, 16, false)]); }, QueueError::OutOfRange);
    // an INDIRECT descriptor (not offered)
    refuse(|r, q| { q.set_desc(&mut r.ram, 0, BUF, 4, 4, 0); q.publish(&mut r.ram, 0); }, QueueError::Indirect);
    // a device-readable buffer after a device-writable one
    refuse(|r, q| { q.offer(&mut r.ram, &[(BUF, 4, true), (BUF, 4, false)]); }, QueueError::BadOrder);
    // avail.idx far ahead of what was consumed (a driver bug or an attack)
    refuse(|r, q| { r.ram.write(q.avail + 2, &60000u16.to_le_bytes()).unwrap(); }, QueueError::AvailOverrun);
}

/// A two-descriptor loop, offered on the transmit queue; returns how many descriptors the device read before it refused.
fn loop_walk(plant: Option<VirtqPlant>) -> (u64, Option<QueueError>) {
    let (mut r, dev) = match plant {
        Some(p) => rig_with(VirtioPci::new(VirtioConsole::new()).with_queue_plant(p)),
        None => rig(),
    };
    let mut q = r.bring_up(2, 0);
    q[1].set_desc(&mut r.ram, 0, BUF, 4, 1, 1);
    q[1].set_desc(&mut r.ram, 1, BUF, 4, 1, 0);
    q[1].publish(&mut r.ram, 0);
    r.reg_out(16, 2, TX_NOTIFY);
    let d = dev.borrow();
    (d.queue(1).map_or(0, |q| q.walked), d.last_error)
}

#[test]
fn a_looping_chain_is_refused_after_at_most_one_queue_of_descriptors() {
    let (walked, why) = loop_walk(None);
    assert_eq!(why, Some(QueueError::ChainLoop));
    assert!(walked <= QSIZE, "the device read {walked} descriptors of a 2-descriptor loop before refusing it");
}

#[test]
fn a_ring_outside_guest_memory_or_misaligned_is_refused_at_arming() {
    let (mut r, dev) = rig();
    r.reg_out(18, 1, 0);
    r.reg_out(18, 1, 7);
    r.reg_out(14, 2, 1);
    r.reg_out(8, 4, 0x0FFF_FFFF); // PFN far past the 4 MiB of RAM
    assert!(needs_reset(&mut r, &dev));
    assert_eq!(dev.borrow().last_error, Some(QueueError::OutOfRange));
    // a notify of a queue that was never armed, and of a queue index that does not exist, are ignored
    r.reg_out(18, 1, 0);
    r.reg_out(18, 1, 7);
    r.reg_out(16, 2, 1);
    r.reg_out(16, 2, 9);
    assert!(!needs_reset(&mut r, &dev));
}

#[test]
fn a_chain_using_every_descriptor_is_legal() {
    let (mut r, dev) = rig();
    let mut q = r.bring_up(2, 0);
    let bufs: Vec<(u64, u32, bool)> = (0..QSIZE).map(|_| (BUF, 1, false)).collect();
    r.ram.write(BUF, b"z").unwrap();
    send(&mut r, &mut q[1], &bufs);
    assert_eq!(dev.borrow().backend().output().len(), 256);
    assert!(!needs_reset(&mut r, &dev));
}

#[test]
fn the_used_index_is_the_devices_own_not_the_guests() {
    let (mut r, _dev) = rig();
    let mut q = r.bring_up(2, 0);
    send(&mut r, &mut q[1], &[(BUF, 1, false)]);
    r.ram.write(q[1].used + 2, &9999u16.to_le_bytes()).unwrap(); // the guest scribbles on used.idx
    q[1].next_desc = 1;
    send(&mut r, &mut q[1], &[(BUF, 1, false)]);
    assert_eq!(q[1].used_idx(&r.ram), 2);
}

#[test]
fn plants_convict() {
    // errors ignored: the same malformed chain no longer flags the device
    let (mut r, dev) = rig_with(VirtioPci::new(VirtioConsole::new()).with_plant(VirtioPlant::ErrorsIgnored));
    let mut q = r.bring_up(2, 0);
    q[1].publish(&mut r.ram, 5000);
    r.reg_out(16, 2, TX_NOTIFY);
    assert_eq!(r.reg_in(18, 1) as u8 & STATUS_NEEDS_RESET, 0, "ErrorsIgnored must hide the failure");
    assert_eq!(dev.borrow().queue_errors, 1);

    // ISR not cleared by a read
    let (mut r, _d) = rig_with(VirtioPci::new(VirtioConsole::new()).with_plant(VirtioPlant::IsrNoClear));
    let mut q = r.bring_up(2, 0);
    r.ram.write(BUF, b"x").unwrap();
    send(&mut r, &mut q[1], &[(BUF, 1, false)]);
    assert_eq!(r.reg_in(19, 1), 1);
    assert_ne!(r.reg_in(19, 1), 0, "IsrNoClear must leave the status set");

    // features stored unmasked
    let (mut r, _d) = rig_with(VirtioPci::new(VirtioConsole::new()).with_plant(VirtioPlant::FeaturesUnmasked));
    r.reg_out(4, 4, 0xFFFF_FFFF);
    assert_ne!(r.reg_in(4, 4), 0, "FeaturesUnmasked must accept a feature never offered");

    // transmit dropped
    let (mut r, dev) = rig_with(VirtioPci::new(VirtioConsole::new().with_plant(ConsolePlant::TxDropped)));
    let mut q = r.bring_up(2, 0);
    r.ram.write(BUF, b"x").unwrap();
    send(&mut r, &mut q[1], &[(BUF, 1, false)]);
    assert!(dev.borrow().backend().output().is_empty(), "TxDropped must lose the bytes");

    // receive length zero
    let (mut r, dev) = rig_with(VirtioPci::new(VirtioConsole::new().with_plant(ConsolePlant::RxLengthZero)));
    let mut q = r.bring_up(2, 0);
    dev.borrow_mut().backend_mut().push_input(b"abc");
    q[0].offer(&mut r.ram, &[(0x3000, 8, true)]);
    r.reg_out(16, 2, 0);
    assert_eq!(q[0].used_elem(&r.ram, 0).1, 0, "RxLengthZero must misreport the length");

    // chain cap too small: the legal 256-descriptor chain is wrongly refused
    let (mut r, dev) = rig_with(VirtioPci::new(VirtioConsole::new()).with_queue_plant(VirtqPlant::ChainCapTooSmall));
    let mut q = r.bring_up(2, 0);
    let bufs: Vec<(u64, u32, bool)> = (0..QSIZE).map(|_| (BUF, 1, false)).collect();
    send(&mut r, &mut q[1], &bufs);
    assert!(needs_reset(&mut r, &dev), "ChainCapTooSmall must refuse a legal chain");

    // loop check removed: the same loop is walked far past the queue size before the safety stop
    let (walked, why) = loop_walk(Some(VirtqPlant::NoLoopCheck));
    assert_eq!(why, Some(QueueError::ChainLoop), "the safety stop still ends it");
    assert!(walked > QSIZE, "NoLoopCheck must be seen walking past the queue size, walked {walked}");

    // head index unchecked: the bad head is "served" from whatever memory follows the ring
    let (mut r, dev) = rig_with(VirtioPci::new(VirtioConsole::new()).with_queue_plant(VirtqPlant::NoHeadCheck));
    let mut q = r.bring_up(2, 0);
    q[1].publish(&mut r.ram, 300);
    r.reg_out(16, 2, TX_NOTIFY);
    assert_eq!(q[1].used_idx(&r.ram), 1, "NoHeadCheck must return a chain that never existed");
    assert!(!needs_reset(&mut r, &dev));

    // buffer bounds unchecked at chain-read time: a bad buffer the device never touches (past the transmit cap) is accepted and the chain acted on
    let (mut r, dev) = rig_with(VirtioPci::new(VirtioConsole::new()).with_queue_plant(VirtqPlant::NoBufferBounds));
    let mut q = r.bring_up(2, 0);
    send(&mut r, &mut q[1], &[(0x20_0000, 0x20_0000, false), (0x7000_0000, 16, false)]);
    assert!(!dev.borrow().backend().output().is_empty(), "NoBufferBounds must act on a chain with a wild buffer");
    assert!(!needs_reset(&mut r, &dev));
}

#[test]
fn the_queue_unit_refuses_directly() {
    // not ready, bad sizes
    let ram = synthyrion_vmhost::mem::FlatRam::new(0, 0x10_0000);
    let mut q = Queue::default();
    assert_eq!(q.pop(&ram), Err(QueueError::NotReady));
    q.num = 0;
    assert_eq!(q.arm(&ram), Err(QueueError::BadSize));
    q.num = 100;
    assert_eq!(q.arm(&ram), Err(QueueError::BadSize));
    q.num = 512;
    assert_eq!(q.arm(&ram), Err(QueueError::BadSize));
    q.num = 256;
    q.desc = 8;
    assert_eq!(q.arm(&ram), Err(QueueError::Misaligned));
}

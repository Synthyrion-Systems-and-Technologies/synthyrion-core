// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a (b2) HOST tests: the virtio CONSOLE and the virtio BLOCK device behind the MODERN (virtio 1.x) PCI transport, driven by the scripted modern driver in `common::modern`
//! through the VMM's port-I/O exits and the PCI host. The same device code that the legacy tests drive (`virtio_console.rs`, `virtio_blk.rs`) now sits behind
//! `VirtioPciModern`: identity (0x1040 + type, revision 1, capability list), the 64-bit feature offer (VERSION_1 and nothing else), the FEATURES_OK handshake, per-queue
//! addresses, notify offsets, ISR and the device-specific configuration at its modern offset. HOST strength; the Linux-uses-them run is separate VM evidence.
//! Every property has a PLANT that the same assertion must convict: see `plants_convict`.

mod common;

use synthyrion_vmhost::mem::{FlatRam, GuestMemory};
use synthyrion_vmhost::virtio_blk::{BlkPlant, VirtioBlk, F_FLUSH, F_SEG_MAX, SEG_MAX, S_IOERR, S_OK, T_IN, T_OUT};
use synthyrion_vmhost::virtio_console::{ConsolePlant, VirtioConsole};
use synthyrion_vmhost::virtio_modern::{ModernPlant, VirtioPciModern, DEVICE_OFF, F_VERSION_1, ISR_OFF};
use synthyrion_vmhost::virtio_pci::{ISR_CONFIG, ISR_QUEUE, STATUS_NEEDS_RESET};
use common::modern::*;
use common::{Ring, Rig, Shared};
use std::cell::RefCell;
use std::rc::Rc;

type Con = Shared<VirtioPciModern<VirtioConsole>>;
type Blk = Shared<VirtioPciModern<VirtioBlk>>;

const BUF: u64 = 0x2000;

fn con_rig_with(dev: VirtioPciModern<VirtioConsole>) -> (Rig, Con) {
    let (ident, caps) = dev.ident(10);
    let dev = Rc::new(RefCell::new(dev));
    (Rig::new_with_caps(ident, caps, Box::new(dev.clone())), dev)
}

fn con_rig() -> (Rig, Con) {
    con_rig_with(VirtioPciModern::new(VirtioConsole::new()))
}

const SECTORS: u64 = 64;
const HDR: u64 = 0x2000;
const DATA: u64 = 0x3000;
const STAT: u64 = 0x2F00;

fn blk_rig_with(dev: VirtioPciModern<VirtioBlk>) -> (Rig, Blk) {
    let (ident, caps) = dev.ident(11);
    let dev = Rc::new(RefCell::new(dev));
    (Rig::new_with_caps(ident, caps, Box::new(dev.clone())), dev)
}

fn disk() -> FlatRam {
    let mut d = FlatRam::new(0, (SECTORS * 512) as usize);
    for s in 0..SECTORS {
        d.write(s * 512, &[s as u8; 512]).unwrap(); // sector s is filled with the byte s
    }
    d
}

fn blk_rig() -> (Rig, Blk) {
    blk_rig_with(VirtioPciModern::new(VirtioBlk::new(disk())))
}

fn header(r: &mut Rig, ty: u32, sector: u64) {
    let mut h = [0u8; 16];
    h[0..4].copy_from_slice(&ty.to_le_bytes());
    h[8..16].copy_from_slice(&sector.to_le_bytes());
    r.ram.write(HDR, &h).unwrap();
    r.ram.write(STAT, &[0xEE]).unwrap();
}

fn status_byte(r: &Rig) -> u8 {
    let mut b = [0u8; 1];
    r.ram.read(STAT, &mut b).unwrap();
    b[0]
}

fn blk_read(r: &mut Rig, q: &mut Ring, sector: u64, n: u32) -> u8 {
    header(r, T_IN, sector);
    r.ram.write(DATA, &vec![0xAA; (n * 512) as usize]).unwrap();
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (DATA, n * 512, true), (STAT, 1, true)]);
    notify(r, 0);
    status_byte(r)
}

fn blk_write(r: &mut Rig, q: &mut Ring, sector: u64, data: &[u8]) -> u8 {
    header(r, T_OUT, sector);
    r.ram.write(DATA, data).unwrap();
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (DATA, data.len() as u32, false), (STAT, 1, true)]);
    notify(r, 0);
    status_byte(r)
}

fn data_at(r: &Rig, n: usize) -> Vec<u8> {
    let mut b = vec![0u8; n];
    r.ram.read(DATA, &mut b).unwrap();
    b
}

fn disk_sector(dev: &Blk, s: u64) -> Vec<u8> {
    let mut b = vec![0u8; 512];
    dev.borrow().backend().disk().read(s * 512, &mut b).unwrap();
    b
}

fn needs_reset(r: &mut Rig) -> bool {
    r.reg_in(STATUS, 1) as u8 & STATUS_NEEDS_RESET != 0
}

// ---- identity and negotiation (both devices) ----

#[test]
fn the_console_is_a_modern_device_offering_version_1_and_the_ring_features() {
    let (mut r, _d) = con_rig();
    assert_eq!(r.cfg_read(0), 0x1043_1AF4, "modern id 0x1040 + 3, not the transitional 0x1003");
    assert_eq!(r.cfg_read(8) >> 8, 0x078000);
    assert_eq!(r.cfg_read(8) & 0xFF, 1, "revision 1: a modern device");
    assert_eq!(r.cfg_read(0x2C), 0x0003_1AF4);
    // the offer is VERSION_1 and the two ring features (INDIRECT_DESC, EVENT_IDX), nothing device-specific
    r.reg_out(DFSEL, 4, 0);
    assert_eq!(r.reg_in(DF, 4), RING_FEATURES);
    r.reg_out(DFSEL, 4, 1);
    assert_eq!(r.reg_in(DF, 4), (F_VERSION_1 >> 32) as u32);
    // a driver that does not accept VERSION_1 is refused at FEATURES_OK
    let (_q, after) = bring_up(&mut r, 0);
    assert_eq!(after & FEATURES_OK, 0, "FEATURES_OK must not stick without VERSION_1");
    // one that accepts it gets both queues, and a third does not exist
    let (mut r, _d) = con_rig();
    let (q, after) = bring_up(&mut r, ALL);
    assert_ne!(after & FEATURES_OK, 0);
    assert_eq!(q.len(), 2);
    r.reg_out(QSEL, 2, 2);
    assert_eq!(r.reg_in(QSIZE_R, 2), 0, "a missing queue reads size zero");
}

#[test]
fn the_block_device_is_a_modern_device_with_its_capacity_in_the_device_config() {
    let (mut r, _d) = blk_rig();
    assert_eq!(r.cfg_read(0), 0x1042_1AF4, "modern id 0x1040 + 2");
    assert_eq!(r.cfg_read(8) >> 8, 0x018000);
    assert_eq!(r.cfg_read(8) & 0xFF, 1);
    assert_eq!(r.cfg_read(0x2C), 0x0002_1AF4);
    let cap = DEVICE_OFF as u16;
    assert_eq!(r.reg_in(cap, 4), SECTORS as u32, "capacity low, at the modern device-config offset");
    assert_eq!(r.reg_in(cap + 4, 4), 0, "capacity high");
    r.reg_out(DFSEL, 4, 0);
    assert_eq!(r.reg_in(DF, 4), RING_FEATURES | F_SEG_MAX | F_FLUSH, "the ring features and the block device's own SEG_MAX and FLUSH");
    assert_eq!(r.reg_in(cap + 12, 4), SEG_MAX, "seg_max in the device config");
    r.reg_out(DFSEL, 4, 1);
    assert_eq!(r.reg_in(DF, 4), (F_VERSION_1 >> 32) as u32);
    let (_q, after) = bring_up(&mut r, 0);
    assert_eq!(after & FEATURES_OK, 0);
}

// ---- console ----

#[test]
fn console_transmit_reaches_the_host_and_the_buffer_returns_with_an_interrupt_status() {
    let (mut r, dev) = con_rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    r.ram.write(BUF, b"Hello, ").unwrap();
    r.ram.write(BUF + 0x100, b"SYNT\n").unwrap();
    let head = q[1].offer(&mut r.ram, &[(BUF, 7, false), (BUF + 0x100, 5, false)]);
    notify(&mut r, 1);
    assert_eq!(dev.borrow_mut().backend_mut().take_output(), b"Hello, SYNT\n");
    assert_eq!(q[1].used_idx(&r.ram), 1);
    assert_eq!(q[1].used_elem(&r.ram, 0), (u32::from(head), 0));
    assert_eq!(r.reg_in(ISR_OFF as u16, 1), u32::from(ISR_QUEUE), "the ISR carries the queue bit");
    assert_eq!(r.reg_in(ISR_OFF as u16, 1), 0, "and a read clears it");
}

#[test]
fn console_receive_fills_the_buffers_the_driver_posted_and_waits_when_there_are_none() {
    let (mut r, dev) = con_rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    dev.borrow_mut().backend_mut().push_input(b"typed input");
    notify(&mut r, 0);
    assert_eq!(q[0].used_idx(&r.ram), 0, "no buffer posted: the input stays queued");
    let head = q[0].offer(&mut r.ram, &[(0x3000, 4, true), (0x3100, 100, true)]);
    notify(&mut r, 0);
    let mut b = [0u8; 4];
    r.ram.read(0x3000, &mut b).unwrap();
    assert_eq!(&b, b"type");
    let mut b = [0u8; 7];
    r.ram.read(0x3100, &mut b).unwrap();
    assert_eq!(&b, b"d input");
    assert_eq!(q[0].used_elem(&r.ram, 0), (u32::from(head), 11));
}

#[test]
fn a_console_chain_that_loops_is_refused_with_needs_reset_and_nothing_is_done() {
    let (mut r, dev) = con_rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    r.ram.write(BUF, b"leak").unwrap();
    q[1].set_desc(&mut r.ram, 0, BUF, 4, 1, 0); // descriptor 0 chains to itself
    q[1].publish(&mut r.ram, 0);
    notify(&mut r, 1);
    assert!(needs_reset(&mut r), "a looping chain must flag DEVICE_NEEDS_RESET");
    assert_eq!(r.reg_in(ISR_OFF as u16, 1) & u32::from(ISR_CONFIG), u32::from(ISR_CONFIG));
    assert!(dev.borrow().backend().output().is_empty(), "nothing is transmitted from a bad chain");
    assert_eq!(q[1].used_idx(&r.ram), 0);
    // a reset recovers the device
    r.reg_out(STATUS, 1, 0);
    assert!(!needs_reset(&mut r));
}

// ---- block ----

#[test]
fn block_reads_and_writes_go_through_the_modern_queue() {
    let (mut r, dev) = blk_rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    let q = &mut q[0];
    assert_eq!(blk_read(&mut r, q, 5, 1), S_OK);
    assert_eq!(data_at(&r, 512), vec![5u8; 512]);
    assert_eq!(q.used_elem(&r.ram, 0).1, 513, "512 data bytes plus the status byte");
    let pat: Vec<u8> = (0..1024u32).map(|i| (i * 7) as u8).collect();
    assert_eq!(blk_write(&mut r, q, 20, &pat), S_OK);
    assert_eq!(disk_sector(&dev, 20), pat[..512]);
    assert_eq!(disk_sector(&dev, 21), pat[512..]);
    assert_eq!(disk_sector(&dev, 22), vec![22u8; 512], "no neighbour touched");
    assert_eq!(blk_read(&mut r, q, 20, 2), S_OK);
    assert_eq!(data_at(&r, 1024), pat);
    assert_eq!(r.reg_in(ISR_OFF as u16, 1) & u32::from(ISR_QUEUE), u32::from(ISR_QUEUE));
}

#[test]
fn block_out_of_range_is_refused_in_the_status_byte_and_a_chain_that_is_no_request_is_a_queue_error() {
    let (mut r, dev) = blk_rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    assert_eq!(blk_read(&mut r, &mut q[0], SECTORS - 1, 2), S_IOERR, "a read that straddles the end is refused");
    assert_eq!(dev.borrow().backend().reads, 0, "and nothing was read");
    assert_eq!(blk_read(&mut r, &mut q[0], SECTORS, 1), S_IOERR);
    assert!(!needs_reset(&mut r), "a driver-caused request error is the status byte, not a queue error");
    // a chain shaped like no request
    header(&mut r, T_IN, 1);
    q[0].next_desc = 0;
    q[0].offer(&mut r.ram, &[(HDR, 16, false)]); // no status byte
    notify(&mut r, 0);
    assert!(needs_reset(&mut r), "a chain with no status byte must flag DEVICE_NEEDS_RESET");
}

// ---- plants ----

#[test]
fn plants_convict() {
    // FEATURES_OK sticks without VERSION_1, on the console and on the block device
    let (mut r, _d) = con_rig_with(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::FeaturesOkWithoutVersion1));
    let (_q, after) = bring_up(&mut r, 0);
    assert_ne!(after & FEATURES_OK, 0, "FeaturesOkWithoutVersion1 must let a v0-only driver through (console)");
    let (mut r, _d) = blk_rig_with(VirtioPciModern::new(VirtioBlk::new(disk())).with_plant(ModernPlant::FeaturesOkWithoutVersion1));
    let (_q, after) = bring_up(&mut r, 0);
    assert_ne!(after & FEATURES_OK, 0, "FeaturesOkWithoutVersion1 must let a v0-only driver through (block)");

    // the ISR is not cleared by a read (console transmit)
    let (mut r, _d) = con_rig_with(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::IsrNoClear));
    let (mut q, _) = bring_up(&mut r, ALL);
    r.ram.write(BUF, b"x").unwrap();
    q[1].offer(&mut r.ram, &[(BUF, 1, false)]);
    notify(&mut r, 1);
    assert_eq!(r.reg_in(ISR_OFF as u16, 1), u32::from(ISR_QUEUE));
    assert_ne!(r.reg_in(ISR_OFF as u16, 1), 0, "IsrNoClear must leave the status set");

    // queue_select ignored: the console's queue 1 address lands on queue 0
    let (mut r, _d) = con_rig_with(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::QueueSelectIgnored));
    r.reg_out(QSEL, 2, 0);
    set_addr(&mut r, QDESC, 0x1000);
    r.reg_out(QSEL, 2, 1);
    assert_eq!(r.reg_in(QDESC, 4), 0x1000, "QueueSelectIgnored must show queue 0's registers for queue 1");

    // the console loses what the guest transmits
    let (mut r, d) = con_rig_with(VirtioPciModern::new(VirtioConsole::new().with_plant(ConsolePlant::TxDropped)));
    let (mut q, _) = bring_up(&mut r, ALL);
    r.ram.write(BUF, b"lost").unwrap();
    q[1].offer(&mut r.ram, &[(BUF, 4, false)]);
    notify(&mut r, 1);
    assert!(d.borrow().backend().output().is_empty(), "TxDropped must lose the guest's output (the transmit test sees 12 bytes)");

    // the disk acknowledges a write and does not store it
    let (mut r, d) = blk_rig_with(VirtioPciModern::new(VirtioBlk::new(FlatRam::new(0, 4096)).with_plant(BlkPlant::WriteDropped)));
    let (mut q, _) = bring_up(&mut r, ALL);
    assert_eq!(blk_write(&mut r, &mut q[0], 1, &[9u8; 512]), S_OK);
    assert_eq!(disk_sector(&d, 1), vec![0u8; 512], "WriteDropped must lose the data");

    // no range check: the straddling read is not refused
    let (mut r, _d) = blk_rig_with(VirtioPciModern::new(VirtioBlk::new(disk()).with_plant(BlkPlant::NoRangeCheck)));
    let (mut q, _) = bring_up(&mut r, ALL);
    assert_ne!(blk_read(&mut r, &mut q[0], SECTORS - 1, 2), S_IOERR, "NoRangeCheck must stop refusing a straddling read");
}

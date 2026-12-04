// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U6 evidence (HOST tests): the virtio block device over a `FlatRam` disk image, driven by the scripted legacy driver through the PCI host and port-I/O exits
//! (see `common`). HOST strength; the Linux-mounts-it run is separate VM evidence. Driver-caused request errors are answered in the status byte with the disk untouched;
//! a chain shaped like no request is a queue error. Every property has a PLANT that the same assertion must convict: see `plants_convict`.

mod common;

use synthyrion_vmhost::mem::{FlatRam, GuestMemory};
use synthyrion_vmhost::virtio_blk::{BlkPlant, VirtioBlk, F_FLUSH, F_RO, F_SEG_MAX, SEG_MAX, S_IOERR, S_OK, S_UNSUPP, T_FLUSH, T_GET_ID, T_IN, T_OUT};
use synthyrion_vmhost::virtio_pci::{VirtioPci, STATUS_NEEDS_RESET};
use common::{Ring, Rig, Shared};
use std::cell::RefCell;
use std::rc::Rc;

type Dev = Shared<VirtioPci<VirtioBlk>>;

const SECTORS: u64 = 64;
const HDR: u64 = 0x2000;
const DATA: u64 = 0x3000;
const STAT: u64 = 0x2F00;

fn rig_with(blk: VirtioBlk) -> (Rig, Dev, Ring) {
    let dev = VirtioPci::new(blk);
    let ident = dev.ident(11, 16);
    let dev = Rc::new(RefCell::new(dev));
    let mut r = Rig::new(ident, Box::new(dev.clone()));
    let q = r.bring_up(1, 0).remove(0);
    (r, dev, q)
}

fn rig() -> (Rig, Dev, Ring) {
    let mut disk = FlatRam::new(0, (SECTORS * 512) as usize);
    for s in 0..SECTORS {
        disk.write(s * 512, &[s as u8; 512]).unwrap(); // sector s is filled with the byte s
    }
    rig_with(VirtioBlk::new(disk))
}

fn header(r: &mut Rig, ty: u32, sector: u64) {
    let mut h = [0u8; 16];
    h[0..4].copy_from_slice(&ty.to_le_bytes());
    h[8..16].copy_from_slice(&sector.to_le_bytes());
    r.ram.write(HDR, &h).unwrap();
    r.ram.write(STAT, &[0xEE]).unwrap();
}

fn status(r: &Rig) -> u8 {
    let mut b = [0u8; 1];
    r.ram.read(STAT, &mut b).unwrap();
    b[0]
}

/// Read `n` sectors at `sector` into DATA; returns the status byte.
fn read(r: &mut Rig, q: &mut Ring, sector: u64, n: u32) -> u8 {
    header(r, T_IN, sector);
    r.ram.write(DATA, &vec![0xAA; (n * 512) as usize]).unwrap();
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (DATA, n * 512, true), (STAT, 1, true)]);
    r.reg_out(16, 2, 0);
    status(r)
}

fn write(r: &mut Rig, q: &mut Ring, sector: u64, data: &[u8]) -> u8 {
    header(r, T_OUT, sector);
    r.ram.write(DATA, data).unwrap();
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (DATA, data.len() as u32, false), (STAT, 1, true)]);
    r.reg_out(16, 2, 0);
    status(r)
}

fn data(r: &Rig, n: usize) -> Vec<u8> {
    let mut b = vec![0u8; n];
    r.ram.read(DATA, &mut b).unwrap();
    b
}

fn disk_sector(dev: &Dev, s: u64) -> Vec<u8> {
    let mut b = vec![0u8; 512];
    dev.borrow().backend().disk().read(s * 512, &mut b).unwrap();
    b
}

#[test]
fn identity_and_capacity_in_the_config_space() {
    let (mut r, _dev, _q) = rig();
    assert_eq!(r.cfg_read(0), 0x1001_1AF4); // the transitional id of a block device
    assert_eq!(r.cfg_read(8) >> 8, 0x018000);
    assert_eq!(r.cfg_read(0x2C), 0x0002_1AF4); // virtio type 2
    assert_eq!(r.reg_in(20, 4), SECTORS as u32); // capacity low
    assert_eq!(r.reg_in(24, 4), 0); // capacity high
    assert_eq!(r.reg_in(20, 2), SECTORS as u32);
    assert_eq!(r.reg_in(28, 4), 0, "past the capacity field: zero");
}

#[test]
fn flush_seg_max_and_ro_are_offered_and_the_flush_is_counted() {
    let (mut r, dev, mut q) = rig();
    // the offer: SEG_MAX and FLUSH (a writable disk does not offer RO); legacy register 0 holds the offered features, config `seg_max` is at config offset 12 (register 32)
    assert_eq!(r.reg_in(0, 4), F_SEG_MAX | F_FLUSH);
    assert_eq!(r.reg_in(32, 4), SEG_MAX, "seg_max");
    assert_eq!(r.reg_in(28, 4), 0, "size_max is not offered: zero");
    let ro = VirtioBlk::new(FlatRam::new(0, 4096)).read_only();
    assert_eq!(synthyrion_vmhost::virtio_pci::VirtioBackend::features(&ro), F_SEG_MAX | F_FLUSH | F_RO, "a read-only disk advertises RO");
    // a flush request is answered OK and counted
    header(&mut r, T_FLUSH, 0);
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (STAT, 1, true)]);
    r.reg_out(16, 2, 0);
    assert_eq!(status(&r), S_OK);
    assert_eq!(dev.borrow().backend().flushes, 1);
}

#[test]
fn reads_return_the_sectors_and_report_the_length() {
    let (mut r, _dev, mut q) = rig();
    assert_eq!(read(&mut r, &mut q, 5, 1), S_OK);
    assert_eq!(data(&r, 512), vec![5u8; 512]);
    assert_eq!(q.used_elem(&r.ram, 0).1, 513);
    assert_eq!(read(&mut r, &mut q, 10, 3), S_OK);
    let d = data(&r, 1536);
    assert_eq!(&d[..512], &[10u8; 512][..]);
    assert_eq!(&d[1024..], &[12u8; 512][..]);
    assert_eq!(read(&mut r, &mut q, SECTORS - 1, 1), S_OK, "the last sector is readable");
    assert_eq!(data(&r, 512), vec![63u8; 512]);
    // the data buffer may be split across descriptors
    header(&mut r, T_IN, 7);
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (DATA, 100, true), (DATA + 0x1000, 412, true), (STAT, 1, true)]);
    r.reg_out(16, 2, 0);
    assert_eq!(status(&r), S_OK);
    let mut a = vec![0u8; 412];
    r.ram.read(DATA + 0x1000, &mut a).unwrap();
    assert_eq!(a, vec![7u8; 412]);
}

#[test]
fn writes_reach_the_disk_and_read_back() {
    let (mut r, dev, mut q) = rig();
    let pat: Vec<u8> = (0..1024u32).map(|i| (i * 7) as u8).collect();
    assert_eq!(write(&mut r, &mut q, 20, &pat), S_OK);
    assert_eq!(disk_sector(&dev, 20), pat[..512]);
    assert_eq!(disk_sector(&dev, 21), pat[512..]);
    assert_eq!(disk_sector(&dev, 22), vec![22u8; 512], "no neighbour touched");
    assert_eq!(disk_sector(&dev, 19), vec![19u8; 512]);
    assert_eq!(read(&mut r, &mut q, 20, 2), S_OK);
    assert_eq!(data(&r, 1024), pat);
    assert_eq!(q.used_elem(&r.ram, 0).1, 1, "a write returns only the status byte");
    assert_eq!((dev.borrow().backend().reads, dev.borrow().backend().writes), (1, 1));
}

#[test]
fn out_of_range_and_misshapen_requests_are_refused_with_the_disk_untouched() {
    let (mut r, dev, mut q) = rig();
    let before: Vec<u8> = (0..SECTORS).flat_map(|s| disk_sector(&dev, s)).collect();
    assert_eq!(read(&mut r, &mut q, SECTORS, 1), S_IOERR); // first sector past the end
    assert_eq!(read(&mut r, &mut q, SECTORS - 1, 2), S_IOERR); // straddles the end
    assert_eq!(data(&r, 512), vec![0xAA; 512], "nothing was copied to the guest");
    assert_eq!(read(&mut r, &mut q, u64::MAX, 1), S_IOERR); // sector * 512 overflows
    assert_eq!(read(&mut r, &mut q, u64::MAX / 512 + 1, 1), S_IOERR);
    assert_eq!(write(&mut r, &mut q, SECTORS, &[1u8; 512]), S_IOERR);
    assert_eq!(write(&mut r, &mut q, SECTORS - 1, &[1u8; 1024]), S_IOERR);
    assert_eq!(write(&mut r, &mut q, u64::MAX, &[1u8; 512]), S_IOERR);
    // not a whole number of sectors
    assert_eq!(write(&mut r, &mut q, 3, &[1u8; 100]), S_IOERR);
    header(&mut r, T_IN, 3);
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (DATA, 100, true), (STAT, 1, true)]);
    r.reg_out(16, 2, 0);
    assert_eq!(status(&r), S_IOERR);
    let after: Vec<u8> = (0..SECTORS).flat_map(|s| disk_sector(&dev, s)).collect();
    assert!(before == after, "the disk changed under a refused request");
    assert_eq!(dev.borrow().backend().refused, 9);
    // none of these is a queue error: the device is still healthy and still serves
    assert_eq!(r.reg_in(18, 1) as u8 & STATUS_NEEDS_RESET, 0);
    assert_eq!(read(&mut r, &mut q, 1, 1), S_OK);
}

#[test]
fn flush_get_id_and_unknown_types() {
    let (mut r, _dev, mut q) = rig();
    header(&mut r, T_FLUSH, 0);
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (STAT, 1, true)]);
    r.reg_out(16, 2, 0);
    assert_eq!(status(&r), S_OK);
    header(&mut r, T_GET_ID, 0);
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (DATA, 20, true), (STAT, 1, true)]);
    r.reg_out(16, 2, 0);
    assert_eq!(status(&r), S_OK);
    assert_eq!(&data(&r, 15), b"SYNT-VIRTIO-BLK");
    header(&mut r, 9999, 0);
    q.next_desc = 0;
    q.offer(&mut r.ram, &[(HDR, 16, false), (STAT, 1, true)]);
    r.reg_out(16, 2, 0);
    assert_eq!(status(&r), S_UNSUPP);
}

#[test]
fn a_chain_that_is_no_request_is_a_queue_error() {
    for bufs in [
        vec![(HDR, 16u32, false)],                         // no status byte
        vec![(HDR, 8, false), (STAT, 1, true)],             // header too short
        vec![(STAT, 1, true)],                              // no header
        vec![(HDR, 16, false), (0x7000_0000, 512, true), (STAT, 1, true)], // wild data buffer
    ] {
        let (mut r, dev, mut q) = rig();
        header(&mut r, T_IN, 1);
        q.offer(&mut r.ram, &bufs);
        r.reg_out(16, 2, 0);
        assert_ne!(r.reg_in(18, 1) as u8 & STATUS_NEEDS_RESET, 0, "{bufs:?}");
        assert_eq!(dev.borrow().backend().reads, 0);
        assert_eq!(q.used_idx(&r.ram), 0);
    }
}

#[test]
fn a_read_only_disk_refuses_writes() {
    let disk = FlatRam::new(0, 4096);
    let (mut r, dev, mut q) = rig_with(VirtioBlk::new(disk).read_only());
    assert_eq!(write(&mut r, &mut q, 0, &[9u8; 512]), S_IOERR);
    assert_eq!(disk_sector(&dev, 0), vec![0u8; 512]);
    assert_eq!(read(&mut r, &mut q, 0, 1), S_OK);
}

#[test]
fn plants_convict() {
    // no optional features offered
    let (mut r, _d, _q) = rig_with(VirtioBlk::new(FlatRam::new(0, 4096)).with_plant(BlkPlant::FeaturesNotOffered));
    assert_ne!(r.reg_in(0, 4), F_SEG_MAX | F_FLUSH, "FeaturesNotOffered must withdraw SEG_MAX and FLUSH");
    // seg_max reads zero
    let (mut r, _d, _q) = rig_with(VirtioBlk::new(FlatRam::new(0, 4096)).with_plant(BlkPlant::SegMaxZero));
    assert_ne!(r.reg_in(32, 4), SEG_MAX, "SegMaxZero must advertise no segment limit");
    // a read-only disk that does not advertise RO
    let ro = VirtioBlk::new(FlatRam::new(0, 4096)).read_only().with_plant(BlkPlant::ReadOnlyNotAdvertised);
    assert_eq!(synthyrion_vmhost::virtio_pci::VirtioBackend::features(&ro) & F_RO, 0, "ReadOnlyNotAdvertised must leave RO out");
    // no range check: the read past the end is "served" (a short or clamped copy), not refused
    let mut disk = FlatRam::new(0, (SECTORS * 512) as usize);
    disk.write(0, &[1; 512]).unwrap();
    let (mut r, _d, mut q) = rig_with(VirtioBlk::new(disk).with_plant(BlkPlant::NoRangeCheck));
    assert_ne!(read(&mut r, &mut q, SECTORS - 1, 2), S_IOERR, "NoRangeCheck must stop refusing a straddling read");

    // write dropped
    let (mut r, dev, mut q) = rig_with(VirtioBlk::new(FlatRam::new(0, 4096)).with_plant(BlkPlant::WriteDropped));
    assert_eq!(write(&mut r, &mut q, 1, &[9u8; 512]), S_OK);
    assert_eq!(disk_sector(&dev, 1), vec![0u8; 512], "WriteDropped must lose the data");

    // off-by-one read
    let mut disk = FlatRam::new(0, 4096);
    disk.write(0, &[1; 512]).unwrap();
    disk.write(512, &[2; 512]).unwrap();
    let (mut r, _d, mut q) = rig_with(VirtioBlk::new(disk).with_plant(BlkPlant::ReadOffByOne));
    assert_eq!(read(&mut r, &mut q, 0, 1), S_OK);
    assert_eq!(data(&r, 512), vec![2u8; 512], "ReadOffByOne must return the wrong sector");

    // read-only ignored
    let (mut r, dev, mut q) = rig_with(VirtioBlk::new(FlatRam::new(0, 4096)).read_only().with_plant(BlkPlant::ReadOnlyIgnored));
    assert_eq!(write(&mut r, &mut q, 0, &[9u8; 512]), S_OK);
    assert_eq!(disk_sector(&dev, 0), vec![9u8; 512], "ReadOnlyIgnored must let a write through");
}

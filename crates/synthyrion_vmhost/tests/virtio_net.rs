// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a (b) HOST tests: the MODERN virtio-pci transport (capability list, 64-bit features with VERSION_1, FEATURES_OK handshake, per-queue size / address / enable, notify, ISR, device
//! configuration) and the virtio-net device with its simulated gateway, driven by a scripted MODERN driver through the VMM's port-I/O exits and the PCI host (see `common`). HOST strength.
//! Every property has a PLANT that the same assertion must convict: see `plants_convict`.

mod common;

use synthyrion_vmhost::mem::GuestMemory;
use synthyrion_vmhost::netsim::{inet_checksum, Gateway, GatewayPlant};
use synthyrion_vmhost::virtio_modern::{ModernPlant, VirtioPciModern, ISR_OFF, NOTIFY_OFF};
use synthyrion_vmhost::virtio_net::{NetPlant, VirtioNet, HDR_LEN, MAX_FRAME};
use synthyrion_vmhost::virtio_pci::{ISR_CONFIG, ISR_QUEUE, STATUS_NEEDS_RESET};
use synthyrion_vmhost::virtq::QueueError;
use common::modern::*;
use common::{Ring, Rig, Shared, BAR};
use std::cell::RefCell;
use std::rc::Rc;

type Dev = Shared<VirtioPciModern<VirtioNet>>;

const MAC: [u8; 6] = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
const GW_MAC: [u8; 6] = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
const GW_IP: [u8; 4] = [10, 0, 2, 2];
const GUEST_IP: [u8; 4] = [10, 0, 2, 15];

fn gateway() -> Gateway {
    Gateway::new(GW_MAC, GW_IP)
}

fn rig_with(dev: VirtioPciModern<VirtioNet>) -> (Rig, Dev) {
    let (ident, caps) = dev.ident(5);
    let dev = Rc::new(RefCell::new(dev));
    (Rig::new_with_caps(ident, caps, Box::new(dev.clone())), dev)
}

fn rig() -> (Rig, Dev) {
    rig_with(VirtioPciModern::new(VirtioNet::new(MAC).with_gateway(gateway())))
}

// ---- frames ----

fn eth(dst: [u8; 6], src: [u8; 6], ty: u16, body: &[u8]) -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&dst);
    f.extend_from_slice(&src);
    f.extend_from_slice(&ty.to_be_bytes());
    f.extend_from_slice(body);
    if f.len() < 60 {
        f.resize(60, 0);
    }
    f
}

fn arp_request(for_ip: [u8; 4]) -> Vec<u8> {
    let mut b = vec![0, 1, 8, 0, 6, 4, 0, 1];
    b.extend_from_slice(&MAC);
    b.extend_from_slice(&GUEST_IP);
    b.extend_from_slice(&[0; 6]);
    b.extend_from_slice(&for_ip);
    eth([0xFF; 6], MAC, 0x0806, &b)
}

fn icmp_echo(dst_ip: [u8; 4], id: u16, seq: u16, payload: &[u8]) -> Vec<u8> {
    let mut icmp = vec![8, 0, 0, 0];
    icmp.extend_from_slice(&id.to_be_bytes());
    icmp.extend_from_slice(&seq.to_be_bytes());
    icmp.extend_from_slice(payload);
    let ck = inet_checksum(&icmp);
    icmp[2..4].copy_from_slice(&ck.to_be_bytes());
    let mut ip = vec![0x45, 0, 0, 0, 0x12, 0x34, 0, 0, 64, 1, 0, 0];
    ip.extend_from_slice(&GUEST_IP);
    ip.extend_from_slice(&dst_ip);
    let total = (ip.len() + icmp.len()) as u16;
    ip[2..4].copy_from_slice(&total.to_be_bytes());
    let hck = inet_checksum(&ip);
    ip[10..12].copy_from_slice(&hck.to_be_bytes());
    ip.extend_from_slice(&icmp);
    eth(GW_MAC, MAC, 0x0800, &ip)
}

const TXBUF: u64 = 0x2_0000;
const RXBUF: u64 = 0x3_0000;

/// Transmit `frame` (with a zero 12-byte header) on queue 1.
fn transmit(r: &mut Rig, tx: &mut Ring, frame: &[u8]) {
    let mut buf = vec![0u8; HDR_LEN];
    buf.extend_from_slice(frame);
    r.ram.write(TXBUF, &buf).unwrap();
    tx.next_desc = 0;
    tx.offer(&mut r.ram, &[(TXBUF, buf.len() as u32, false)]);
    notify(r, 1);
}

/// Post one receive buffer of `len` bytes on queue 0.
fn post_rx(r: &mut Rig, rx: &mut Ring, at: u64, len: u32) -> u16 {
    rx.offer(&mut r.ram, &[(at, len, true)])
}

fn read_ram(r: &Rig, at: u64, n: usize) -> Vec<u8> {
    let mut b = vec![0u8; n];
    r.ram.read(at, &mut b).unwrap();
    b
}

// ---- tests ----

#[test]
fn the_modern_device_presents_a_capability_list_the_driver_can_walk() {
    let (mut r, _dev) = rig();
    assert_eq!(r.cfg_read(0), 0x1041_1AF4, "modern id 0x1040 + type 1");
    assert_eq!(r.cfg_read(8) & 0xFF, 1, "revision 1");
    assert_eq!(r.cfg_read(8) >> 8, 0x020000, "network controller");
    assert_eq!(r.cfg_read(0x2C), 0x0001_1AF4, "subsystem id = the virtio type");
    assert_ne!(r.cfg_read(4) >> 16 & 0x10, 0, "Status bit 4: a capability list exists");
    assert_eq!(r.cfg_read(0x34) & 0xFF, 0x40);
    let (mut at, mut seen) = (0x40u32, Vec::new());
    while at != 0 {
        let d0 = r.cfg_read(at);
        let (vndr, next, len, ty) = (d0 & 0xFF, d0 >> 8 & 0xFF, d0 >> 16 & 0xFF, d0 >> 24);
        assert_eq!(vndr, 9, "vendor-specific capability");
        let bar = r.cfg_read(at + 4) & 0xFF;
        let (off, l) = (r.cfg_read(at + 8), r.cfg_read(at + 12));
        let mult = if ty == 2 { Some(r.cfg_read(at + 16)) } else { None };
        assert_eq!(len, if ty == 2 { 20 } else { 16 });
        seen.push((ty, bar, off, l, mult));
        at = next;
    }
    assert_eq!(seen, vec![(1, 0, 0x00, 0x40, None), (2, 0, 0x60, 8, Some(4)), (3, 0, 0x40, 4, None), (4, 0, 0x48, 0x10, None)]);
    // BAR 0 is an I/O BAR of 128 bytes
    r.cfg_write(0x10, 0xFFFF_FFFF);
    assert_eq!(r.cfg_read(0x10), 0xFFFF_FF81);
    r.cfg_write(0x10, u32::from(BAR));
    assert_eq!(r.cfg_read(0x10), u32::from(BAR) | 1);
}

#[test]
fn features_are_64_bit_version_1_is_mandatory_and_the_offer_is_masked() {
    let (mut r, dev) = rig();
    r.reg_out(STATUS, 1, 0);
    r.reg_out(DFSEL, 4, 0);
    assert_eq!(r.reg_in(DF, 4), 1 << 5 | 1 << 16 | RING_FEATURES, "MAC, STATUS, INDIRECT_DESC and EVENT_IDX");
    r.reg_out(DFSEL, 4, 1);
    assert_eq!(r.reg_in(DF, 4), 1, "VERSION_1 is bit 32");
    r.reg_out(DFSEL, 4, 2);
    assert_eq!(r.reg_in(DF, 4), 0, "a select past the second word reads 0");
    // a driver that accepts everything including bits never offered: the extra bits are masked and counted
    let (_rings, after) = bring_up(&mut r, ALL);
    assert_ne!(after & FEATURES_OK, 0, "the offer itself is accepted");
    r.reg_out(STATUS, 1, 0);
    r.reg_out(GFSEL, 4, 0);
    r.reg_out(GF, 4, 0xFFFF_FFFF);
    assert_eq!(r.reg_in(GF, 4), 1 << 5 | 1 << 16 | RING_FEATURES);
    assert_eq!(dev.borrow().rejected_feature_writes, 1);
    // a driver that does not take VERSION_1: FEATURES_OK does not stick (spec 6.1) and the queues are never set up
    let (rings, after) = bring_up(&mut r, 0xFFFF_FFFF);
    assert_eq!(after & FEATURES_OK, 0);
    assert!(rings.is_empty());
}

#[test]
fn queue_registers_follow_queue_select_and_a_missing_queue_reads_size_zero() {
    let (mut r, _dev) = rig();
    r.reg_out(STATUS, 1, 0);
    assert_eq!(r.reg_in(NUMQ, 2), 2);
    r.reg_out(QSEL, 2, 1);
    assert_eq!(r.reg_in(QNOTIFY_OFF, 2), 1);
    r.reg_out(QSEL, 2, 7);
    assert_eq!(r.reg_in(QSIZE_R, 2), 0);
    // addresses are per queue and 64 bit, written as two halves
    r.reg_out(QSEL, 2, 0);
    set_addr(&mut r, QDESC, 0x1234_5678_9ABC_DEF0);
    r.reg_out(QSEL, 2, 1);
    assert_eq!(r.reg_in(QDESC, 4), 0);
    r.reg_out(QSEL, 2, 0);
    assert_eq!(r.reg_in(QDESC, 4), 0x9ABC_DEF0);
    assert_eq!(r.reg_in(QDESC + 4, 4), 0x1234_5678);
    // MSI-X is not offered: the vector registers read NO_VECTOR and ignore writes
    assert_eq!(r.reg_in(0x10, 2), 0xFFFF);
    r.reg_out(0x10, 2, 3);
    assert_eq!(r.reg_in(0x10, 2), 0xFFFF);
}

#[test]
fn the_device_config_holds_the_mac_and_a_link_up_status() {
    let (mut r, _dev) = rig();
    let b: Vec<u32> = (0..6).map(|i| r.reg_in(0x48 + i, 1)).collect();
    assert_eq!(b, MAC.iter().map(|x| u32::from(*x)).collect::<Vec<_>>());
    assert_eq!(r.reg_in(0x48 + 6, 2), 1, "VIRTIO_NET_S_LINK_UP");
    assert_eq!(r.reg_in(0x48, 4), u32::from_le_bytes([MAC[0], MAC[1], MAC[2], MAC[3]]));
}

#[test]
fn an_arp_request_for_the_gateway_is_answered_through_the_receive_queue() {
    let (mut r, dev) = rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    let head = post_rx(&mut r, &mut q[0], RXBUF, 2048);
    notify(&mut r, 0);
    transmit(&mut r, &mut q[1], &arp_request(GW_IP));
    assert_eq!(q[1].used_idx(&r.ram), 1, "the transmit buffer is returned");
    assert_eq!(q[0].used_idx(&r.ram), 1);
    assert_eq!(q[0].used_elem(&r.ram, 0), (u32::from(head), (HDR_LEN + 60) as u32), "header + the 60-byte reply");
    let got = read_ram(&r, RXBUF, HDR_LEN + 60);
    assert_eq!(&got[..HDR_LEN], &[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "zero header, num_buffers = 1");
    let f = &got[HDR_LEN..];
    assert_eq!(&f[0..6], &MAC, "to the asker");
    assert_eq!(&f[6..12], &GW_MAC);
    assert_eq!(&f[12..14], &[8, 6]);
    assert_eq!(&f[20..22], &[0, 2], "ARP reply");
    assert_eq!(&f[22..28], &GW_MAC);
    assert_eq!(&f[28..32], &GW_IP);
    assert_eq!(&f[32..38], &MAC);
    assert_eq!(&f[38..42], &GUEST_IP);
    // the interrupt status: queue bit set, read clears
    assert_eq!(r.reg_in(ISR_OFF as u16, 1), u32::from(ISR_QUEUE));
    assert_eq!(r.reg_in(ISR_OFF as u16, 1), 0);
    assert_eq!(dev.borrow().backend().gateway.as_ref().unwrap().arp_replies, 1);
    // an ARP for another address is not answered
    post_rx(&mut r, &mut q[0], RXBUF + 0x1000, 2048);
    notify(&mut r, 0);
    q[1].next_desc = 0;
    transmit(&mut r, &mut q[1], &arp_request([10, 0, 2, 99]));
    assert_eq!(q[0].used_idx(&r.ram), 1, "no reply, so the posted buffer stays with the device");
    assert_eq!(dev.borrow().backend().gateway.as_ref().unwrap().ignored, 1);
}

#[test]
fn a_ping_to_the_gateway_comes_back_with_the_same_payload_and_valid_checksums() {
    let (mut r, dev) = rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    let payload: Vec<u8> = (0..56u8).collect();
    for seq in 1..=3u16 {
        post_rx(&mut r, &mut q[0], RXBUF + 0x1000 * u64::from(seq), 2048);
        notify(&mut r, 0);
        transmit(&mut r, &mut q[1], &icmp_echo(GW_IP, 0xBEEF, seq, &payload));
    }
    assert_eq!(q[0].used_idx(&r.ram), 3);
    for seq in 1..=3u16 {
        let (_, len) = q[0].used_elem(&r.ram, seq - 1);
        let f = &read_ram(&r, RXBUF + 0x1000 * u64::from(seq), len as usize)[HDR_LEN..];
        assert_eq!(&f[0..6], &MAC);
        assert_eq!(&f[12..14], &[8, 0]);
        let ip = &f[14..14 + 20];
        assert_eq!(inet_checksum(ip), 0, "IPv4 header checksum");
        assert_eq!(&ip[12..16], &GW_IP);
        assert_eq!(&ip[16..20], &GUEST_IP);
        let icmp = &f[34..34 + 8 + payload.len()];
        assert_eq!(inet_checksum(icmp), 0, "ICMP checksum");
        assert_eq!(icmp[0], 0, "echo REPLY");
        assert_eq!(&icmp[4..6], &0xBEEFu16.to_be_bytes());
        assert_eq!(&icmp[6..8], &seq.to_be_bytes());
        assert_eq!(&icmp[8..], &payload[..]);
    }
    assert_eq!(dev.borrow().backend().gateway.as_ref().unwrap().echo_replies, 3);
    assert_eq!(dev.borrow().backend().tx_frames, 3);
}

#[test]
fn malformed_frames_are_counted_and_dropped_never_answered_and_never_a_queue_error() {
    let (mut r, dev) = rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    let good = icmp_echo(GW_IP, 1, 1, &[7; 16]);
    let mut bad: Vec<Vec<u8>> = Vec::new();
    bad.push(vec![1, 2, 3]); // shorter than an Ethernet header
    let mut f = good.clone();
    f[14] = 0x44; // IHL 4: below the 20-byte minimum
    bad.push(f);
    let mut f = good.clone();
    f[16..18].copy_from_slice(&0xFFFFu16.to_be_bytes()); // total length far past the frame
    bad.push(f);
    let mut f = good.clone();
    f[24] ^= 0xFF; // IPv4 header checksum wrong
    bad.push(f);
    let mut f = good.clone();
    f[14 + 20 + 2] ^= 0xFF; // ICMP checksum wrong (the header is intact)
    bad.push(f);
    let mut f = arp_request(GW_IP);
    f[14] = 9; // ARP hardware type 0x0901
    bad.push(f);
    let mut f = arp_request(GW_IP);
    f.truncate(30); // ARP body cut short (the Ethernet header stays)
    bad.push(f);
    for fr in &bad {
        post_rx(&mut r, &mut q[0], RXBUF, 2048);
        notify(&mut r, 0);
        transmit(&mut r, &mut q[1], fr);
    }
    assert_eq!(q[0].used_idx(&r.ram), 0, "nothing was answered");
    let d = dev.borrow();
    let g = d.backend().gateway.as_ref().unwrap();
    assert_eq!((g.arp_replies, g.echo_replies), (0, 0));
    assert_eq!(g.malformed, bad.len() as u64, "each was counted");
    assert_eq!(d.status() & STATUS_NEEDS_RESET, 0, "bad guest data is not a device failure");
    assert_eq!(d.queue_errors, 0);
}

#[test]
fn transmit_chain_sizes_are_guest_controlled_and_bounded() {
    let (mut r, dev) = rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    // shorter than the 12-byte header: consumed and dropped
    q[1].next_desc = 0;
    q[1].offer(&mut r.ram, &[(TXBUF, 8, false)]);
    notify(&mut r, 1);
    // longer than any frame (a 2 MiB buffer inside the 4 MiB of guest RAM): dropped WITHOUT being read
    q[1].offer(&mut r.ram, &[(0x20_0000, 0x20_0000, false)]);
    notify(&mut r, 1);
    assert!(0x20_0000 > HDR_LEN + MAX_FRAME);
    assert_eq!(q[1].used_idx(&r.ram), 2, "both chains are returned");
    let d = dev.borrow();
    assert_eq!((d.backend().tx_dropped, d.backend().tx_frames), (2, 0));
    assert_eq!(d.status() & STATUS_NEEDS_RESET, 0);
}

#[test]
fn a_receive_buffer_too_small_for_the_frame_drops_the_frame_without_writing_past_it() {
    let (mut r, dev) = rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    r.ram.write(RXBUF, &[0xEE; 64]).unwrap();
    let head = post_rx(&mut r, &mut q[0], RXBUF, 40); // header + 28: a 60-byte frame does not fit
    notify(&mut r, 0);
    transmit(&mut r, &mut q[1], &arp_request(GW_IP));
    assert_eq!(q[0].used_elem(&r.ram, 0), (u32::from(head), 0));
    assert_eq!(read_ram(&r, RXBUF, 64), vec![0xEE; 64], "nothing was written into the small buffer");
    assert_eq!(dev.borrow().backend().rx_dropped, 1);
}

#[test]
fn a_chain_with_the_wrong_direction_is_a_queue_error() {
    // a transmit buffer that is device-writable
    let (mut r, dev) = rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    q[1].offer(&mut r.ram, &[(TXBUF, 64, true)]);
    notify(&mut r, 1);
    assert_ne!(r.reg_in(STATUS, 1) & STATUS_NEEDS_RESET as u32, 0);
    assert_eq!(dev.borrow().last_error, Some(QueueError::BadOrder));
    assert_eq!(r.reg_in(ISR_OFF as u16, 1) & u32::from(ISR_CONFIG), u32::from(ISR_CONFIG));
    // a receive buffer that is device-readable
    let (mut r, dev) = rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    dev.borrow_mut().backend_mut().push_rx(vec![0; 60]);
    q[0].offer(&mut r.ram, &[(RXBUF, 64, false)]);
    notify(&mut r, 0);
    assert_ne!(r.reg_in(STATUS, 1) & STATUS_NEEDS_RESET as u32, 0);
    assert_eq!(dev.borrow().last_error, Some(QueueError::BadOrder));
}

#[test]
fn a_queue_the_driver_configures_badly_is_refused_at_enable_and_a_reset_recovers() {
    for (size, desc, why) in [(100u32, 0x10_0000u64, QueueError::BadSize), (0, 0x10_0000, QueueError::BadSize), (256, 0x10_0008, QueueError::Misaligned), (256, 0x7000_0000, QueueError::OutOfRange)] {
        let (mut r, dev) = rig();
        r.reg_out(STATUS, 1, 0);
        r.reg_out(STATUS, 1, ACK | DRIVER);
        r.reg_out(GFSEL, 4, 1);
        r.reg_out(GF, 4, 1);
        r.reg_out(STATUS, 1, ACK | DRIVER | FEATURES_OK);
        r.reg_out(QSEL, 2, 0);
        r.reg_out(QSIZE_R, 2, size);
        set_addr(&mut r, QDESC, desc);
        set_addr(&mut r, QDRIVER, desc + 16 * 256);
        set_addr(&mut r, QDEVICE, desc + 0x2000);
        r.reg_out(QENABLE, 2, 1);
        assert_ne!(r.reg_in(STATUS, 1) & STATUS_NEEDS_RESET as u32, 0, "{why:?}");
        assert_eq!(dev.borrow().last_error, Some(why));
        // the driver resets and brings the device up properly
        let (rings, after) = bring_up(&mut r, ALL);
        assert_ne!(after & FEATURES_OK, 0);
        assert_eq!(rings.len(), 2);
        assert_eq!(r.reg_in(STATUS, 1) & STATUS_NEEDS_RESET as u32, 0, "reset clears NEEDS_RESET");
    }
}

#[test]
fn the_device_ignores_notifies_until_driver_ok_and_for_queues_that_do_not_exist() {
    let (mut r, dev) = rig();
    let (mut q, _) = bring_up(&mut r, ALL);
    r.reg_out(STATUS, 1, 0); // reset: the rings the driver set up are gone
    r.reg_out(STATUS, 1, ACK | DRIVER);
    transmit(&mut r, &mut q[1], &arp_request(GW_IP)); // notified before any queue is configured
    r.reg_out(NOTIFY_OFF as u16 + 4 * 5, 2, 5); // queue 5 does not exist
    assert_eq!(dev.borrow().backend().tx_frames, 0);
    assert_eq!(dev.borrow().queue_errors, 0);
}

#[test]
fn plants_convict() {
    // FEATURES_OK sticks without VERSION_1
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioNet::new(MAC).with_gateway(gateway())).with_plant(ModernPlant::FeaturesOkWithoutVersion1));
    let (_q, after) = bring_up(&mut r, 0xFFFF_FFFF);
    assert_ne!(after & FEATURES_OK, 0, "FeaturesOkWithoutVersion1 must let a v0-only driver through");
    // features stored unmasked
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioNet::new(MAC)).with_plant(ModernPlant::FeaturesUnmasked));
    r.reg_out(GFSEL, 4, 0);
    r.reg_out(GF, 4, 0xFFFF_FFFF);
    assert_ne!(r.reg_in(GF, 4), 1 << 5 | 1 << 16 | RING_FEATURES, "FeaturesUnmasked must accept features never offered");
    // ISR not cleared by a read
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioNet::new(MAC).with_gateway(gateway())).with_plant(ModernPlant::IsrNoClear));
    let (mut q, _) = bring_up(&mut r, ALL);
    post_rx(&mut r, &mut q[0], RXBUF, 2048);
    notify(&mut r, 0);
    transmit(&mut r, &mut q[1], &arp_request(GW_IP));
    assert_eq!(r.reg_in(ISR_OFF as u16, 1), u32::from(ISR_QUEUE));
    assert_ne!(r.reg_in(ISR_OFF as u16, 1), 0, "IsrNoClear must leave the status set");
    // queue_select ignored: queue 1's address lands on queue 0
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioNet::new(MAC)).with_plant(ModernPlant::QueueSelectIgnored));
    r.reg_out(QSEL, 2, 0);
    set_addr(&mut r, QDESC, 0x1000);
    r.reg_out(QSEL, 2, 1);
    assert_eq!(r.reg_in(QDESC, 4), 0x1000, "QueueSelectIgnored must show queue 0's registers for queue 1");
    // receive length without the header
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioNet::new(MAC).with_gateway(gateway()).with_plant(NetPlant::RxLengthWithoutHeader)));
    let (mut q, _) = bring_up(&mut r, ALL);
    post_rx(&mut r, &mut q[0], RXBUF, 2048);
    notify(&mut r, 0);
    transmit(&mut r, &mut q[1], &arp_request(GW_IP));
    assert_ne!(q[0].used_elem(&r.ram, 0).1 as usize, HDR_LEN + 60, "RxLengthWithoutHeader must misreport the used length");
    // transmit dropped
    let (mut r, d) = rig_with(VirtioPciModern::new(VirtioNet::new(MAC).with_gateway(gateway()).with_plant(NetPlant::TxDropped)));
    let (mut q, _) = bring_up(&mut r, ALL);
    post_rx(&mut r, &mut q[0], RXBUF, 2048);
    notify(&mut r, 0);
    transmit(&mut r, &mut q[1], &arp_request(GW_IP));
    assert_eq!(q[0].used_idx(&r.ram), 0, "TxDropped must lose the request, so no reply arrives");
    assert!(d.borrow().backend().gateway.as_ref().unwrap().arp_replies == 0);
    // oversize check removed: a 2 MiB chain is read and handed to the wire
    let (mut r, d) = rig_with(VirtioPciModern::new(VirtioNet::new(MAC).with_gateway(gateway()).with_plant(NetPlant::NoTxSizeCheck)));
    let (mut q, _) = bring_up(&mut r, ALL);
    q[1].offer(&mut r.ram, &[(0x20_0000, 0x20_0000, false)]);
    notify(&mut r, 1);
    assert_eq!(d.borrow().backend().tx_dropped, 0, "NoTxSizeCheck must read a chain no frame can be");
    // gateway plants
    for (plant, arp, check) in [(GatewayPlant::NoArp, true, "NoArp must stop ARP being answered"), (GatewayPlant::BadReplyChecksum, false, "BadReplyChecksum must corrupt the echo reply")] {
        let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioNet::new(MAC).with_gateway(gateway().with_plant(plant))));
        let (mut q, _) = bring_up(&mut r, ALL);
        post_rx(&mut r, &mut q[0], RXBUF, 2048);
        notify(&mut r, 0);
        if arp {
            transmit(&mut r, &mut q[1], &arp_request(GW_IP));
            assert_eq!(q[0].used_idx(&r.ram), 0, "{check}");
        } else {
            transmit(&mut r, &mut q[1], &icmp_echo(GW_IP, 1, 1, &[1; 8]));
            let f = &read_ram(&r, RXBUF, HDR_LEN + 60)[HDR_LEN..];
            assert_ne!(inet_checksum(&f[34..34 + 16]), 0, "{check}");
        }
    }
    // a corrupt request is answered when the request checksum check is removed
    let (mut r, d) = rig_with(VirtioPciModern::new(VirtioNet::new(MAC).with_gateway(gateway().with_plant(GatewayPlant::NoRequestChecksumCheck))));
    let (mut q, _) = bring_up(&mut r, ALL);
    post_rx(&mut r, &mut q[0], RXBUF, 2048);
    notify(&mut r, 0);
    let mut f = icmp_echo(GW_IP, 1, 1, &[1; 8]);
    f[24] ^= 0xFF;
    transmit(&mut r, &mut q[1], &f);
    assert_eq!(d.borrow().backend().gateway.as_ref().unwrap().malformed, 0, "NoRequestChecksumCheck must stop counting a bad header checksum");
}

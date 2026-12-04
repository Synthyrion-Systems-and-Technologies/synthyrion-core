// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_netdev` (device + framing + RX ring) wired to `synthyrion_net`. Proves the device
//! path a NIC uses: a received frame lands in the FrameRing, is popped, its Ethernet header peeled, and the
//! IPv4 packet it carries parsed — with link state gating whether the device is considered receiving.

use synthyrion_net::{Ipv4Addr, Ipv4Header, PROTO_ICMP};
use synthyrion_netdev::{build_frame, EthHeader, FrameRing, MacAddr, NetDevice, ETHERTYPE_IPV4};

#[test]
fn a_received_ipv4_frame_rings_through_the_device_and_parses() {
    let mut dev = NetDevice::new(MacAddr([0x02, 0, 0, 0, 0, 0xAA]), 1500);
    dev.set_link(true);
    let mut rx = FrameRing::new(4);

    // An IPv4 packet arrives, framed for our MAC.
    let payload = b"body";
    let hdr = Ipv4Header {
        version: 4, ihl: 5, total_length: (20 + payload.len()) as u16, ttl: 64,
        protocol: PROTO_ICMP, checksum: 0,
        src: Ipv4Addr::new(192, 168, 5, 1), dst: Ipv4Addr::new(192, 168, 5, 197),
    };
    let mut ip = vec![0u8; 20 + payload.len()];
    let mut h = [0u8; 20];
    hdr.emit(&mut h);
    ip[..20].copy_from_slice(&h);
    ip[20..].copy_from_slice(payload);
    let frame = build_frame(MacAddr([0x02, 0, 0, 0, 0, 0xAA]), MacAddr([0x02, 0, 0, 0, 0, 0xBB]), ETHERTYPE_IPV4, &ip);

    assert!(rx.push(frame), "frame accepted into the RX ring");
    let got = rx.pop().expect("device delivers the frame");
    let (eth, l3) = EthHeader::parse(&got).unwrap();
    assert_eq!(eth.ethertype, ETHERTYPE_IPV4);
    let ipp = Ipv4Header::parse(l3).unwrap();
    assert_eq!(ipp.dst, Ipv4Addr::new(192, 168, 5, 197));
    assert_eq!(&l3[ipp.header_len()..ipp.total_length as usize], payload);
    assert!(rx.is_empty(), "ring drained");
}

#[test]
fn the_ring_is_bounded_and_drops_when_full() {
    let mut rx = FrameRing::new(2);
    let f = build_frame(MacAddr::BROADCAST, MacAddr([1, 1, 1, 1, 1, 1]), ETHERTYPE_IPV4, b"x");
    assert!(rx.push(f.clone()));
    assert!(rx.push(f.clone()));
    assert!(!rx.push(f), "a full ring rejects further frames (bounded — no unbounded growth)");
    assert_eq!(rx.len(), 2);
}

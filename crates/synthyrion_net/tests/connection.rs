// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_net` (IPv4/checksum) wired directly to `synthyrion_netdev` (Ethernet framing).
//! Proves an IPv4 packet emitted by synthyrion_net rides correctly inside an Ethernet frame and is recovered by
//! peeling the two layers in order — the exact boundary a NIC crosses on every received packet.

use synthyrion_net::{internet_checksum, Ipv4Addr, Ipv4Header, PROTO_ICMP};
use synthyrion_netdev::{build_frame, EthHeader, MacAddr, ETHERTYPE_IPV4};

const A: MacAddr = MacAddr([0x02, 0, 0, 0, 0, 1]);
const B: MacAddr = MacAddr([0x02, 0, 0, 0, 0, 2]);

#[test]
fn ipv4_packet_rides_inside_an_ethernet_frame() {
    let payload = b"icmp-body";
    let hdr = Ipv4Header {
        version: 4, ihl: 5, total_length: (20 + payload.len()) as u16,
        ttl: 64, protocol: PROTO_ICMP, checksum: 0,
        src: Ipv4Addr::new(192, 168, 5, 197), dst: Ipv4Addr::new(192, 168, 5, 1),
    };
    let mut ip = vec![0u8; 20 + payload.len()];
    let mut h = [0u8; 20];
    hdr.emit(&mut h);
    ip[..20].copy_from_slice(&h);
    ip[20..].copy_from_slice(payload);

    let frame = build_frame(B, A, ETHERTYPE_IPV4, &ip);
    let (eth, l3) = EthHeader::parse(&frame).expect("synthyrion_netdev parses the frame");
    assert_eq!(eth.ethertype, ETHERTYPE_IPV4);
    assert_eq!(eth.src, A);

    let got = Ipv4Header::parse(l3).expect("synthyrion_net parses the IPv4 header");
    assert_eq!(got.protocol, PROTO_ICMP);
    assert_eq!(got.dst, Ipv4Addr::new(192, 168, 5, 1));
    assert_eq!(&l3[got.header_len()..got.total_length as usize], payload);
}

#[test]
fn an_emitted_header_carries_a_checksum_that_verifies_to_zero() {
    let hdr = Ipv4Header {
        version: 4, ihl: 5, total_length: 20, ttl: 64, protocol: PROTO_ICMP,
        checksum: 0, src: Ipv4Addr::new(10, 0, 0, 1), dst: Ipv4Addr::new(10, 0, 0, 2),
    };
    let mut h = [0u8; 20];
    hdr.emit(&mut h);
    // A correct IPv4 header re-checksums to zero — the property the receiver relies on.
    assert_eq!(internet_checksum(&h), 0);
}

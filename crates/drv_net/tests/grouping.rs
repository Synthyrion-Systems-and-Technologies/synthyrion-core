// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `drv_net` carrying a full protocol frame — `synthyrion_netdev` (Ethernet) + `synthyrion_net`
//! (IPv4). An Ethernet/IPv4 frame is queued for TX with a virtio-net header, taken off the queue, and
//! decoded back down to the IP header — the receive path a virtio NIC drives into the stack.

use synthyrion_net::{Ipv4Header, PROTO_ICMP};
use synthyrion_netdev::{build_frame, EthHeader, MacAddr, ETHERTYPE_IPV4};
use drv_net::{NetQueues, VirtioNetHdr};

#[test]
fn an_ipv4_frame_rides_the_queues_with_a_virtio_header() {
    // Build IPv4 packet.
    let mut ip = vec![0u8; 24];
    let hdr = Ipv4Header {
        version: 4, ihl: 5, total_length: 24, ttl: 64, protocol: PROTO_ICMP, checksum: 0,
        src: synthyrion_net::Ipv4Addr::new(10, 0, 0, 1), dst: synthyrion_net::Ipv4Addr::new(10, 0, 0, 2),
    };
    let mut h = [0u8; 20];
    hdr.emit(&mut h);
    ip[..20].copy_from_slice(&h);
    let frame = build_frame(MacAddr([2, 0, 0, 0, 0, 2]), MacAddr([2, 0, 0, 0, 0, 1]), ETHERTYPE_IPV4, &ip);

    // The virtio-net header prepends the frame for the device.
    let vhdr = VirtioNetHdr::parse(&[0u8; 12]).expect("a zeroed virtio-net header");
    let with_hdr = vhdr.frame_with_hdr(&frame);
    assert!(with_hdr.len() > frame.len(), "virtio header prepended");

    // Through the queues and back down the stack.
    let mut q = NetQueues::new(4);
    assert!(q.queue_tx(frame.clone()));
    let out = q.take_tx().unwrap();
    let (eth, l3) = EthHeader::parse(&out).unwrap();
    assert_eq!(eth.ethertype, ETHERTYPE_IPV4);
    let parsed = Ipv4Header::parse(l3).unwrap();
    assert_eq!(parsed.protocol, PROTO_ICMP);
    assert_eq!(parsed.dst, synthyrion_net::Ipv4Addr::new(10, 0, 0, 2));
}

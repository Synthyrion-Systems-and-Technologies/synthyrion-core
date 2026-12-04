// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `drv_net` (virtio-net queues) wired to `synthyrion_netdev` (Ethernet framing). A frame the
//! netdev layer builds is queued for TX, taken by the "device", looped to RX, and received back — proving
//! the driver's queues carry exactly the frames the network stack hands it, EtherType intact.

use synthyrion_netdev::{build_frame, EthHeader, MacAddr, ETHERTYPE_IPV4};
use drv_net::NetQueues;

#[test]
fn frames_traverse_the_virtio_net_queues() {
    let frame = build_frame(MacAddr([2, 0, 0, 0, 0, 2]), MacAddr([2, 0, 0, 0, 0, 1]), ETHERTYPE_IPV4, b"payload");
    let mut q = NetQueues::new(8);

    // TX: enqueue, device takes it.
    assert!(q.queue_tx(frame.clone()));
    assert_eq!(q.take_tx(), Some(frame.clone()));
    assert_eq!(q.take_tx(), None, "TX queue drained");

    // RX: device delivers a frame, driver receives it and the framing survives.
    assert!(q.deliver_rx(frame.clone()));
    let got = q.recv().expect("a received frame");
    let (eth, payload) = EthHeader::parse(&got).expect("netdev parses it");
    assert_eq!(eth.ethertype, ETHERTYPE_IPV4);
    assert_eq!(payload, b"payload");
}

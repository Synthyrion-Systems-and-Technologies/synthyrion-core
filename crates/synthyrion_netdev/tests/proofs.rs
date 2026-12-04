// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_netdev` (Ethernet framing + device rings) via `synthyrion_verify`.
//!   P1 build_frame -> EthHeader::parse round-trips dst/src/ethertype and the exact payload.
//!   P2 the MAC address predicates decode the frame's group bit: broadcast is all-FF and implies multicast.
//!   P3 FrameRing is a bounded FIFO: it accepts up to capacity, drops (returns false) when full, pops in order.
//!
//! # P4–P10, added 2026-07-30
//!
//! P1–P3 are round trips over one shape each. Thirteen crates call this one, and what they hand it is
//! not a frame this crate built — it is whatever arrived at the NIC, at whatever length, and a ring
//! driven by an interrupt on one side and the stack on the other rather than filled then drained. So:
//!
//!   P4  THE ON-WIRE LAYOUT IS BYTE-EXACT OVER ALL 65536 ETHERTYPES — compared against a layout
//!       assembled here from the standard. P1 swept 256 values that all shared a high byte, so a
//!       partial byte-order slip had somewhere to hide.
//!   P5  PARSE IS TOTAL, LENGTH-STRICT, AND NEVER ALIASES THE HEADER — every frame length 0..=64,
//!       with the payload checked BY CONTENT against the tail of the input, so an offset that drifts
//!       shows up as a value rather than as a length that still adds up.
//!   P6  THE MAC PREDICATES ARE EXACT OVER THE WHOLE ADDRESS — the group bit against all 256 first
//!       octets × four tails, and broadcast against all 6×255 single-octet departures from all-FF.
//!   P7  THE RING IS A FIFO UNDER ARBITRARY INTERLEAVING — 200 differently-shaped push/pop schedules
//!       against a `VecDeque` model with the capacity rule applied by hand, compared at EVERY step.
//!   P8  OVERFLOW DROPS THE NEWEST, NEVER A QUEUED FRAME — tail-drop proven by identity. Head-drop
//!       would discard a frame the caller had already been told was accepted.
//!   P9  A DEVICE STARTS WITH ITS LINK DOWN — the safe default, and `set_link` is idempotent and
//!       touches nothing else.
//!   P10 THE MTU IS DECLARED HERE AND ENFORCED ELSEWHERE — a property that records a GAP. `mtu` is a
//!       public field on `NetDevice` and `build_frame` cannot see it, so nothing at this layer bounds
//!       a frame. Written down and proven, so that wiring enforcement in later fails this property
//!       rather than passing silently.

use std::collections::VecDeque;

use synthyrion_netdev::{
    build_frame, EthHeader, FrameRing, MacAddr, NetDevice, ETHERTYPE_ARP, ETHERTYPE_IPV4,
    ETHERTYPE_IPV6, ETH_HEADER_LEN,
};
use synthyrion_verify::for_all_in;

#[test]
fn proof_frame_build_parse_round_trips() {
    let dst = MacAddr([0x02, 0x11, 0x22, 0x33, 0x44, 0x55]);
    let src = MacAddr([0x02, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE]);
    let v = for_all_in(0, 255, |i| {
        let ethertype = 0x0800u16 ^ (i as u16); // vary the type too
        let payload = [i as u8, 0x5A, (i >> 1) as u8, 0xA5];
        let frame = build_frame(dst, src, ethertype, &payload);
        match EthHeader::parse(&frame) {
            Some((hdr, body)) => {
                hdr.dst == dst && hdr.src == src && hdr.ethertype == ethertype && body == payload
            }
            None => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "frame round-trip wrong at i={:?}", v.counterexample());
    assert_eq!(v.cases(), 256);

    // A runt (shorter than a header) does not parse.
    assert!(EthHeader::parse(&[0u8; 6]).is_none());
}

#[test]
fn proof_mac_group_bit_and_broadcast() {
    // is_multicast is exactly the low bit of the first octet; broadcast (all-FF) implies multicast.
    let v = for_all_in(0, 255, |b0| {
        let m = MacAddr([b0 as u8, 0, 0, 0, 0, 0]);
        m.is_multicast() == (b0 & 1 != 0)
    });
    assert!(v.is_proven_nonvacuous(), "multicast bit wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);

    let bcast = MacAddr([0xFF; 6]);
    assert!(bcast.is_broadcast() && bcast.is_multicast(), "broadcast is a multicast");
    assert!(!MacAddr([0x02, 0, 0, 0, 0, 0]).is_broadcast(), "a unicast/local addr is not broadcast");
}

#[test]
fn proof_frame_ring_is_a_bounded_fifo() {
    let v = for_all_in(1, 16, |cap| {
        let cap = cap as usize;
        let mut ring = FrameRing::new(cap);
        // Fill to capacity: every push up to `cap` succeeds.
        let all_accepted = (0..cap).all(|k| ring.push(vec![k as u8]));
        // The next push is refused and the frame dropped (ring stays full).
        let overflow_dropped = !ring.push(vec![0xFF]) && ring.len() == cap;
        // Pop returns them in submission order.
        let fifo = (0..cap).all(|k| ring.pop() == Some(vec![k as u8]));
        let drains = ring.pop().is_none();
        all_accepted && overflow_dropped && fifo && drains
    });
    assert!(v.is_proven_nonvacuous(), "ring semantics wrong at cap={:?}", v.counterexample());
    assert_eq!(v.cases(), 16);
}

// =================================================================================== P4–P10 ====
//
// P1–P3 prove that a frame this crate builds parses back, that the group bit decodes, and that a ring
// filled to capacity then drained behaves. All three are round trips over one shape. What 13 calling
// crates actually rely on is the behaviour on the shapes nobody built: a frame of any length that
// arrived from a NIC, and a ring under arbitrary interleaved traffic rather than fill-then-drain.

/// The Ethernet II layout, assembled here from the standard rather than by calling `to_bytes`:
/// destination (6), source (6), EtherType big-endian (2), then the payload.
fn wire_layout(dst: [u8; 6], src: [u8; 6], ethertype: u16, payload: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    v.extend_from_slice(&dst);
    v.extend_from_slice(&src);
    v.push((ethertype >> 8) as u8);
    v.push(ethertype as u8);
    v.extend_from_slice(payload);
    v
}

#[test]
fn proof_p4_the_on_wire_layout_is_byte_exact_over_every_ethertype() {
    let dst = MacAddr([0x02, 0x11, 0x22, 0x33, 0x44, 0x55]);
    let src = MacAddr([0x02, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE]);
    let payload = b"the payload";

    // EXHAUSTIVE over the EtherType field. Byte order is the classic silent defect here: a
    // little-endian write turns IPv4 (0x0800) into 0x0008 and every frame is dropped by the peer —
    // or worse, is accepted as some other protocol. Only a full sweep rules out a partial swap, and
    // P1's 256 values all shared a high byte.
    let v = for_all_in(0, 65535, |t| {
        let t = t as u16;
        let frame = build_frame(dst, src, t, payload);
        let want = wire_layout(*dst.bytes(), *src.bytes(), t, payload);
        if frame != want {
            return false;
        }
        // `to_bytes` must agree with the same layout, header-only.
        let hdr = EthHeader { dst, src, ethertype: t };
        if hdr.to_bytes()[..] != want[..ETH_HEADER_LEN] {
            return false;
        }
        match EthHeader::parse(&frame) {
            Some((h, body)) => h == hdr && body == payload,
            None => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "layout wrong at ethertype {:?}", v.counterexample());
    assert_eq!(v.cases(), 65536, "every EtherType value");

    // The three named types land where the standard puts them — a sanity anchor that would catch a
    // constant transcribed wrong even though the sweep above is byte-exact for whatever they hold.
    assert_eq!(ETHERTYPE_IPV4, 0x0800);
    assert_eq!(ETHERTYPE_ARP, 0x0806);
    assert_eq!(ETHERTYPE_IPV6, 0x86DD);
    let f = build_frame(dst, src, ETHERTYPE_IPV4, payload);
    assert_eq!(&f[12..14], &[0x08, 0x00], "IPv4 EtherType is big-endian on the wire");
}

#[test]
fn proof_p5_parse_is_total_length_strict_and_never_aliases_the_header() {
    // Every frame length from nothing to well past a header. `parse` must succeed exactly when the
    // frame can hold a header, and the payload it hands back must be exactly the bytes after byte 13
    // — not a copy, not an offset that drifts, and never a window that reaches back into the header.
    let v = for_all_in(0, 64, |n| {
        let n = n as usize;
        // A counting pattern, so an off-by-one in the payload offset is visible as a value.
        let frame: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(3).wrapping_add(7)).collect();
        match EthHeader::parse(&frame) {
            None => n < ETH_HEADER_LEN,
            Some((h, body)) => {
                n >= ETH_HEADER_LEN
                    && body.len() == n - ETH_HEADER_LEN
                    && body.iter().enumerate().all(|(i, &b)| b == frame[ETH_HEADER_LEN + i])
                    && h.dst.bytes()[..] == frame[0..6]
                    && h.src.bytes()[..] == frame[6..12]
                    && h.ethertype == u16::from_be_bytes([frame[12], frame[13]])
            }
        }
    });
    assert!(v.is_proven_nonvacuous(), "parse wrong at frame length {:?}", v.counterexample());
    assert_eq!(v.cases(), 65);

    // The boundary, pinned on both sides: 13 bytes is not a frame, 14 bytes is a frame with an empty
    // payload — and an empty payload is a slice of length zero, not a `None`.
    assert!(EthHeader::parse(&[0u8; 13]).is_none());
    let (_, body) = EthHeader::parse(&[0u8; 14]).expect("14 bytes is a header");
    assert!(body.is_empty(), "a header-only frame has an empty payload, not a missing one");

    // Round-tripping any payload length keeps the payload byte-for-byte, including the empty one.
    let v = for_all_in(0, 48, |n| {
        let payload: Vec<u8> = (0..n as usize).map(|i| (i * 11 + 5) as u8).collect();
        let f = build_frame(MacAddr::BROADCAST, MacAddr([1, 2, 3, 4, 5, 6]), ETHERTYPE_ARP, &payload);
        f.len() == ETH_HEADER_LEN + payload.len()
            && matches!(EthHeader::parse(&f), Some((_, b)) if b == &payload[..])
    });
    assert!(v.is_proven_nonvacuous(), "payload lost at length {:?}", v.counterexample());
    assert_eq!(v.cases(), 49);
}

#[test]
fn proof_p6_the_mac_predicates_are_exact_over_the_whole_address() {
    // `is_multicast` is the low bit of octet 0 (IEEE 802 group bit) and NOTHING else — so the other
    // five octets are swept alongside it to show they cannot influence the answer.
    let v = for_all_in(0, 256 * 4 - 1, |t| {
        let b0 = (t / 4) as u8;
        let tail = [[0u8; 5], [0xFF; 5], [0x01; 5], [0x80; 5]][(t % 4) as usize];
        let m = MacAddr([b0, tail[0], tail[1], tail[2], tail[3], tail[4]]);
        m.is_multicast() == (b0 & 1 != 0)
    });
    assert!(v.is_proven_nonvacuous(), "group bit wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 1024);

    // `is_broadcast` is ALL SIX octets at 0xFF. Moving any single octet off 0xFF, to any of the 255
    // other values, must end the broadcast — 6 × 255 checks. A predicate testing only octet 0 would
    // call `ff:00:00:00:00:00` a broadcast and every unicast frame to that station a flood.
    let v = for_all_in(0, 6 * 256 - 1, |t| {
        let (which, val) = ((t / 256) as usize, (t % 256) as u8);
        let mut o = [0xFFu8; 6];
        o[which] = val;
        let m = MacAddr(o);
        m.is_broadcast() == (val == 0xFF)
    });
    assert!(v.is_proven_nonvacuous(), "broadcast wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 1536);

    // Broadcast implies multicast, and the constant is the address it claims to be.
    assert_eq!(MacAddr::BROADCAST.bytes(), &[0xFFu8; 6]);
    assert!(MacAddr::BROADCAST.is_broadcast() && MacAddr::BROADCAST.is_multicast());
    // NON-VACUITY: an ordinary locally-administered unicast is neither.
    let unicast = MacAddr([0x02, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE]);
    assert!(!unicast.is_broadcast() && !unicast.is_multicast());
}

/// A splitmix-style step. A linear counter would make every generated op sequence a near-neighbour
/// of the last, and 200 "different" schedules would explore a handful of shapes.
fn mix(state: &mut u64) -> u64 {
    *state ^= *state >> 30;
    *state = state.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    *state ^= *state >> 27;
    *state = state.wrapping_mul(0x94D0_49BB_1331_11EB);
    *state ^= *state >> 31;
    *state
}

#[test]
fn proof_p7_the_ring_is_a_fifo_under_arbitrary_interleaving() {
    // P3 fills a ring then drains it. A ring is used the other way: a driver pushes on interrupt and
    // the stack pops whenever it gets round to it, so the interesting states are the ones where both
    // happen against a partially full ring. The oracle is a `VecDeque` maintained here with the
    // capacity rule applied by hand — a second implementation, not a second call.
    let v = for_all_in(0, 199, |seed| {
        let mut st = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1);
        let cap = 1 + (mix(&mut st) % 8) as usize;
        let mut ring = FrameRing::new(cap);
        let mut model: VecDeque<Vec<u8>> = VecDeque::new();

        for step in 0..64u64 {
            let r = mix(&mut st);
            if !r.is_multiple_of(3) {
                // PUSH. The model applies the capacity rule itself.
                let frame = vec![(step % 251) as u8, (r % 256) as u8];
                let accepted = ring.push(frame.clone());
                let should = model.len() < cap;
                if accepted != should {
                    return false;
                }
                if should {
                    model.push_back(frame);
                }
            } else {
                // POP.
                if ring.pop() != model.pop_front() {
                    return false;
                }
            }
            // Every observable, at every step — not just at the end.
            if ring.len() != model.len()
                || ring.is_empty() != model.is_empty()
                || ring.capacity() != cap
                || ring.len() > cap
            {
                return false;
            }
        }
        // Draining afterwards yields the model's remainder, in order, and then nothing.
        while let Some(want) = model.pop_front() {
            if ring.pop() != Some(want) {
                return false;
            }
        }
        ring.pop().is_none() && ring.is_empty() && ring.is_empty()
    });
    assert!(v.is_proven_nonvacuous(), "ring diverged from the model at seed {:?}", v.counterexample());
    assert_eq!(v.cases(), 200, "200 independently-shaped schedules");
}

#[test]
fn proof_p8_overflow_drops_the_newest_frame_and_never_the_queued_ones() {
    // WHICH frame a full ring drops is not a detail. Dropping the newest (tail-drop) loses the frame
    // that was refused, and the caller is told so by the `false`. Dropping the oldest (head-drop)
    // would silently discard a frame the caller was already told had been accepted, and would reorder
    // the queue — a TCP stack above it would see a gap it cannot attribute. Proven by identity, over
    // every capacity and every amount of overflow.
    let v = for_all_in(0, 8 * 8 - 1, |t| {
        let cap = 1 + (t / 8) as usize;
        let extra = (t % 8) as usize;
        let mut ring = FrameRing::new(cap);
        for k in 0..cap {
            if !ring.push(vec![k as u8]) {
                return false;
            }
        }
        // Every further push is refused, and refusal does not disturb the queue.
        for k in 0..extra {
            if ring.push(vec![200 + k as u8]) || ring.len() != cap {
                return false;
            }
        }
        // What comes out is the FIRST `cap` frames, in order — none of the refused ones, and none of
        // the accepted ones missing.
        (0..cap).all(|k| ring.pop() == Some(vec![k as u8])) && ring.pop().is_none()
    });
    assert!(v.is_proven_nonvacuous(), "overflow policy wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 64);

    // A zero-capacity ring accepts nothing and reports so, rather than accepting one or panicking.
    let mut zero = FrameRing::new(0);
    assert!(!zero.push(vec![1]), "a zero-capacity ring accepted a frame");
    assert!(zero.is_empty() && zero.is_empty() && zero.capacity() == 0);
    assert!(zero.pop().is_none());
}

#[test]
fn proof_p9_the_device_descriptor_starts_down_and_only_set_link_moves_it() {
    // The link starting DOWN is the safe default: a driver that forgets to call `set_link` leaves a
    // device nothing will transmit through, rather than one the stack believes is live.
    let v = for_all_in(0, 255, |i| {
        let mac = MacAddr([0x02, 0, 0, 0, 0, i as u8]);
        let mtu = 68 + i as u16 * 7;
        let mut d = NetDevice::new(mac, mtu);
        if d.link_up || d.mac != mac || d.mtu != mtu {
            return false;
        }
        // set_link is idempotent and is the only thing that moves the flag.
        d.set_link(true);
        let up = d.link_up;
        d.set_link(true);
        let still_up = d.link_up;
        d.set_link(false);
        let down = !d.link_up;
        // ...and it never touches the identity of the device.
        up && still_up && down && d.mac == mac && d.mtu == mtu
    });
    assert!(v.is_proven_nonvacuous(), "device state wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);
}

#[test]
fn proof_p10_the_mtu_is_declared_here_but_enforced_elsewhere() {
    // A PROPERTY THAT RECORDS A GAP RATHER THAN A GUARANTEE.
    //
    // `NetDevice` carries an `mtu`, and `build_frame` does not take a `NetDevice`. So nothing at this
    // layer can refuse an oversized frame, and nothing here does: the MTU is a value the driver above
    // must consult. That is a defensible split — this crate is framing, not policy — but it is only
    // defensible if it is WRITTEN DOWN, because a `pub mtu` field on a device type reads exactly like
    // a limit that is being applied. Proven rather than asserted, so that if anyone later wires
    // enforcement in, this property fails and has to be rewritten deliberately.
    let dev = NetDevice::new(MacAddr([0x02, 1, 2, 3, 4, 5]), 1500);
    let v = for_all_in(0, 8, |k| {
        let len = dev.mtu as usize * (1 << k);
        let payload = vec![0xABu8; len];
        let f = build_frame(MacAddr::BROADCAST, dev.mac, ETHERTYPE_IPV4, &payload);
        // Built in full, regardless of the MTU, and parses back intact.
        f.len() == ETH_HEADER_LEN + len
            && matches!(EthHeader::parse(&f), Some((_, b)) if b.len() == len)
    });
    assert!(v.is_proven_nonvacuous(), "framing changed with size at {:?}", v.counterexample());
    assert_eq!(v.cases(), 9);

    // THE CENSUS. Everything above is an equality against a model, which a crate that did nothing at
    // all could not satisfy — but these pin the positive answers explicitly.
    let f = build_frame(MacAddr::BROADCAST, dev.mac, ETHERTYPE_IPV6, b"x");
    assert_eq!(f.len(), 15, "a one-byte payload makes a fifteen-byte frame");
    assert!(EthHeader::parse(&f).is_some(), "and it parses");
    let mut ring = FrameRing::new(2);
    assert!(ring.push(f.clone()) && ring.push(f.clone()) && !ring.push(f), "2 in, the third refused");
    assert_eq!(ring.len(), 2);
    assert!(ring.pop().is_some() && ring.pop().is_some() && ring.pop().is_none());
}

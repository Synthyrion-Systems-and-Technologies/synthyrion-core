// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `src/lib.rs` is an
// INNER attribute and reaches none of it.
#![forbid(unsafe_code)]

//! `synthyrion_net::udp_in` — the inbound UDP demux.
//!
//! Until 2026-09-08 this function lived in `boot_legacy/kernel_legacy/src/main.rs`: a `no_main`,
//! `x86_64-unknown-none` binary with no test target of any kind. It is fed frames off the wire by
//! anyone who can reach the box, and its four callers are the netboot admission path (:9001, which
//! decides what ML-DSA-87 is run over) and three receive loops on the remote-command channel
//! (:9999). It decided, with nothing checking it, where an attacker-supplied payload starts and ends.
//!
//! # The fixtures are built to be able to fail
//!
//! Two shapes make a wrong answer indistinguishable from a right one, and BOTH were the only shapes
//! a hand-written fixture naturally has:
//!
//!   * **`total_length` equal to the frame length.** Then the trim to `total_length` is a no-op and
//!     a version that ignored it entirely would pass. Real NICs never hand you that frame — the
//!     received length includes the 4-byte Ethernet FCS and any padding to the 60-byte minimum — so
//!     `frame()` below appends trailing bytes by DEFAULT and the "no trailer" case is the special one.
//!   * **IHL = 5.** Then `header_len()` is the constant 20 and an implementation that hardcoded it
//!     would pass. Every positive case here is run at IHL 5, 6 and 7.

use synthyrion_net::{udp_in, Ipv4Addr, PROTO_UDP};

const OUR_IP: [u8; 4] = [192, 168, 5, 197];
const THEIR_IP: [u8; 4] = [192, 168, 5, 42];
const SRC_MAC: [u8; 6] = [0x02, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE];
const DST_MAC: [u8; 6] = [0x02, 0x11, 0x22, 0x33, 0x44, 0x55];

/// Build an Ethernet/IPv4/UDP frame.
///
/// * `ihl_words` — IPv4 header length in 32-bit words; anything over 5 adds that many option bytes.
/// * `payload` — the UDP payload.
/// * `trailer` — bytes appended AFTER the datagram, standing in for the FCS and the minimum-frame
///   padding a NIC reports as part of the received length. Non-zero by default in every caller that
///   is not deliberately testing the no-trailer case.
/// * `claimed_total` — what to put in the IPv4 `total_length` field; `None` means the true value.
#[allow(clippy::too_many_arguments)] // a test frame builder: each argument is one independently-varied header field
fn frame(
    ihl_words: u8,
    dst_ip: [u8; 4],
    proto: u8,
    ethertype: u16,
    dst_port: u16,
    payload: &[u8],
    trailer: usize,
    claimed_total: Option<u16>,
) -> Vec<u8> {
    let ip_hdr = ihl_words as usize * 4;
    let total = (ip_hdr + 8 + payload.len()) as u16;
    let mut f = Vec::new();
    f.extend_from_slice(&DST_MAC);
    f.extend_from_slice(&SRC_MAC);
    f.extend_from_slice(&ethertype.to_be_bytes());
    // ── IPv4 ──
    f.push(0x40 | ihl_words); // version 4, IHL
    f.push(0); // DSCP/ECN
    f.extend_from_slice(&claimed_total.unwrap_or(total).to_be_bytes());
    f.extend_from_slice(&[0, 0, 0, 0]); // id, flags/frag
    f.push(64); // TTL
    f.push(proto);
    f.extend_from_slice(&[0, 0]); // header checksum (not verified by udp_in)
    f.extend_from_slice(&THEIR_IP);
    f.extend_from_slice(&dst_ip);
    f.resize(14 + ip_hdr, 0xE0); // IPv4 options, if IHL > 5
    // ── UDP ──
    f.extend_from_slice(&4242u16.to_be_bytes()); // src port
    f.extend_from_slice(&dst_port.to_be_bytes());
    f.extend_from_slice(&((8 + payload.len()) as u16).to_be_bytes());
    f.extend_from_slice(&[0, 0]); // checksum (0 = not computed)
    f.extend_from_slice(payload);
    f.extend(core::iter::repeat_n(0xFC, trailer)); // FCS + minimum-frame padding
    f
}

/// The ordinary frame: IHL 5, our IP, UDP, :9999, a 6-byte payload, and a NIC trailer.
fn ok_frame(ihl: u8, payload: &[u8]) -> Vec<u8> {
    frame(ihl, OUR_IP, PROTO_UDP, 0x0800, 9999, payload, 22, None)
}

#[test]
fn a_datagram_addressed_to_us_yields_its_sender_and_its_payload_bounds() {
    let payload = b"HELLO!";
    for ihl in [5u8, 6, 7] {
        let f = ok_frame(ihl, payload);
        let u = udp_in(&f, Ipv4Addr::from(OUR_IP), 9999).expect("IHL {ihl} frame must parse");
        assert_eq!(u.src_mac, SRC_MAC, "IHL {ihl}: source MAC");
        assert_eq!(u.src_ip, Ipv4Addr::from(THEIR_IP), "IHL {ihl}: source IP");
        assert_eq!(u.src_port, 4242, "IHL {ihl}: source port");
        // THE WHOLE POINT: the bounds must name the payload and NOT the NIC's trailing bytes.
        assert_eq!(&f[u.start..u.end], payload, "IHL {ihl}: payload bounds");
        // And the start must move with the IPv4 options, which is what IHL 6 and 7 are here for.
        assert_eq!(u.start, 14 + ihl as usize * 4 + 8, "IHL {ihl}: payload offset");
    }
}

#[test]
fn the_nic_trailer_is_trimmed_and_a_frame_without_one_still_parses() {
    let payload = b"XY";
    // 22 trailing bytes: what a 60-byte minimum frame plus a 4-byte FCS looks like around a tiny
    // datagram. Without the trim these become payload.
    let padded = ok_frame(5, payload);
    let u = udp_in(&padded, Ipv4Addr::from(OUR_IP), 9999).unwrap();
    assert_eq!(u.end - u.start, 2, "the trailer must not be counted as payload");
    assert!(u.end < padded.len(), "and the frame really does have bytes past the datagram");

    // The degenerate shape, stated beside the real one rather than instead of it.
    let exact = frame(5, OUR_IP, PROTO_UDP, 0x0800, 9999, payload, 0, None);
    let u2 = udp_in(&exact, Ipv4Addr::from(OUR_IP), 9999).unwrap();
    assert_eq!(u2.end, exact.len());
    assert_eq!(&exact[u2.start..u2.end], payload);
}

#[test]
fn a_frame_shorter_than_its_claimed_length_is_refused_because_a_prefix_is_not_a_datagram() {
    let ours = Ipv4Addr::from(OUR_IP);
    // `total_length` is attacker-controlled. A header claiming 60,000 bytes must not produce bounds
    // past the slice — the caller indexes with them — and must not be quietly reinterpreted as a
    // smaller datagram either.
    let liar = frame(5, OUR_IP, PROTO_UDP, 0x0800, 9999, b"short", 0, Some(60_000));
    assert_eq!(udp_in(&liar, ours, 9999), None, "a claim past the frame must be refused");

    // ONE BYTE SHORT — the case that caught this. Truncating a real datagram by a single byte used
    // to parse and report a payload one byte short of what the sender sent; on the netboot port
    // that is what ML-DSA-87 would have been run over.
    let whole = frame(5, OUR_IP, PROTO_UDP, 0x0800, 9999, b"PAYLOAD!", 0, None);
    assert!(udp_in(&whole, ours, 9999).is_some(), "the whole frame must parse");
    assert_eq!(udp_in(&whole[..whole.len() - 1], ours, 9999), None, "one byte short must be refused");

    // And the trailer direction is UNAFFECTED: a frame LONGER than its claimed length is the normal
    // case (FCS + minimum-frame padding) and must still parse.
    let padded = frame(5, OUR_IP, PROTO_UDP, 0x0800, 9999, b"PAYLOAD!", 22, None);
    let u = udp_in(&padded, ours, 9999).expect("a padded frame is the ordinary frame");
    assert_eq!(&padded[u.start..u.end], b"PAYLOAD!");
}

#[test]
fn a_total_length_too_short_to_hold_the_headers_is_refused() {
    // Claimed total 20: the IPv4 header alone, leaving no room for the 8-byte UDP header. Believing
    // it would slice a UDP header out of bytes the sender did not say were one.
    let f = frame(5, OUR_IP, PROTO_UDP, 0x0800, 9999, b"payload", 0, Some(20));
    assert_eq!(udp_in(&f, Ipv4Addr::from(OUR_IP), 9999), None);
    // Exactly enough for the two headers and no payload IS accepted — a refusal that refused this
    // too would satisfy the assertion above and be wrong.
    let f2 = frame(5, OUR_IP, PROTO_UDP, 0x0800, 9999, b"", 4, None);
    let u = udp_in(&f2, Ipv4Addr::from(OUR_IP), 9999).expect("an empty datagram is a datagram");
    assert_eq!(u.start, u.end, "and its payload is empty");
}

#[test]
fn everything_it_is_supposed_to_refuse() {
    let ours = Ipv4Addr::from(OUR_IP);
    let p = b"data";
    // Not IPv4.
    assert_eq!(udp_in(&frame(5, OUR_IP, PROTO_UDP, 0x86DD, 9999, p, 4, None), ours, 9999), None);
    assert_eq!(udp_in(&frame(5, OUR_IP, PROTO_UDP, 0x0806, 9999, p, 4, None), ours, 9999), None);
    // Not UDP (TCP, ICMP).
    assert_eq!(udp_in(&frame(5, OUR_IP, 6, 0x0800, 9999, p, 4, None), ours, 9999), None);
    assert_eq!(udp_in(&frame(5, OUR_IP, 1, 0x0800, 9999, p, 4, None), ours, 9999), None);
    // Not addressed to us — including the broadcast address, which a receiver must not treat as its
    // own just because it arrived.
    assert_eq!(udp_in(&frame(5, [10, 0, 0, 1], PROTO_UDP, 0x0800, 9999, p, 4, None), ours, 9999), None);
    assert_eq!(udp_in(&frame(5, [255; 4], PROTO_UDP, 0x0800, 9999, p, 4, None), ours, 9999), None);
    // Right frame, wrong port — :9001 (netboot) and :9999 (command) must not answer each other's mail.
    let cmd = ok_frame(5, p);
    assert_eq!(udp_in(&cmd, ours, 9001), None, "a :9999 datagram is not a netboot packet");
    assert!(udp_in(&cmd, ours, 9999).is_some());
    // Truncated below the datagram: never a parse, never a panic. Above it, the missing bytes are
    // only the NIC trailer, so it MUST still parse — asserting `None` for every prefix would have
    // been a check that convicts a correct implementation, and it is what this test said first.
    let whole = ok_frame(5, p); // 14 eth + 20 ip + 8 udp + 4 payload + 22 trailer
    let datagram = 14 + 20 + 8 + p.len();
    assert!(datagram < whole.len(), "the fixture must actually carry a trailer");
    for n in 0..whole.len() {
        let got = udp_in(&whole[..n], ours, 9999);
        if n < datagram {
            assert_eq!(got, None, "a {n}-byte prefix is a truncated datagram and must not parse");
        } else {
            let u = got.unwrap_or_else(|| panic!("a {n}-byte frame carries a whole datagram"));
            assert_eq!(&whole[u.start..u.end], p, "a {n}-byte frame must still yield the payload");
        }
    }
}

#[test]
fn no_mutation_of_a_valid_frame_can_produce_bounds_outside_it() {
    // THE INVARIANT THE CALLERS DEPEND ON: they index the frame with `start..end`. Sweep every byte
    // of a valid frame through a set of hostile values and assert it on every accepted result —
    // rather than asserting it on the one frame somebody wrote down.
    //
    // The header bytes are the interesting ones (IHL, total_length, protocol, addresses, ports), so
    // the sweep covers the whole frame and the values are chosen to be maximal, minimal and
    // boundary rather than random: a fuzzer that never sets 0xFF never sets total_length to 65,535.
    let ours = Ipv4Addr::from(OUR_IP);
    let base = ok_frame(5, b"PAYLOAD!");
    let mut accepted = 0usize;
    let mut cases = 0usize;
    for i in 0..base.len() {
        for v in [0x00u8, 0x01, 0x05, 0x0F, 0x45, 0x7F, 0x80, 0xFE, 0xFF] {
            let mut f = base.clone();
            f[i] = v;
            cases += 1;
            if let Some(u) = udp_in(&f, ours, 9999) {
                accepted += 1;
                assert!(u.start <= u.end, "byte {i}={v:#04x}: start {} > end {}", u.start, u.end);
                assert!(u.end <= f.len(), "byte {i}={v:#04x}: end {} past frame {}", u.end, f.len());
                // The caller does exactly this; it must not panic.
                let _ = &f[u.start..u.end];
            }
        }
    }
    assert_eq!(cases, base.len() * 9, "DISCLOSED sweep size");
    // NON-VACUITY. A sweep in which everything was refused would satisfy every assertion above and
    // prove nothing at all — this is the positive control on the negative controls.
    assert!(accepted > 0, "the sweep accepted nothing: it proved nothing");
    assert!(accepted < cases, "the sweep refused nothing: the mutations reached no decision");
}

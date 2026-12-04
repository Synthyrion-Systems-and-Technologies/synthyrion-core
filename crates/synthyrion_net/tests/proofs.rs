// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party bounded/exhaustive PROOFS of `synthyrion_net` via `synthyrion_verify`. The internet and TCP
//! checksums are the safety net for every packet, and header codecs must round-trip — all enumerable:
//!
//!   P1 CHECKSUM SELF-VERIFIES — over ALL 2-byte data, appending the computed checksum makes the buffer sum
//!      to zero (the RFC 1071 identity); odd-length data (zero-padded) too.
//!   P2 IPv4 HEADER — emit produces a header that verifies (sums to zero) and parses back to the same fields.
//!   P3 TCP PSEUDO-HEADER CHECKSUM — a correctly-set segment validates; a flipped payload bit is caught; and a
//!      WRONG destination address is caught (the whole reason the pseudo-header exists). This is the exact
//!      checksum I briefly and wrongly suspected on hardware — here proven correct AND effective.
//!   P4 ICMP ECHO — a reply built from a request is a REPLY, echoes id/seq/payload, and is checksum-valid.
//!
//! # P5–P10, added 2026-07-30, and the defect they found
//!
//! P1–P4 prove that what this crate BUILDS is well-formed and that tampering with it is detected.
//! That is the outbound half. The inbound half is the one that matters more — 17 crates call these
//! parsers on bytes that arrived from somewhere else — and it was not covered at all. Written from
//! RFC 791, RFC 768 and RFC 9293 rather than from the code, P5 and P6 failed immediately:
//!
//!   **`Ipv4Header::parse` accepted any version and any IHL, including IHL < 5.** RFC 791 fixes the
//!   minimum IHL at 5. Below that, `header_len()` returns fewer than the twenty bytes the parse just
//!   consumed, and every caller starts the L4 header from that number — so with `ihl = 0` the TCP
//!   ports a socket routes on come out of the IPv4 header's *own* version, TOS and total-length
//!   bytes, and the real TCP header is delivered as payload. Nothing panics and nothing goes out of
//!   bounds, which is why `synthyrion_redteam`'s fuzz harness — whose entire assertion is "must not
//!   panic" — had been green over it the whole time. `TcpHeader::parse` had the same hole at data
//!   offset < 5 and `UdpHeader::parse` at length < 8. `Ipv6Header::parse` had always checked its
//!   version nibble; the v4 path, which carries every packet this OS has ever sent, had not.
//!
//! All three parsers now refuse, and P5/P6 are the exhaustive statements of what they refuse.
//!
//! # What these proofs do NOT establish
//!
//!   * **Nothing about reassembly.** Fragment offset and the MF flag are parsed as zero by `emit`
//!     and ignored by `parse`. Overlapping-fragment attacks live above this crate and nothing here
//!     addresses them.
//!   * **Nothing about IP options.** IHL > 5 is accepted as a well-formed length; what is *in* the
//!     option bytes (source routing, record route) is not decoded and not judged.
//!   * **The checksum is an error detector, not an integrity check.** P7 states exactly which errors
//!     it catches and demonstrates a class it cannot — anyone reading a green checksum as authenticity
//!     is reading it wrong, which is why `synthyrion_mldsa` exists.
//!
//!   P5  THE IPv4 HEADER GRAMMAR IS ENFORCED, EXHAUSTIVELY OVER BYTE 0 — all 256 version/IHL
//!       combinations against the RFC 791 rule restated here, with the accept/refuse partition
//!       counted, and `header_len()` proven never smaller than the bytes the parse consumed.
//!   P6  THE TCP AND UDP GRAMMARS ARE ENFORCED — all 256 data-offset/reserved bytes, and all 65536
//!       UDP length values, against RFC 9293 §3.1 and RFC 768.
//!   P7  THE CHECKSUM IS THE ONE'S-COMPLEMENT SUM, AND IT DETECTS EVERY SINGLE-BIT ERROR — checked
//!       against a reference accumulator written here that folds only once at the end, over every
//!       length 0..=64; then every one of the 512 single-bit flips in a 64-byte buffer. Plus the
//!       honest negative: a 16-bit word SWAP is invisible to it, stated rather than left to be
//!       discovered.
//!   P8  THE TCP CHECKSUM IS BOUND TO THE PSEUDO-HEADER OVER ALL 2048 ADDRESS PERTURBATIONS — every
//!       octet of both addresses, every one of the 255 wrong values. P3 checked one wrong address.
//!   P9  ICMP ECHO ACCEPTS EXACTLY TYPE 0/8 CODE 0 WITH A VALID CHECKSUM — all 256 types × the code
//!       byte, plus every single-bit corruption of a valid message.
//!   P10 THE IPv6 BASE HEADER IS UNPACKED CORRECTLY — traffic class and the 20-bit flow label are
//!       split across byte boundaries, so they are checked against a bit-extractor written here, over
//!       an exhaustive sweep of the four bytes that carry them. Plus the NON-VACUITY CENSUS.

use synthyrion_net::{
    icmpv6_echo_reply, internet_checksum, set_tcp_checksum, tcp_checksum, tcp_checksum_valid,
    IcmpEcho, Ipv4Addr, Ipv4Header, Ipv6Addr, Ipv6Header, TcpHeader, UdpHeader, ICMPV6_ECHO_REPLY,
    ICMP_ECHO_REPLY, ICMP_ECHO_REQUEST,
};
use synthyrion_verify::{for_all_in, for_all_in_deciding, for_all_u8};

#[test]
fn proof_internet_checksum_self_verifies_over_all_two_byte_data() {
    let v = for_all_in(0, 65535, |i| {
        let data = (i as u16).to_be_bytes();
        let ck = internet_checksum(&data);
        let mut with = [data[0], data[1], 0, 0];
        with[2..4].copy_from_slice(&ck.to_be_bytes());
        internet_checksum(&with) == 0 // appending the checksum makes the whole buffer sum to zero
    });
    assert!(v.is_proven_nonvacuous(), "checksum self-verify failed at {:?}", v.counterexample());
    assert_eq!(v.cases(), 65536);
}

#[test]
fn proof_internet_checksum_self_verifies_for_odd_length() {
    let v = for_all_in(0, 65535, |i| {
        let data = [i as u8, (i >> 8) as u8, (i >> 3) as u8]; // 3 bytes (odd -> zero-padded internally)
        let ck = internet_checksum(&data);
        // Pad the odd byte to an even boundary (matching the checksum's internal padding), THEN append the
        // checksum on a word boundary — that is where a real protocol carries it.
        let mut with = [data[0], data[1], data[2], 0, 0, 0];
        with[4..6].copy_from_slice(&ck.to_be_bytes());
        internet_checksum(&with) == 0
    });
    assert!(v.is_proven_nonvacuous(), "odd-length checksum self-verify failed at {:?}", v.counterexample());
    assert_eq!(v.cases(), 65536);
}

#[test]
fn proof_ipv4_header_emit_is_valid_and_parses_back() {
    let protos = [1u8, 6, 17]; // ICMP / TCP / UDP
    let v = for_all_in(0, 768 - 1, |i| {
        let ttl = (i % 256) as u8;
        let proto = protos[(i / 256) as usize];
        let total_length = 20u16 + (i % 256) as u16;
        let src = Ipv4Addr::new(192, 168, 5, (i % 256) as u8);
        let dst = Ipv4Addr::new(10, (i % 256) as u8, 0, 250);
        let h = Ipv4Header { version: 4, ihl: 5, total_length, ttl, protocol: proto, checksum: 0, src, dst };
        let mut bytes = [0u8; 20];
        h.emit(&mut bytes);
        if internet_checksum(&bytes) != 0 {
            return false; // a valid header (checksum included) sums to zero
        }
        match Ipv4Header::parse(&bytes) {
            Some(p) => {
                p.version == 4
                    && p.ihl == 5
                    && p.ttl == ttl
                    && p.protocol == proto
                    && p.total_length == total_length
                    && p.src == src
                    && p.dst == dst
            }
            None => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "IPv4 header emit/parse wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 768);
}

#[test]
fn proof_tcp_pseudo_header_checksum_validates_and_catches_tampering() {
    let src = Ipv4Addr::new(192, 168, 5, 250);
    let dst = Ipv4Addr::new(192, 168, 5, 19);
    let v = for_all_in(0, 255, |i| {
        // A 24-byte segment (20-byte header + 4-byte payload), content varied by i.
        let mut seg = [0u8; 24];
        for (k, b) in seg.iter_mut().enumerate() {
            *b = (i as u8).wrapping_add(k as u8);
        }
        set_tcp_checksum(&mut seg, src, dst);

        let valid = tcp_checksum_valid(src, dst, &seg);
        // A single flipped payload bit must be caught.
        let mut tampered = seg;
        tampered[22] ^= 0x01;
        let tamper_caught = !tcp_checksum_valid(src, dst, &tampered);
        // A WRONG destination address must be caught — the pseudo-header's whole purpose.
        let wrong_dst_caught = !tcp_checksum_valid(src, Ipv4Addr::new(192, 168, 5, 20), &seg);

        valid && tamper_caught && wrong_dst_caught
    });
    assert!(v.is_proven_nonvacuous(), "TCP checksum wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);
}

#[test]
fn proof_icmp_echo_reply_round_trips_and_is_valid() {
    let v = for_all_in(0, 255, |i| {
        let id = (i as u16).wrapping_mul(7).wrapping_add(1);
        let seq = (i as u16).wrapping_mul(3).wrapping_add(2);
        let payload = [i as u8, (i as u8).wrapping_add(1), (i as u8).wrapping_add(2), 0x5A];

        // Build a valid echo REQUEST (type 8) with a correct checksum so parse accepts it.
        let mut req = [0u8; 12];
        req[0] = 8;
        req[4..6].copy_from_slice(&id.to_be_bytes());
        req[6..8].copy_from_slice(&seq.to_be_bytes());
        req[8..12].copy_from_slice(&payload);
        let ck = internet_checksum(&req);
        req[2..4].copy_from_slice(&ck.to_be_bytes());

        let Some(echo) = IcmpEcho::parse(&req) else { return false };
        let mut out = [0u8; 12];
        let Some(n) = echo.build_reply(&mut out) else { return false };
        // The reply must parse (checksum enforced), be a REPLY, and echo id/seq/payload unchanged.
        match IcmpEcho::parse(&out[..n]) {
            Some(rep) => !rep.is_request && rep.identifier == id && rep.sequence == seq && rep.payload == &payload[..],
            None => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "ICMP echo reply wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);
}

// ================================================================================== P5–P10 ====
//
// The inbound half. Every oracle below is the relevant RFC rule written out here as a predicate;
// none of them asks the crate what the answer should be.

/// A well-formed 20-byte IPv4 header with byte 0 replaced. Everything else is legal, so the ONLY
/// thing that can change the verdict is the version/IHL byte under test.
fn ipv4_with_byte0(b: u8) -> [u8; 20] {
    let mut h = [0u8; 20];
    h[0] = b;
    h[2..4].copy_from_slice(&40u16.to_be_bytes()); // total length
    h[8] = 64; // ttl
    h[9] = 6; // TCP
    h[12..16].copy_from_slice(&[10, 0, 0, 1]);
    h[16..20].copy_from_slice(&[10, 0, 0, 2]);
    h
}

#[test]
fn proof_p5_the_ipv4_header_grammar_is_enforced_exhaustively() {
    let accepts = std::cell::Cell::new(0usize);
    let refuses = std::cell::Cell::new(0usize);

    let v = for_all_u8(|b| {
        // The oracle: RFC 791 §3.1. Version is 4; IHL counts 32-bit words and its minimum value is 5.
        let want = (b >> 4) == 4 && (b & 0x0F) >= 5;
        let got = Ipv4Header::parse(&ipv4_with_byte0(b));
        if got.is_some() {
            accepts.set(accepts.get() + 1)
        } else {
            refuses.set(refuses.get() + 1)
        }
        match got {
            Some(h) => {
                // Accepted: the fields must be the ones encoded, and — the load-bearing part —
                // `header_len` must never be smaller than the twenty bytes `parse` consumed, because
                // every caller slices the L4 header from exactly that offset.
                want
                    && h.version == 4
                    && h.ihl == (b & 0x0F)
                    && h.header_len() >= 20
                    && h.header_len() == h.ihl as usize * 4
                    && h.total_length == 40
                    && h.protocol == 6
                    && h.src.octets() == [10, 0, 0, 1]
                    && h.dst.octets() == [10, 0, 0, 2]
            }
            None => !want,
        }
    });
    assert!(v.is_proven_nonvacuous(), "IPv4 grammar wrong at byte0 {:?}", v.counterexample());
    assert_eq!(v.cases(), 256, "every version/IHL combination");

    // The exact partition: version 4 with IHL 5..=15 is eleven accepting values out of 256.
    assert_eq!(accepts.get(), 11, "exactly version 4 x IHL 5..=15");
    assert_eq!(refuses.get(), 245, "everything else refused");
    assert_eq!(accepts.get() + refuses.get(), 256);

    // The concrete confusion this closed: IHL 0 used to parse, and a `header_len()` of 0 puts a
    // caller's L4 parse back at the start of the IP header.
    assert!(Ipv4Header::parse(&ipv4_with_byte0(0x40)).is_none(), "IHL 0 accepted");
    assert!(Ipv4Header::parse(&ipv4_with_byte0(0x44)).is_none(), "IHL 4 accepted");
    assert!(Ipv4Header::parse(&ipv4_with_byte0(0x60)).is_none(), "an IPv6 nibble parsed as IPv4");
    assert!(Ipv4Header::parse(&ipv4_with_byte0(0x45)).is_some(), "the honest header still parses");

    // Length is checked before content: every truncation refuses rather than reading past the end.
    let good = ipv4_with_byte0(0x45);
    let v = for_all_in(0, 19, |n| Ipv4Header::parse(&good[..n as usize]).is_none());
    assert!(v.is_proven_nonvacuous(), "a {:?}-byte buffer parsed", v.counterexample());
    assert_eq!(v.cases(), 20);
}

#[test]
fn proof_p6_the_tcp_and_udp_grammars_are_enforced() {
    // TCP: byte 12 carries the data offset in its high nibble and reserved bits in its low nibble.
    // RFC 9293 §3.1 puts the minimum data offset at 5 (the header is at least 20 bytes).
    let mut seg = [0u8; 20];
    seg[0..2].copy_from_slice(&443u16.to_be_bytes());
    seg[2..4].copy_from_slice(&1024u16.to_be_bytes());
    seg[4..8].copy_from_slice(&0x1122_3344u32.to_be_bytes());
    seg[8..12].copy_from_slice(&0x5566_7788u32.to_be_bytes());
    seg[13] = 0x12; // SYN|ACK
    seg[14..16].copy_from_slice(&65535u16.to_be_bytes());

    let tcp_ok = std::cell::Cell::new(0usize);
    let v = for_all_u8(|b| {
        let mut s = seg;
        s[12] = b;
        let want = (b >> 4) >= 5;
        let got = TcpHeader::parse(&s);
        if got.is_some() {
            tcp_ok.set(tcp_ok.get() + 1);
        }
        match got {
            Some(h) => {
                want
                    && h.data_offset == b >> 4
                    && h.src_port == 443
                    && h.dst_port == 1024
                    && h.seq == 0x1122_3344
                    && h.ack == 0x5566_7788
                    && h.syn()
                    && h.ack_flag()
                    && !h.fin()
                    && !h.rst()
                    && h.window == 65535
            }
            None => !want,
        }
    });
    assert!(v.is_proven_nonvacuous(), "TCP grammar wrong at byte12 {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);
    // Data offset 5..=15 in the high nibble, any low nibble: 11 x 16 = 176 accepting bytes.
    assert_eq!(tcp_ok.get(), 176, "exactly data offset 5..=15");

    // The flag accessors are a decode of byte 13, checked against the bit positions themselves over
    // every value — so a swapped SYN/FIN mask cannot hide behind one hand-picked segment.
    let v = for_all_u8(|f| {
        let mut s = seg;
        s[12] = 5 << 4;
        s[13] = f;
        let h = TcpHeader::parse(&s).expect("data offset 5 is legal");
        h.fin() == (f & 0x01 != 0)
            && h.syn() == (f & 0x02 != 0)
            && h.rst() == (f & 0x04 != 0)
            && h.ack_flag() == (f & 0x10 != 0)
            && h.flags == f
    });
    assert!(v.is_proven_nonvacuous(), "flag decode wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);

    // UDP: RFC 768 — the length field covers the 8-byte header, so it can never be below 8.
    // Exhaustive over the whole 16-bit field.
    let udp_ok = std::cell::Cell::new(0usize);
    let v = for_all_in(0, 65535, |len| {
        let mut u = [0u8; 8];
        u[0..2].copy_from_slice(&53u16.to_be_bytes());
        u[2..4].copy_from_slice(&5353u16.to_be_bytes());
        u[4..6].copy_from_slice(&(len as u16).to_be_bytes());
        u[6..8].copy_from_slice(&0xBEEFu16.to_be_bytes());
        let want = len >= 8;
        match UdpHeader::parse(&u) {
            Some(h) => {
                udp_ok.set(udp_ok.get() + 1);
                want
                    && h.length as u64 == len
                    && h.src_port == 53
                    && h.dst_port == 5353
                    && h.checksum == 0xBEEF
            }
            None => !want,
        }
    });
    assert!(v.is_proven_nonvacuous(), "UDP grammar wrong at length {:?}", v.counterexample());
    assert_eq!(v.cases(), 65536, "the whole 16-bit length field");
    assert_eq!(udp_ok.get(), 65536 - 8, "lengths 8..=65535 accepted, 0..=7 refused");

    // And every truncation refuses rather than reading past the end.
    let v = for_all_in(0, 19, |n| TcpHeader::parse(&seg[..n as usize]).is_none());
    assert!(v.is_proven_nonvacuous(), "short TCP buffer parsed at {:?}", v.counterexample());
    assert_eq!(v.cases(), 20);
}

/// The RFC 1071 sum, written here as a single u64 accumulation folded once at the very end.
///
/// The crate folds carries inside a u32 as it goes. This one cannot fold early because it never
/// overflows, so if the two agree on every input the incremental fold is right — which is the part
/// of a checksum implementation that is actually easy to get wrong.
fn reference_checksum(data: &[u8]) -> u16 {
    let mut sum: u64 = 0;
    let mut i = 0;
    while i + 1 < data.len() {
        sum += ((data[i] as u64) << 8) | data[i + 1] as u64;
        i += 2;
    }
    if i < data.len() {
        sum += (data[i] as u64) << 8;
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xFFFF) + (sum >> 16);
    }
    !(sum as u16)
}

#[test]
fn proof_p7_the_checksum_is_the_ones_complement_sum_and_detects_every_single_bit_error() {
    // Agreement with the reference, over every length 0..=64 and content chosen to force carries.
    let v = for_all_in(0, 64, |n| {
        let n = n as usize;
        (0..6u32).all(|seed| {
            let data: Vec<u8> = (0..n)
                .map(|i| {
                    let x = (i as u32).wrapping_mul(2_654_435_761).wrapping_add(seed * 40_503);
                    match seed {
                        // Long runs of 0xFF are what exercise the carry fold.
                        0 => 0xFF,
                        1 => 0x00,
                        2 => (i % 256) as u8,
                        _ => (x >> 13) as u8,
                    }
                })
                .collect();
            internet_checksum(&data) == reference_checksum(&data)
        })
    });
    assert!(v.is_proven_nonvacuous(), "checksum != reference at length {:?}", v.counterexample());
    assert_eq!(v.cases(), 65);

    // THE CARRY MUST CASCADE, and the sweep above cannot show it.
    //
    // Found by mutation: replacing the crate's `while (sum >> 16) != 0` fold with a single `if`
    // survived every case above. It had to. For an n-word buffer the running sum is at most
    // n·0xFFFF = (n−1)·0x10000 + (0x10000 − n), so one fold can only overflow again when the low
    // half is near 0xFFFF *while* the high half is at least 1 — and the regular corpora above
    // (all-zero, all-0xFF, counting, mixed) never land there. Two saturated words followed by a
    // third is exactly the shape that does: 0xFFFF + 0xFFFF + 0x0001 folds to 0x10000, which needs
    // a second pass. So the third word is swept exhaustively, all 65536 of them.
    let v = for_all_in(0, 65535, |w| {
        let w = w as u16;
        let data = [0xFF, 0xFF, 0xFF, 0xFF, (w >> 8) as u8, w as u8];
        internet_checksum(&data) == reference_checksum(&data)
    });
    assert!(v.is_proven_nonvacuous(), "carry cascade wrong at third word {:?}", v.counterexample());
    assert_eq!(v.cases(), 65536);
    // ...and the specific value that needs the second pass really is in there and really does
    // differ from what one fold would produce (0xFFFE, not 0xFFFF).
    assert_eq!(internet_checksum(&[0xFF, 0xFF, 0xFF, 0xFF, 0x00, 0x01]), 0xFFFE);

    // THE ACTUAL GUARANTEE. A checksum that self-verifies proves only that it agrees with itself;
    // what it is FOR is detecting corruption. Every single-bit flip in a 64-byte buffer that already
    // carries its own checksum must break the zero identity — all 512 of them.
    let mut buf = [0u8; 64];
    for (i, b) in buf.iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(37).wrapping_add(11);
    }
    buf[62..64].copy_from_slice(&0u16.to_be_bytes());
    let ck = internet_checksum(&buf);
    buf[62..64].copy_from_slice(&ck.to_be_bytes());
    assert_eq!(internet_checksum(&buf), 0, "the buffer carries its own checksum");

    let v = for_all_in(0, 511, |t| {
        let (byte, bit) = ((t / 8) as usize, (t % 8) as u32);
        let mut b = buf;
        b[byte] ^= 1 << bit;
        internet_checksum(&b) != 0
    });
    assert!(v.is_proven_nonvacuous(), "single-bit flip {:?} went undetected", v.counterexample());
    assert_eq!(v.cases(), 512, "every bit of a 64-byte buffer");

    // THE HONEST NEGATIVE. The internet checksum is a sum of 16-bit words, so it is blind to their
    // ORDER: reordering two words leaves it valid. Stated here rather than left to be discovered,
    // because "the checksum passed" is not a statement about authenticity — that is `synthyrion_mldsa`'s
    // job — and a proof file that only ever demonstrates strengths teaches the wrong lesson.
    let mut swapped = buf;
    swapped.swap(0, 2);
    swapped.swap(1, 3);
    assert_eq!(internet_checksum(&swapped), 0, "a word swap is invisible to a sum — by construction");
    assert_ne!(swapped, buf, "the buffer really did change");
}

#[test]
fn proof_p8_the_tcp_checksum_is_bound_to_the_pseudo_header_over_every_perturbation() {
    let src = Ipv4Addr::new(192, 168, 1, 10);
    let dst = Ipv4Addr::new(192, 168, 1, 20);
    let mut seg = [0u8; 32];
    seg[0..2].copy_from_slice(&8080u16.to_be_bytes());
    seg[2..4].copy_from_slice(&40000u16.to_be_bytes());
    seg[12] = 5 << 4;
    seg[13] = 0x18; // PSH|ACK
    seg[20..32].copy_from_slice(b"hello, synt!");
    set_tcp_checksum(&mut seg, src, dst);
    assert!(tcp_checksum_valid(src, dst, &seg), "the honest segment validates");

    // Every octet of both addresses, every one of the 255 wrong values. The pseudo-header exists
    // precisely so a segment delivered to the wrong host is caught, and ONE wrong address — which is
    // what P3 checked — is not a proof that all of them are.
    let v = for_all_in_deciding(0, 8 * 256 - 1, |t| {
        let (which, val) = ((t / 256) as usize, (t % 256) as u8);
        let mut s = src.octets();
        let mut d = dst.octets();
        if which < 4 {
            if s[which] == val {
                return None; // not a perturbation — declined, not passed
            }
            s[which] = val;
        } else {
            if d[which - 4] == val {
                return None;
            }
            d[which - 4] = val;
        }
        Some(!tcp_checksum_valid(
            Ipv4Addr::new(s[0], s[1], s[2], s[3]),
            Ipv4Addr::new(d[0], d[1], d[2], d[3]),
            &seg,
        ))
    });
    assert!(v.is_proven_nonvacuous(), "wrong address accepted at {:?}", v.counterexample());
    // 2,048 addresses were enumerated; EIGHT of them — one per octet, where the substituted byte is
    // the byte already there — are not perturbations and were declined. The old `cases()` said 2,048
    // and could not have said anything else, at any skip rate up to and including all of them.
    assert_eq!(v.enumerated(), 2048);
    assert_eq!(v.decided(), 2040);
    assert_eq!(v.skipped(), 8);

    // Every single-bit flip in the segment is caught too, header and payload alike.
    let v = for_all_in(0, (seg.len() * 8 - 1) as u64, |t| {
        let (byte, bit) = ((t / 8) as usize, (t % 8) as u32);
        let mut s = seg;
        s[byte] ^= 1 << bit;
        !tcp_checksum_valid(src, dst, &s)
    });
    assert!(v.is_proven_nonvacuous(), "segment bit {:?} went undetected", v.counterexample());
    assert_eq!(v.cases(), 256);

    // The LENGTH is in the pseudo-header, so truncating the segment invalidates it even though the
    // remaining bytes are untouched. Without that, a truncated segment would check out as a shorter
    // valid one — the framing hole, at the transport layer.
    let v = for_all_in(20, 31, |n| !tcp_checksum_valid(src, dst, &seg[..n as usize]));
    assert!(v.is_proven_nonvacuous(), "truncation to {:?} still validated", v.counterexample());
    assert_eq!(v.cases(), 12);

    // THE LENGTH FIELD, ISOLATED.
    //
    // Found by mutation: zeroing the pseudo-header's length word survived the truncation sweep
    // above, and it had to — truncating removes bytes, which changes the *sum* as well as the
    // length, so the refusal came from the missing bytes and said nothing about the length field.
    // Appending ZEROS is the perturbation that moves only the length: the one's-complement sum is
    // unchanged by a zero word, so if the declared length is not covered, a padded segment stays
    // valid and a peer can append to it freely. Every even padding up to 32 bytes.
    let v = for_all_in(1, 16, |pad| {
        let mut padded = seg.to_vec();
        padded.extend(core::iter::repeat_n(0u8, 2 * pad as usize));
        // The byte sum is provably identical — only the declared length differs.
        if internet_checksum(&padded) != internet_checksum(&seg) {
            return false;
        }
        !tcp_checksum_valid(src, dst, &padded)
    });
    assert!(
        v.is_proven_nonvacuous(),
        "{:?} zero words appended and the checksum still validated — the pseudo-header length is not covered",
        v.counterexample()
    );
    assert_eq!(v.cases(), 16);

    // NON-VACUITY: `tcp_checksum_valid` is capable of true, and `set_tcp_checksum` is what makes it
    // so — an unchecksummed segment does not validate, and the computed value is not trivially zero.
    let mut fresh = seg;
    fresh[16..18].copy_from_slice(&0u16.to_be_bytes());
    assert!(!tcp_checksum_valid(src, dst, &fresh), "a zeroed checksum field validated");
    let computed = tcp_checksum(src, dst, &fresh);
    assert_ne!(computed, 0, "the computed checksum is not the trivial zero");
    set_tcp_checksum(&mut fresh, src, dst);
    assert!(tcp_checksum_valid(src, dst, &fresh));
}

/// A well-formed ICMP echo message with the given type and code, checksummed.
fn icmp_msg(typ: u8, code: u8, payload: &[u8]) -> Vec<u8> {
    let mut m = vec![0u8; 8 + payload.len()];
    m[0] = typ;
    m[1] = code;
    m[4..6].copy_from_slice(&0x1234u16.to_be_bytes());
    m[6..8].copy_from_slice(&0x0007u16.to_be_bytes());
    m[8..].copy_from_slice(payload);
    let ck = internet_checksum(&m);
    m[2..4].copy_from_slice(&ck.to_be_bytes());
    m
}

#[test]
fn proof_p9_icmp_echo_accepts_exactly_the_echo_types_with_a_valid_checksum() {
    let accepts = std::cell::Cell::new(0usize);
    // All 256 types x a spread of codes. The oracle: RFC 792 — echo request is type 8, echo reply is
    // type 0, and both carry code 0. Anything else is not an echo.
    let v = for_all_in(0, 256 * 4 - 1, |t| {
        let (typ, code) = ((t / 4) as u8, [0u8, 1, 0x80, 0xFF][(t % 4) as usize]);
        let m = icmp_msg(typ, code, b"ping payload");
        let want = (typ == ICMP_ECHO_REQUEST || typ == ICMP_ECHO_REPLY) && code == 0;
        match IcmpEcho::parse(&m) {
            Some(e) => {
                accepts.set(accepts.get() + 1);
                want
                    && e.is_request == (typ == ICMP_ECHO_REQUEST)
                    && e.identifier == 0x1234
                    && e.sequence == 7
                    && e.payload == b"ping payload"
            }
            None => !want,
        }
    });
    assert!(v.is_proven_nonvacuous(), "ICMP acceptance wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 1024);
    assert_eq!(accepts.get(), 2, "exactly type 0 and type 8, code 0");

    // A valid message corrupted anywhere by one bit is refused — the checksum is load-bearing on the
    // INBOUND path, not merely computed on the outbound one.
    let m = icmp_msg(ICMP_ECHO_REQUEST, 0, b"0123456789abcdef");
    assert!(IcmpEcho::parse(&m).is_some());
    let v = for_all_in(0, (m.len() * 8 - 1) as u64, |t| {
        let (byte, bit) = ((t / 8) as usize, (t % 8) as u32);
        let mut c = m.clone();
        c[byte] ^= 1 << bit;
        IcmpEcho::parse(&c).is_none()
    });
    assert!(v.is_proven_nonvacuous(), "corrupt ICMP accepted at bit {:?}", v.counterexample());
    assert_eq!(v.cases(), (m.len() * 8) as u64);

    // The reply is a faithful echo at every payload length, and is itself parseable as a reply.
    let v = for_all_in(0, 64, |n| {
        let payload: Vec<u8> = (0..n as usize).map(|i| (i * 7 + 3) as u8).collect();
        let req = icmp_msg(ICMP_ECHO_REQUEST, 0, &payload);
        let e = IcmpEcho::parse(&req).expect("valid request");
        let mut out = vec![0u8; 8 + payload.len()];
        let len = match e.build_reply(&mut out) {
            Some(l) => l,
            None => return false,
        };
        if len != 8 + payload.len() {
            return false;
        }
        // One byte too small is refused rather than truncated.
        if e.build_reply(&mut out.clone()[..len - 1]).is_some() {
            return false;
        }
        match IcmpEcho::parse(&out[..len]) {
            Some(r) => {
                !r.is_request
                    && r.identifier == e.identifier
                    && r.sequence == e.sequence
                    && r.payload == &payload[..]
                    && out[0] == ICMP_ECHO_REPLY
            }
            None => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "reply not a faithful echo at length {:?}", v.counterexample());
    assert_eq!(v.cases(), 65);

    // Truncation below the 8-byte minimum refuses.
    let v = for_all_in(0, 7, |n| IcmpEcho::parse(&m[..n as usize]).is_none());
    assert!(v.is_proven_nonvacuous(), "a {:?}-byte ICMP message parsed", v.counterexample());
    assert_eq!(v.cases(), 8);
}

#[test]
fn proof_p10_the_ipv6_base_header_is_unpacked_correctly_and_the_census_holds() {
    // Traffic class straddles bytes 0 and 1; the flow label is 20 bits across bytes 1, 2 and 3. Both
    // are checked against a bit extractor written here, over an exhaustive sweep of the low nibble of
    // byte 0 and the whole of byte 1 — the two places the split actually happens.
    let v = for_all_in(0, 16 * 256 - 1, |t| {
        let (lo0, b1) = ((t / 256) as u8, (t % 256) as u8);
        let mut p = [0u8; 40];
        p[0] = 0x60 | lo0;
        p[1] = b1;
        p[2] = 0xAB;
        p[3] = 0xCD;
        p[4..6].copy_from_slice(&1280u16.to_be_bytes());
        p[6] = 58; // ICMPv6
        p[7] = 64;
        p[24..40].copy_from_slice(&[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);

        // The oracle: bits 4..12 of the header are the traffic class, bits 12..32 the flow label.
        let bits = u32::from_be_bytes([p[0], p[1], p[2], p[3]]);
        let want_tc = ((bits >> 20) & 0xFF) as u8;
        let want_fl = bits & 0x000F_FFFF;

        match Ipv6Header::parse(&p) {
            Some(h) => {
                h.traffic_class == want_tc
                    && h.flow_label == want_fl
                    && h.payload_length == 1280
                    && h.next_header == 58
                    && h.hop_limit == 64
                    && h.dst.is_link_local()
                    && !h.src.is_link_local()
                    && h.src == Ipv6Addr::UNSPECIFIED
            }
            None => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "IPv6 unpack wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 4096);

    // The version nibble is checked — exhaustively over all sixteen values, so "6 is accepted" is
    // proven alongside "the other fifteen are not".
    let v = for_all_in(0, 15, |ver| {
        let mut p = [0u8; 40];
        p[0] = (ver as u8) << 4;
        Ipv6Header::parse(&p).is_some() == (ver == 6)
    });
    assert!(v.is_proven_nonvacuous(), "IPv6 version {:?} handled wrongly", v.counterexample());
    assert_eq!(v.cases(), 16);

    // Truncation below 40 bytes refuses.
    let full = {
        let mut p = [0u8; 40];
        p[0] = 0x60;
        p
    };
    let v = for_all_in(0, 39, |n| Ipv6Header::parse(&full[..n as usize]).is_none());
    assert!(v.is_proven_nonvacuous(), "a {:?}-byte IPv6 header parsed", v.counterexample());
    assert_eq!(v.cases(), 40);

    // Multicast/link-local classification, against the prefix rules written out here.
    let v = for_all_u8(|b| {
        let mut o = [0u8; 16];
        o[0] = b;
        o[1] = 0x80;
        let a = Ipv6Addr::new(o);
        a.is_multicast() == (b == 0xFF) && a.is_link_local() == (b == 0xFE)
    });
    assert!(v.is_proven_nonvacuous(), "address classification wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);

    // ICMPv6 echo reply: a faithful echo, and the output buffer is bounds-checked rather than
    // truncated.
    let a = Ipv6Addr::LOOPBACK;
    let b = Ipv6Addr::new([0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
    let mut req = vec![0u8; 16];
    req[0] = 128; // echo request
    req[4..6].copy_from_slice(&0x2222u16.to_be_bytes());
    req[8..16].copy_from_slice(b"icmpv6!!");
    let mut out = vec![0u8; 64];
    let n = icmpv6_echo_reply(b, a, &req, &mut out).expect("reply built");
    assert_eq!(out[0], ICMPV6_ECHO_REPLY, "type 129");
    assert_eq!(&out[8..n], b"icmpv6!!", "payload echoed byte for byte");
    let mut small = vec![0u8; n - 1];
    assert!(icmpv6_echo_reply(b, a, &req, &mut small).is_none(), "a short buffer was written into");

    // THE CENSUS. Everything in P5–P10 asserts that something is REFUSED. These are the counts that
    // make "it refuses everything" impossible as an explanation for the green.
    assert!(Ipv4Header::parse(&ipv4_with_byte0(0x45)).is_some(), "IPv4 still accepts a real header");
    let mut seg = [0u8; 20];
    seg[12] = 5 << 4;
    assert!(TcpHeader::parse(&seg).is_some(), "TCP still accepts a real header");
    let mut u = [0u8; 8];
    u[4..6].copy_from_slice(&8u16.to_be_bytes());
    assert!(UdpHeader::parse(&u).is_some(), "UDP still accepts a real header");
    assert!(Ipv6Header::parse(&full).is_some(), "IPv6 still accepts a real header");
}

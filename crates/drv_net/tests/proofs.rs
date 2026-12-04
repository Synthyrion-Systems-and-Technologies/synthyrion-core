// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `drv_net` (virtio-net header codec + bounded TX/RX frame rings),
//! engine-driven via `synthyrion_verify::for_all*`. Every domain is DISCLOSED as an exact count and every
//! boundary ANCHORED.
//!
//! # What the crate's 32 tests could not see, measured before this file was written
//!
//! The fixture audit counted the draws across all 32 tests (27 unit + 3 old proofs + 1 connection
//! + 1 grouping):
//!
//! | shared fixture | tests drawing on it | what it can NEVER produce |
//! |---|---|---|
//! | `hdr()` — every field non-zero, `flags` = `NEEDS_CSUM` ONLY | 3 of 3 old proofs + 7 of 27 unit | a header with any OTHER flag bit set; any field whose byte order is symmetric under the wrong endianness |
//! | `NetQueues::new(n)` with **n in {1, 2, 4, 8}** — 4 literal capacities, 6 call sites | 6 of 32 | **capacity 0** — a ring that must accept NOTHING |
//! | `parse` given exactly `HDR_LEN` (12) or `HDR_LEN - 1` (11) | 3 of 32 | any length other than 11 or 12: the boundary is anchored on ONE side only |
//!
//! **The prediction, written in advance, then MEASURED (PART XII P12.3, probe D):** changing the
//! ring bound from `len >= capacity` to `capacity > 0 && len >= capacity` — so a **capacity-0 ring
//! becomes UNBOUNDED** — left **all 32 tests GREEN**. That is an unbounded memory path in a NIC
//! driver's receive ring, reachable from the wire, and the whole suite was structurally unable to
//! express it because no fixture ever built a zero-capacity ring.
//!
//! (The cruder form of the same probe — flipping `>=` to `>`, a plain off-by-one — WAS caught by a
//! unit test. Reported because the difference is the finding: the suite pins the bound's SHAPE at
//! the capacities it constructs and says nothing at the capacity it does not.)
//!
//! # The proofs
//!
//! * P1 — the header round-trips over a closed enumeration that varies EVERY field independently,
//!   including the byte-order-sensitive ones, and is byte-exact against an INDEPENDENT little-endian
//!   oracle. 8 fields x their boundary values, disclosed.
//! * P2 — `parse` accepts exactly the lengths >= 12: the complete 0..=32 length domain (33 cells)
//!   with BOTH sides of the boundary anchored, and a longer buffer parsing the same 12-byte prefix.
//! * P3 — `needs_csum` is exactly bit 0 of `flags`, over the COMPLETE 256-value flag domain.
//! * P4 — `frame_with_hdr` prepends exactly the header and preserves the payload byte-for-byte,
//!   over 33 payload lengths including empty.
//! * P5 — the ring bound is exactly `capacity`, over the COMPLETE capacity domain 0..=16 x an
//!   overshoot, with **capacity 0 included** — closes the probe-D blind spot.
//! * P6 — TX and RX are INDEPENDENT rings: filling one never affects the other, over all 17
//!   capacities. A single shared queue would satisfy every FIFO test in the crate.
//! * P7 — FIFO order is exact over a 0..=16 length domain, checked as a SEQUENCE not a count.
//! * P8 — DROP IS NON-DESTRUCTIVE: a refused frame leaves the ring's existing contents and length
//!   untouched. `assert!(!queue_tx(f))` alone is satisfied by a ring that cleared itself.
//!
//! T5 is NOT ATTEMPTED: the domain is `Vec<u8>` frames and ring states, not a scalar `u64` interval,
//! so it is out of range for an interval interpreter over scalar `u64` — written as tier-4 closed
//! enumerations with disclosed counts rather than an `Unknown` dressed as coverage.

use synthyrion_verify::for_all;
use drv_net::{
    NetQueues, VirtioNetHdr, VIRTIO_NET_HDR_F_DATA_VALID, VIRTIO_NET_HDR_F_NEEDS_CSUM,
    VIRTIO_NET_HDR_LEN,
};

/// An INDEPENDENT little-endian serialiser, written from the doc's stated layout (lib.rs:41-44:
/// `flags`(1) + `gso_type`(1) + `hdr_len`(2) + `gso_size`(2) + `csum_start`(2) + `csum_offset`(2) +
/// `num_buffers`(2)), NOT by calling the subject. WD-10.3: if the oracle were `to_bytes` itself the
/// two would agree under any byte order whatever.
fn oracle_bytes(h: &VirtioNetHdr) -> [u8; 12] {
    let mut o = [0u8; 12];
    o[0] = h.flags;
    o[1] = h.gso_type;
    // Little-endian by hand: low byte first. A big-endian subject disagrees here immediately.
    o[2] = (h.hdr_len & 0xFF) as u8;
    o[3] = (h.hdr_len >> 8) as u8;
    o[4] = (h.gso_size & 0xFF) as u8;
    o[5] = (h.gso_size >> 8) as u8;
    o[6] = (h.csum_start & 0xFF) as u8;
    o[7] = (h.csum_start >> 8) as u8;
    o[8] = (h.csum_offset & 0xFF) as u8;
    o[9] = (h.csum_offset >> 8) as u8;
    o[10] = (h.num_buffers & 0xFF) as u8;
    o[11] = (h.num_buffers >> 8) as u8;
    o
}

/// Headers that vary each field INDEPENDENTLY, with byte-order-revealing values.
///
/// The crate's `hdr()` fixture uses values like `0x0102` whose bytes differ — good — but it is ONE
/// header. Here each field is moved on its own so a defect in one field's offset cannot be masked
/// by another field's value, and asymmetric values (`0x00FF`, `0xFF00`) make a byte swap visible.
fn header_corpus() -> Vec<VirtioNetHdr> {
    let base = VirtioNetHdr::default();
    let mut v = vec![base];
    for flags in [0u8, 1, 2, 3, 0x80, 0xFF] {
        v.push(VirtioNetHdr { flags, ..base });
    }
    for gso_type in [0u8, 1, 3, 4, 0xFF] {
        v.push(VirtioNetHdr { gso_type, ..base });
    }
    for x in [0u16, 1, 0x00FF, 0xFF00, 0x0102, 0xFFFF] {
        v.push(VirtioNetHdr { hdr_len: x, ..base });
        v.push(VirtioNetHdr { gso_size: x, ..base });
        v.push(VirtioNetHdr { csum_start: x, ..base });
        v.push(VirtioNetHdr { csum_offset: x, ..base });
        v.push(VirtioNetHdr { num_buffers: x, ..base });
    }
    // And one with EVERY field simultaneously non-zero and distinct, so a field-swap defect that
    // survives the single-field sweeps (because the other fields are 0 and therefore equal) is
    // still caught.
    v.push(VirtioNetHdr {
        flags: 0x01,
        gso_type: 0x04,
        hdr_len: 0x1122,
        gso_size: 0x3344,
        csum_start: 0x5566,
        csum_offset: 0x7788,
        num_buffers: 0x99AA,
    });
    v
}

// ═══════════════════════════════════════════════════════════════════════════════════════════════
// P0 — THE FIXTURE ITSELF (WD-7.4).
// ═══════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn p0_the_header_corpus_is_the_size_it_claims_and_every_field_is_actually_varied() {
    let corpus = header_corpus();
    // DISCLOSED: 1 default + 6 flags + 5 gso_type + 6 values x 5 u16 fields (30) + 1 all-distinct.
    assert_eq!(corpus.len(), 43, "DISCLOSED DENOMINATOR: 43 headers in the corpus");

    // Each field must take at least 3 DISTINCT values across the corpus, or a sweep over it could
    // be green because that field never moved — the fixture-audit defect, applied to my own fixture.
    let distinct = |f: fn(&VirtioNetHdr) -> u64| {
        let mut vals: Vec<u64> = corpus.iter().map(f).collect();
        vals.sort_unstable();
        vals.dedup();
        vals.len()
    };
    assert!(distinct(|h| h.flags as u64) >= 3, "flags must vary");
    assert!(distinct(|h| h.gso_type as u64) >= 3, "gso_type must vary");
    assert!(distinct(|h| h.hdr_len as u64) >= 3, "hdr_len must vary");
    assert!(distinct(|h| h.gso_size as u64) >= 3, "gso_size must vary");
    assert!(distinct(|h| h.csum_start as u64) >= 3, "csum_start must vary");
    assert!(distinct(|h| h.csum_offset as u64) >= 3, "csum_offset must vary");
    assert!(distinct(|h| h.num_buffers as u64) >= 3, "num_buffers must vary");

    // And the corpus must contain a header whose bytes are NOT palindromic, or an endianness
    // defect would be invisible by construction.
    assert!(
        corpus.iter().any(|h| {
            let b = oracle_bytes(h);
            b[2] != b[3] || b[4] != b[5] || b[6] != b[7]
        }),
        "the corpus must contain a byte-order-revealing header"
    );
}

// ═══════════════════════════════════════════════════════════════════════════════════════════════
// P1 — THE HEADER CODEC IS BYTE-EXACT AGAINST AN INDEPENDENT ORACLE, AND ROUND-TRIPS.
// ═══════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn p1_to_bytes_is_byte_exact_against_an_independent_little_endian_oracle_and_parse_inverts_it() {
    let corpus = header_corpus();
    assert_eq!(corpus.len(), 43, "DISCLOSED DENOMINATOR: 43 headers");

    // (a) SERIALISATION against the oracle. This is the half a round-trip alone cannot give: a
    // codec that wrote every field big-endian round-trips PERFECTLY and is wrong on the wire.
    let ser = for_all(corpus.clone(), |h| h.to_bytes() == oracle_bytes(h));
    assert!(
        ser.is_proven_nonvacuous(),
        "P1 serialisation refuted — to_bytes disagrees with the documented little-endian layout: {ser:?}"
    );
    assert_eq!(ser.cases(), 43);

    // (b) ROUND-TRIP: parse inverts to_bytes exactly.
    let rt = for_all(corpus.clone(), |h| VirtioNetHdr::parse(&h.to_bytes()) == Some(*h));
    assert!(rt.is_proven_nonvacuous(), "P1 round-trip refuted: {rt:?}");
    assert_eq!(rt.cases(), 43);

    // (c) PARSE against the oracle bytes directly — so parse is pinned even if to_bytes were wrong
    // in a way that round-trips. Both directions of the codec now have an external reference.
    let de = for_all(corpus.clone(), |h| VirtioNetHdr::parse(&oracle_bytes(h)) == Some(*h));
    assert!(de.is_proven_nonvacuous(), "P1 deserialisation refuted: {de:?}");
    assert_eq!(de.cases(), 43);

    // (d) EVERY BYTE POSITION IS LOAD-BEARING: changing byte i of the wire image must change the
    // parsed header. A codec that ignored a byte would pass (a)-(c) if that byte were always 0.
    // DOMAIN, DISCLOSED: 12 positions.
    let rich = VirtioNetHdr {
        flags: 0x01,
        gso_type: 0x04,
        hdr_len: 0x1122,
        gso_size: 0x3344,
        csum_start: 0x5566,
        csum_offset: 0x7788,
        num_buffers: 0x99AA,
    };
    let positions: Vec<usize> = (0..12).collect();
    assert_eq!(positions.len(), 12, "DISCLOSED: all 12 header byte positions");
    let sens = for_all(positions.clone(), |i| {
        let mut b = rich.to_bytes();
        b[*i] ^= 0xFF;
        VirtioNetHdr::parse(&b) != Some(rich)
    });
    assert!(
        sens.is_proven_nonvacuous(),
        "P1 byte-sensitivity refuted — a header byte is ignored by parse: {sens:?}"
    );
    assert_eq!(sens.cases(), 12);
}

// ═══════════════════════════════════════════════════════════════════════════════════════════════
// P2 — `parse` ACCEPTS EXACTLY THE LENGTHS >= 12, BOTH SIDES ANCHORED.
//      The crate anchors only 11 and 12; the whole short region and the whole long region are new.
// ═══════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn p2_parse_accepts_exactly_the_lengths_at_or_above_the_header_length() {
    // DOMAIN, DISCLOSED: the complete length band 0..=32 = 33 cells, straddling the 12-byte bound.
    let lengths: Vec<usize> = (0..=32).collect();
    assert_eq!(lengths.len(), 33, "DISCLOSED DENOMINATOR: 33 length cells");

    let filler: Vec<u8> = (0u8..32).collect();
    let v = for_all(lengths.clone(), |n| {
        let accepted = VirtioNetHdr::parse(&filler[..*n]).is_some();
        // Oracle from the doc at lib.rs:80-81: "Returns None if fewer than 12 bytes are available."
        accepted == (*n >= VIRTIO_NET_HDR_LEN)
    });
    assert!(v.is_proven_nonvacuous(), "P2 refuted: {v:?}");
    assert_eq!(v.cases(), 33);

    // BOTH ARM POPULATIONS DISCLOSED AS COUNTS.
    let accepted = lengths.iter().filter(|n| VirtioNetHdr::parse(&filler[..**n]).is_some()).count();
    assert_eq!(accepted, 21, "DISCLOSED: lengths 12..=32 accept — 21 cells");
    assert_eq!(lengths.len() - accepted, 12, "DISCLOSED: lengths 0..=11 refuse — 12 cells");

    // A LONGER buffer must parse the SAME 12-byte prefix and ignore the tail — the property that
    // makes `frame_with_hdr` decodable. Over the whole long region, DISCLOSED: 21 cells.
    let rich = VirtioNetHdr { flags: 1, gso_type: 4, hdr_len: 0x1122, gso_size: 0x3344,
        csum_start: 0x5566, csum_offset: 0x7788, num_buffers: 0x99AA };
    let long: Vec<usize> = (0..=20).collect();
    assert_eq!(long.len(), 21, "DISCLOSED: 21 tail lengths");
    let pfx = for_all(long.clone(), |extra| {
        let mut buf = rich.to_bytes().to_vec();
        buf.extend(std::iter::repeat_n(0xA5u8, *extra));
        VirtioNetHdr::parse(&buf) == Some(rich)
    });
    assert!(pfx.is_proven_nonvacuous(), "P2 prefix refuted — a tail changes the parsed header: {pfx:?}");
    assert_eq!(pfx.cases(), 21);
}

// ═══════════════════════════════════════════════════════════════════════════════════════════════
// P3 — `needs_csum` IS EXACTLY BIT 0, OVER THE COMPLETE 256-VALUE FLAG DOMAIN.
//      The crate tests exactly two flag values (NEEDS_CSUM and 0), which is satisfied by a
//      predicate testing ANY bit, or `flags != 0`, or `flags == 1`.
// ═══════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn p3_needs_csum_is_exactly_bit_zero_over_the_complete_256_value_flag_domain() {
    let base = VirtioNetHdr::default();
    // DOMAIN, DISCLOSED: the COMPLETE u8 flag space, 256 cells. A closed enumeration, not a sample.
    let flags: Vec<u8> = (0u8..=255).collect();
    assert_eq!(flags.len(), 256, "DISCLOSED DENOMINATOR: the complete 256-value flag domain");

    let v = for_all(flags.clone(), |f| {
        // Oracle from the doc at lib.rs:99-101 and the constant at lib.rs:28: NEEDS_CSUM is bit 0.
        let expected = f & VIRTIO_NET_HDR_F_NEEDS_CSUM != 0;
        VirtioNetHdr { flags: *f, ..base }.needs_csum() == expected
    });
    assert!(v.is_proven_nonvacuous(), "P3 refuted: {v:?}");
    assert_eq!(v.cases(), 256);

    // BOTH ARMS DISCLOSED AS COUNTS — exactly half the domain sets bit 0.
    let set = flags.iter().filter(|f| VirtioNetHdr { flags: **f, ..base }.needs_csum()).count();
    assert_eq!(set, 128, "DISCLOSED: 128 of 256 flag values set bit 0");
    assert_eq!(flags.len() - set, 128, "DISCLOSED: 128 do not");

    // THE ISOLATION THAT MATTERS, named individually: DATA_VALID is a DIFFERENT bit and must not
    // be mistaken for NEEDS_CSUM. A predicate reading `flags != 0` passes the sweep's arithmetic
    // only until this cell.
    assert!(
        !VirtioNetHdr { flags: VIRTIO_NET_HDR_F_DATA_VALID, ..base }.needs_csum(),
        "DATA_VALID alone must NOT report needs_csum — trusting a device-validated checksum as an \
         unfinished one, or the reverse, is a wire-visible defect"
    );
    assert!(
        VirtioNetHdr { flags: VIRTIO_NET_HDR_F_NEEDS_CSUM | VIRTIO_NET_HDR_F_DATA_VALID, ..base }
            .needs_csum(),
        "both bits set still reports needs_csum — the conjunct is isolated in both directions"
    );
}

// ═══════════════════════════════════════════════════════════════════════════════════════════════
// P4 — `frame_with_hdr` PREPENDS EXACTLY THE HEADER AND PRESERVES THE PAYLOAD.
// ═══════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn p4_frame_with_hdr_prepends_exactly_the_header_and_preserves_every_payload_byte() {
    let rich = VirtioNetHdr { flags: 1, gso_type: 4, hdr_len: 0x1122, gso_size: 0x3344,
        csum_start: 0x5566, csum_offset: 0x7788, num_buffers: 0x99AA };
    // DOMAIN, DISCLOSED: payload lengths 0..=32 = 33 cells, INCLUDING the empty payload — the
    // degenerate case no fixture in the crate builds.
    let lengths: Vec<usize> = (0..=32).collect();
    assert_eq!(lengths.len(), 33, "DISCLOSED DENOMINATOR: 33 payload lengths, 0 included");

    let v = for_all(lengths.clone(), |n| {
        // A payload whose bytes are position-dependent, so a reordering or a truncation is visible.
        let payload: Vec<u8> = (0..*n).map(|i| (i as u8).wrapping_mul(7).wrapping_add(3)).collect();
        let frame = rich.frame_with_hdr(&payload);
        frame.len() == VIRTIO_NET_HDR_LEN + n
            && frame[..VIRTIO_NET_HDR_LEN] == rich.to_bytes()
            && frame[VIRTIO_NET_HDR_LEN..] == payload[..]
            && VirtioNetHdr::parse(&frame) == Some(rich)
    });
    assert!(v.is_proven_nonvacuous(), "P4 refuted: {v:?}");
    assert_eq!(v.cases(), 33);

    // The empty payload named individually: the frame is EXACTLY the header, no padding.
    let empty = rich.frame_with_hdr(&[]);
    assert_eq!(empty.len(), VIRTIO_NET_HDR_LEN, "an empty payload yields exactly the header");
    assert_eq!(VirtioNetHdr::parse(&empty), Some(rich));
}

// ═══════════════════════════════════════════════════════════════════════════════════════════════
// P5 — THE RING BOUND IS EXACTLY `capacity`, WITH CAPACITY 0 INCLUDED.
//      This is the proof that closes the measured probe-D blind spot (capacity-0 ring becomes
//      unbounded, all 32 pre-existing tests GREEN).
// ═══════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn p5_a_ring_accepts_exactly_capacity_frames_including_the_zero_capacity_ring() {
    // DOMAIN, DISCLOSED: capacities 0..=16 = 17 cells, with capacity 0 FIRST because it is the one
    // no fixture in the crate ever constructed.
    let caps: Vec<usize> = (0..=16).collect();
    assert_eq!(caps.len(), 17, "DISCLOSED DENOMINATOR: 17 capacities, 0 included");

    // TX side: push capacity+4 frames; exactly the first `capacity` must be accepted.
    let tx = for_all(caps.clone(), |c| {
        let mut q = NetQueues::new(*c);
        let mut accepted = 0usize;
        for i in 0..(c + 4) {
            if q.queue_tx(vec![i as u8]) {
                accepted += 1;
            }
        }
        accepted == *c && q.tx_len() == *c && q.capacity() == *c
    });
    assert!(tx.is_proven_nonvacuous(), "P5 TX refuted: {tx:?}");
    assert_eq!(tx.cases(), 17);

    // RX side, swept separately: a narrowing on one side is not a narrowing on the other.
    let rx = for_all(caps.clone(), |c| {
        let mut q = NetQueues::new(*c);
        let mut accepted = 0usize;
        for i in 0..(c + 4) {
            if q.deliver_rx(vec![i as u8]) {
                accepted += 1;
            }
        }
        accepted == *c && q.rx_len() == *c
    });
    assert!(rx.is_proven_nonvacuous(), "P5 RX refuted: {rx:?}");
    assert_eq!(rx.cases(), 17);
}

#[test]
fn p5b_a_zero_capacity_ring_accepts_nothing_however_many_frames_arrive() {
    // The single cell probe D broke, stated as its own named test so a reader sees the property
    // rather than a cell index. Under the probe, this ring grew without bound.
    let mut q = NetQueues::new(0);
    assert_eq!(q.capacity(), 0);
    for i in 0..1000u32 {
        assert!(!q.queue_tx(vec![i as u8]), "TX frame {i} must be refused by a zero-capacity ring");
        assert!(!q.deliver_rx(vec![i as u8]), "RX frame {i} must be refused");
    }
    assert_eq!(q.tx_len(), 0, "a zero-capacity TX ring must hold NOTHING after 1,000 attempts");
    assert_eq!(q.rx_len(), 0, "a zero-capacity RX ring must hold NOTHING after 1,000 attempts");
    assert_eq!(q.take_tx(), None, "and it must have nothing to drain");
    assert_eq!(q.recv(), None);

    // THE NEGATIVE CONTROL: a capacity-1 ring DOES accept one. Without it, "accepts nothing" would
    // be satisfied by a ring that accepts nothing at ANY capacity — a driver that drops all traffic.
    let mut one = NetQueues::new(1);
    assert!(one.queue_tx(vec![9]), "the ring must still work at capacity 1");
    assert!(!one.queue_tx(vec![9]), "and refuse the second");
    assert_eq!(one.tx_len(), 1);
}

// ═══════════════════════════════════════════════════════════════════════════════════════════════
// P6 — TX AND RX ARE INDEPENDENT RINGS.
//      Every FIFO test in the crate would pass against ONE shared queue, because none interleaves.
// ═══════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn p6_filling_one_ring_never_affects_the_other() {
    // DOMAIN, DISCLOSED: capacities 0..=16 = 17 cells.
    let caps: Vec<usize> = (0..=16).collect();
    assert_eq!(caps.len(), 17, "DISCLOSED DENOMINATOR: 17 capacities");

    let v = for_all(caps.clone(), |c| {
        let mut q = NetQueues::new(*c);
        // Fill TX to refusal.
        for i in 0..(c + 3) {
            q.queue_tx(vec![i as u8]);
        }
        // RX must be untouched AND still able to accept its own full capacity.
        if q.rx_len() != 0 {
            return false;
        }
        let mut rx_accepted = 0usize;
        for i in 0..(c + 3) {
            if q.deliver_rx(vec![0x80 | i as u8]) {
                rx_accepted += 1;
            }
        }
        // And TX is still exactly full — RX traffic did not evict it.
        rx_accepted == *c && q.rx_len() == *c && q.tx_len() == *c
    });
    assert!(v.is_proven_nonvacuous(), "P6 refuted — the two rings share state: {v:?}");
    assert_eq!(v.cases(), 17);

    // And draining one does not drain the other — the interleaving no existing test performs.
    let mut q = NetQueues::new(3);
    for i in 0..3u8 {
        assert!(q.queue_tx(vec![i]));
        assert!(q.deliver_rx(vec![0x80 | i]));
    }
    assert_eq!(q.take_tx(), Some(vec![0]));
    assert_eq!(q.rx_len(), 3, "draining TX must not drain RX");
    assert_eq!(q.recv(), Some(vec![0x80]));
    assert_eq!(q.tx_len(), 2, "draining RX must not drain TX");
}

// ═══════════════════════════════════════════════════════════════════════════════════════════════
// P7 — FIFO ORDER IS EXACT, CHECKED AS A SEQUENCE.
// ═══════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn p7_frames_drain_in_exact_arrival_order_never_merely_in_the_right_number() {
    // DOMAIN, DISCLOSED: 0..=16 frames = 17 cells. The order is compared as a SEQUENCE: a LIFO ring
    // holds the right COUNT and the wrong ORDER, and a length check cannot tell them apart.
    let counts: Vec<usize> = (0..=16).collect();
    assert_eq!(counts.len(), 17, "DISCLOSED DENOMINATOR: 17 frame counts");

    let tx = for_all(counts.clone(), |n| {
        let mut q = NetQueues::new(16.max(*n));
        // Position-dependent payloads, so a swap of any two frames is visible.
        for i in 0..*n {
            assert!(q.queue_tx(vec![i as u8, (i * 3) as u8]));
        }
        let mut drained: Vec<Vec<u8>> = Vec::new();
        while let Some(f) = q.take_tx() {
            drained.push(f);
        }
        let expected: Vec<Vec<u8>> = (0..*n).map(|i| vec![i as u8, (i * 3) as u8]).collect();
        drained == expected && q.tx_len() == 0
    });
    assert!(tx.is_proven_nonvacuous(), "P7 TX refuted: {tx:?}");
    assert_eq!(tx.cases(), 17);

    let rx = for_all(counts.clone(), |n| {
        let mut q = NetQueues::new(16.max(*n));
        for i in 0..*n {
            assert!(q.deliver_rx(vec![i as u8, (i * 5) as u8]));
        }
        let mut drained: Vec<Vec<u8>> = Vec::new();
        while let Some(f) = q.recv() {
            drained.push(f);
        }
        let expected: Vec<Vec<u8>> = (0..*n).map(|i| vec![i as u8, (i * 5) as u8]).collect();
        drained == expected && q.rx_len() == 0
    });
    assert!(rx.is_proven_nonvacuous(), "P7 RX refuted: {rx:?}");
    assert_eq!(rx.cases(), 17);
}

// ═══════════════════════════════════════════════════════════════════════════════════════════════
// P8 — REFUSES AND IS SAFE ARE TWO CLAIMS. A DROP MUST BE NON-DESTRUCTIVE.
//      `assert!(!q.queue_tx(f))` — the crate's existing form — is satisfied by a ring that returned
//      false AFTER clearing itself. That is the `move_into`-returned-false-after-deleting-the-tree
//      shape, in a driver's receive path.
// ═══════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn p8_a_dropped_frame_leaves_the_ring_contents_and_length_completely_untouched() {
    // DOMAIN, DISCLOSED: capacities 1..=16 = 16 cells (capacity 0 is covered by P5b, where there
    // are no contents to preserve).
    let caps: Vec<usize> = (1..=16).collect();
    assert_eq!(caps.len(), 16, "DISCLOSED DENOMINATOR: 16 capacities");

    let v = for_all(caps.clone(), |c| {
        let mut q = NetQueues::new(*c);
        for i in 0..*c {
            assert!(q.queue_tx(vec![i as u8]));
            assert!(q.deliver_rx(vec![0x80 | i as u8]));
        }
        // Now overflow BOTH rings several times over.
        for i in 0..8u8 {
            if q.queue_tx(vec![0xEE, i]) || q.deliver_rx(vec![0xEF, i]) {
                return false; // a full ring accepted something — a different defect
            }
        }
        // CLAIM 2, the separate property: the contents are byte-for-byte what they were, in order,
        // and the rejected frames appear NOWHERE.
        let mut tx_out: Vec<Vec<u8>> = Vec::new();
        while let Some(f) = q.take_tx() {
            tx_out.push(f);
        }
        let mut rx_out: Vec<Vec<u8>> = Vec::new();
        while let Some(f) = q.recv() {
            rx_out.push(f);
        }
        let tx_expected: Vec<Vec<u8>> = (0..*c).map(|i| vec![i as u8]).collect();
        let rx_expected: Vec<Vec<u8>> = (0..*c).map(|i| vec![0x80 | i as u8]).collect();
        tx_out == tx_expected && rx_out == rx_expected
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P8 refuted — a refused frame disturbed the ring it was refused from: {v:?}"
    );
    assert_eq!(v.cases(), 16);

    // And the length is intact DURING the refusal, not merely restored by draining.
    let mut q = NetQueues::new(2);
    assert!(q.queue_tx(vec![1]));
    assert!(q.queue_tx(vec![2]));
    for _ in 0..100 {
        assert!(!q.queue_tx(vec![3]));
        assert_eq!(q.tx_len(), 2, "the length must not move on a refusal");
        assert_eq!(q.capacity(), 2, "nor the capacity");
    }
    assert_eq!(q.take_tx(), Some(vec![1]), "and the head is still the FIRST frame, not the last");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **The §16.11 sweep survivor in this crate, killed** — `src/lib.rs:504`,
//! `while (sum >> 16) != 0`, the one's-complement fold at the end of [`icmpv6_checksum`].
//!
//! # What the site actually does, versus its label
//!
//! Labelled `inequality-inverted`; the census confirms exactly ONE operator. This `while` is the
//! **carry fold** — the step that turns a 32-bit running sum into the 16-bit one's-complement value
//! RFC 4443 defines. Inverted to `== 0` it does two different things depending on the input, and
//! **one of them does not terminate**:
//!
//! | running sum | inverted behaviour |
//! |---|---|
//! | `sum >> 16 != 0` (carry present) | the loop never runs — the carry is **dropped**, and a wrong checksum is returned |
//! | `sum >> 16 == 0` (no carry) | `sum = (sum & 0xFFFF) + 0` is a **fixed point** — the loop spins forever |
//!
//! # THE COUNTED FIXTURE GAP IS NOT "NO TEST" — IT IS A TEST THAT CANNOT FAIL
//!
//! This is the sharp part, and it is why the mutation survived a crate run that DOES reach the line.
//! `src/lib.rs` already carries `icmpv6_ping_reply_swaps_addresses_and_checksums_over_the_pseudo_header`,
//! which computes a checksum, plants it, builds the reply, and asserts
//! `icmpv6_checksum(dst, src, &rep) == 0`. **That assertion passes under the broken fold.**
//!
//! The two errors cancel exactly. Writing `S` for the unfolded sum, the broken implementation
//! returns `!S` truncated to 16 bits; verification then sums `S + (!S & 0xFFFF)`, whose low 16 bits
//! are all ones whatever carry `S` was hiding, so the complement is `0`. Computed both ways over the
//! crate's own fixture: correct checksum `0x91AA`, broken checksum `0x91AD` — and **both verify to
//! `0`.**
//!
//! A round-trip proves SELF-CONSISTENCY, never correctness. Two peers each running this code would
//! agree perfectly with each other and be rejected by every other host on the network — the failure
//! appears only where no test was looking, which is at the boundary with a stranger.
//!
//! So this file asserts against **externally computed ground truth**: the RFC 4443 value for a fixed
//! packet, worked out independently of this code. That is the only kind of assertion a symmetric
//! defect cannot satisfy.

use synthyrion_net::{icmpv6_checksum, Ipv6Addr, ICMPV6_ECHO_REQUEST};
use std::sync::mpsc;
use std::time::Duration;

const LL1: Ipv6Addr = Ipv6Addr::new([0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
const LL2: Ipv6Addr = Ipv6Addr::new([0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]);

/// A 12-byte echo request with a zeroed checksum field: type 128, code 0, ck(2), id `0x1234`,
/// seq 5, payload `ping`.
fn echo_request() -> [u8; 12] {
    let mut r = [0u8; 12];
    r[0] = ICMPV6_ECHO_REQUEST;
    r[4] = 0x12;
    r[5] = 0x34;
    r[7] = 0x05;
    r[8..12].copy_from_slice(b"ping");
    r
}

/// Run `f` on a worker thread under a hard time bound, so a non-terminating subject becomes a
/// NAMED, TERMINATING failure instead of a hung harness.
///
/// 10 seconds is ~5 orders of magnitude above this function's measured cost on a 12-byte message.
/// The bound exists because the mutation this file kills genuinely spins (see the table above), and
/// a suite that hangs has not reported a failure — it has failed to report.
fn within_ten_seconds<T: Send + 'static>(what: &str, f: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(f());
    });
    rx.recv_timeout(Duration::from_secs(10))
        .unwrap_or_else(|_| panic!("{what} did not return within 10s — the checksum fold does not terminate"))
}

/// **The kill.** The checksum must equal the value RFC 4443's one's-complement arithmetic gives for
/// this exact packet — `0x91AA`, computed outside this codebase.
///
/// Under `!=` -> `==` the carry is dropped and the answer is `0x91AD`. The round-trip test in
/// `src/lib.rs` accepts `0x91AD`; this one cannot, because `0x91AA` is a number and not a
/// relationship between two calls to the same broken function.
#[test]
fn the_checksum_equals_the_externally_computed_rfc_value_not_merely_its_own_inverse() {
    let got = icmpv6_checksum(LL1, LL2, &echo_request());
    assert_eq!(
        got, 0x91AA,
        "RFC 4443 one's-complement over the IPv6 pseudo-header gives 0x91AA for this packet; \
         0x91AD is the same sum with its carry dropped"
    );
}

/// **The odd-length path, also against ground truth.** A 5-byte message exercises
/// `chunks_exact(2).remainder()` — the trailing byte padded with a zero — and its correct value is
/// `0xD7BA` (broken: `0xD7BD`).
///
/// Two independent packets rather than one, because a single hard-coded constant is one transcription
/// error away from being a test of nothing, and the two disagree with the mutant by different amounts.
#[test]
fn an_odd_length_message_also_matches_the_externally_computed_value() {
    let odd = [ICMPV6_ECHO_REQUEST, 0, 0, 0, 0xAB];
    assert_eq!(
        icmpv6_checksum(LL1, LL2, &odd),
        0xD7BA,
        "the trailing odd byte is padded with a zero and folded like any other word"
    );
}

/// **THE NON-TERMINATION, MEASURED RATHER THAN AVOIDED — and it is a REAL address pair.**
///
/// `::` -> `::1` with a 4-byte message sums to `0x803F`, which has NO carry. Under the inverted
/// condition `sum = (sum & 0xFFFF) + (sum >> 16)` is a fixed point and the loop never exits. The
/// unspecified source address is not a contrivance: it is what Duplicate Address Detection sends
/// from, so the smallest-sum case is on the very first packet a booting interface emits.
///
/// The subject therefore runs under a bound, so the defect is reported by name in 10s instead of
/// hanging the whole validator. Having RETURNED, the value is then checked — a watchdog that only
/// proved termination would be satisfied by a function that returns `0`.
#[test]
fn the_fold_terminates_and_is_correct_when_the_running_sum_carries_nothing() {
    let got = within_ten_seconds("icmpv6_checksum(::, ::1, 4 bytes)", || {
        icmpv6_checksum(Ipv6Addr::UNSPECIFIED, Ipv6Addr::LOOPBACK, &[ICMPV6_ECHO_REQUEST, 0, 0, 0])
    });
    assert_eq!(got, 0x7FC0, "the no-carry case must still fold, and to the RFC value");
}

/// **The round-trip, kept and LABELLED AS NON-DISCRIMINATING.**
///
/// The self-verification property is real and worth holding: a message carrying its own correct
/// checksum re-sums to zero. It is recorded here with an explicit note that it **passes under the
/// mutation this file kills**, so no later reader mistakes it for the thing doing the work. Deleting
/// it would lose a true property; presenting it as a kill would be the false kill §22.3 caught.
#[test]
fn a_message_carrying_its_checksum_verifies_to_zero_though_this_proves_only_self_consistency() {
    let mut req = echo_request();
    let ck = icmpv6_checksum(LL1, LL2, &req);
    req[2..4].copy_from_slice(&ck.to_be_bytes());
    assert_eq!(icmpv6_checksum(LL1, LL2, &req), 0, "a correctly checksummed message sums to zero");
}

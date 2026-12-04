// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`.
#![forbid(unsafe_code)]

//! TIER 4 — the SHA-3 sponge this crate carries, held to FIPS 202 from OUTSIDE the module.
//!
//! # The gap this closes, measured rather than assumed
//!
//! `synthyrion_suitectl cover` reads this crate at 89 of 120 functions constrained by a proof, and three of
//! the ones it cannot reach are `sha3_256`, `shake128` and `shake256` — public functions of a
//! **verification** crate, whose only exercise anywhere in the tree is the `#[cfg(test)]` module
//! inside `src/sha3.rs` itself.
//!
//! That is a weaker position than the count suggests. An inline module is a CHILD of the code it
//! checks: it is compiled with it, moves with it, and is the thing most likely to be edited in the
//! same keystroke that breaks the function. Nothing in `tests/` had ever imported this sponge, so
//! `synthyrion_verify`'s Keccak — the one `pqsig` derives public keys with — had no check that survived
//! its own module being rewritten.
//!
//! # What a hash proof can and cannot be
//!
//! There is no invariant of SHA-3 that enumeration establishes. `sha3_256(x) == sha3_256(x)` proves
//! determinism and nothing else, and any property expressible over generated inputs is one the
//! implementation satisfies by construction. The only proof of a hash that means anything is
//! **conformance to a reference that did not come from here**, so K1 is the published FIPS 202
//! values, byte for byte.
//!
//! K1 is driven through [`for_all`] rather than a loop of `assert_eq!`, and that is deliberate rather
//! than stylistic: a proof records the size of the domain it examined only when it goes through a
//! combinator, and `synthyrion_cover` credits nothing to a proof that recorded zero. A conformance check
//! written as bare assertions is real evidence that the coverage instrument cannot see — which is
//! exactly the state this file found the sponge in.
//!
//!   K1 CONFORMANCE TO FIPS 202 — the published SHA3-256, SHA3-512, SHAKE128 and SHAKE256 values.
//!   K2 THE XOF IS PREFIX-CONSISTENT — a short squeeze is a prefix of a long one at every length
//!      across three block boundaries. The property the multi-block squeeze either has or has not,
//!      and the one no fixed-length vector can see.
//!   K3 THE DOMAIN BYTE AND THE RATE ARE WHAT SEPARATE THESE FUNCTIONS — SHA3-256 and SHAKE256 share
//!      a rate and differ in one byte; SHAKE128 and SHAKE256 share that byte and differ in rate.
//!   K4 PADDING ENCODES THE LENGTH — no two message lengths collide, across four rate boundaries.

use synthyrion_verify::sha3::{sha3_256, sha3_512, shake128, shake256};
use synthyrion_verify::{for_all, for_all_in};

/// Lowercase hex of an arbitrary-length byte string.
fn hexn(d: &[u8]) -> String {
    let mut s = String::with_capacity(d.len() * 2);
    for b in d {
        s.push(char::from_digit((b >> 4) as u32, 16).unwrap());
        s.push(char::from_digit((b & 0xf) as u32, 16).unwrap());
    }
    s
}

#[test]
fn proof_k1_conformance_to_the_published_fips_202_vectors() {
    // Every digest below is a published NIST value. Matching them means the rate, the domain byte,
    // the padding rule, the lane packing and all twenty-four rounds of Keccak-f[1600] are correct
    // together — no single one of them could be wrong while a vector still matched.
    let s256: &[(&[u8], &str)] = &[
        (b"", "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"),
        (b"abc", "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "41c0dba2a9d6240849100376a8235e2c82e1b9998a999e21db32dd97496d3376",
        ),
    ];
    let v = for_all(s256.iter(), |(msg, want)| hexn(&sha3_256(msg)) == *want);
    assert!(v.is_proven_nonvacuous(), "K1: SHA3-256 disagrees with FIPS 202: {v:?}");

    let s512: &[(&[u8], &str)] = &[
        (
            b"",
            "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26",
        ),
        (
            b"abc",
            "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0",
        ),
    ];
    let w = for_all(s512.iter(), |(msg, want)| hexn(&sha3_512(msg)) == *want);
    assert!(w.is_proven_nonvacuous(), "K1: SHA3-512 disagrees with FIPS 202: {w:?}");

    // Named so the table's type is readable (clippy type_complexity, surfaced 2026-09-13 once
    // `cargo clippy -p synthyrion_verify --all-targets` compiled this crate's `std` targets too).
    type Xof = fn(&[u8], &mut [u8]);
    let xof: &[(Xof, &[u8], &str)] = &[
        (shake128, b"", "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"),
        (shake256, b"", "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"),
        (shake128, b"abc", "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8"),
        (shake256, b"abc", "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"),
    ];
    let x = for_all(xof.iter(), |(f, msg, want)| {
        let mut out = [0u8; 32];
        f(msg, &mut out);
        hexn(&out) == *want
    });
    assert!(x.is_proven_nonvacuous(), "K1: a SHAKE function disagrees with FIPS 202: {x:?}");
}

#[test]
fn proof_k2_the_xof_stream_is_prefix_consistent_at_every_length_to_three_blocks() {
    // Asking for `n` bytes must return exactly the first `n` bytes of the stream, for every `n`. A
    // squeeze loop that permutes at the wrong moment, or restarts the lane index per block, is right
    // at one length and wrong at the next — and every fixed-length vector in the tree still passes.
    // 505 bytes is three SHAKE-128 blocks (rate 168) and just under four SHAKE-256 blocks (rate 136).
    const N: usize = 505;
    let msg = b"synt verify -- the xof prefix property";

    let mut long128 = [0u8; N];
    shake128(msg, &mut long128);
    let v = for_all_in(1, N as u64, |n| {
        let n = n as usize;
        let mut short = vec![0u8; n];
        shake128(msg, &mut short);
        short[..] == long128[..n]
    });
    assert!(v.is_proven_nonvacuous(), "K2: SHAKE-128 is not prefix-consistent: {v:?}");

    let mut long256 = [0u8; N];
    shake256(msg, &mut long256);
    let w = for_all_in(1, N as u64, |n| {
        let n = n as usize;
        let mut short = vec![0u8; n];
        shake256(msg, &mut short);
        short[..] == long256[..n]
    });
    assert!(w.is_proven_nonvacuous(), "K2: SHAKE-256 is not prefix-consistent: {w:?}");

    // THE NEGATIVE HALF, and it is what stops the two sweeps above being satisfied by a stream of
    // zeros — a constant stream is trivially prefix-consistent. No 32-byte window of either output
    // may be constant, and the two streams must differ from each other at every window.
    let z = for_all_in(0, (N - 32) as u64, |i| {
        let i = i as usize;
        let a = &long128[i..i + 32];
        let b = &long256[i..i + 32];
        !a.iter().all(|&x| x == a[0]) && !b.iter().all(|&x| x == b[0]) && a != b
    });
    assert!(z.is_proven_nonvacuous(), "K2: an XOF window is constant, so prefix-consistency is vacuous: {z:?}");
}

#[test]
fn proof_k3_the_domain_byte_and_the_rate_are_what_separate_these_functions() {
    // SHA3-256 and SHAKE-256 are the SAME sponge at the SAME rate (136), differing in one byte:
    // `0x06` against `0x1F`. That byte is the entire separation between two functions the rest of
    // this system treats as independent. If it were dropped, mistyped, or applied after the padding
    // bit, the two would return identical output and nothing else in the crate would notice.
    let v = for_all_in(0, 200, |n| {
        let m = vec![b'k'; n as usize];
        let mut xof = [0u8; 32];
        shake256(&m, &mut xof);
        sha3_256(&m) != xof
    });
    assert!(v.is_proven_nonvacuous(), "K3: SHA3-256 and SHAKE-256 agree — the domain byte separates nothing: {v:?}");

    // And the RATE is what separates the two XOFs, which share a domain byte: 168 against 136.
    let w = for_all_in(0, 200, |n| {
        let m = vec![b'k'; n as usize];
        let (mut a, mut b) = ([0u8; 32], [0u8; 32]);
        shake128(&m, &mut a);
        shake256(&m, &mut b);
        a != b
    });
    assert!(w.is_proven_nonvacuous(), "K3: SHAKE-128 and SHAKE-256 agree — the rate separates nothing: {w:?}");

    // A 32-byte SHA3-256 digest is not the 32-byte prefix of the SHA3-512 one either: same domain
    // byte, different rate, and a report that confused them would still be 32 bytes long.
    let x = for_all_in(0, 200, |n| {
        let m = vec![b'j'; n as usize];
        sha3_256(&m)[..] != sha3_512(&m)[..32]
    });
    assert!(x.is_proven_nonvacuous(), "K3: SHA3-256 is a prefix of SHA3-512, so the rate is ignored: {x:?}");
}

#[test]
fn proof_k4_padding_encodes_the_length_at_every_size_across_four_rate_boundaries() {
    // SHA3-512's rate is 72 bytes, so the block boundaries fall at 72, 144, 216 and 288 — four of
    // them inside this sweep. A pad rule that dropped the length would make two runs of `a` of
    // different lengths agree. Exhaustive over every pair of distinct lengths in 0..=300.
    let d: Vec<[u8; 64]> = (0..=300usize).map(|n| sha3_512(&vec![b'a'; n])).collect();
    let v = for_all_in(0, 300, |i| {
        let i = i as usize;
        (0..i).all(|j| d[i] != d[j])
    });
    assert!(v.is_proven_nonvacuous(), "K4: two message lengths collided, so SHA3 padding is wrong: {v:?}");

    // The same for SHA3-256 at rate 136, whose boundaries are elsewhere: 136 and 272.
    let e: Vec<[u8; 32]> = (0..=300usize).map(|n| sha3_256(&vec![b'a'; n])).collect();
    let w = for_all_in(0, 300, |i| {
        let i = i as usize;
        (0..i).all(|j| e[i] != e[j])
    });
    assert!(w.is_proven_nonvacuous(), "K4: two message lengths collided under SHA3-256: {w:?}");
}

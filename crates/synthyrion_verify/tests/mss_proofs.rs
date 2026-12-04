// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Tests for the many-time Merkle (XMSS-style) post-quantum signature.
//!   P1 ONE published root authenticates MANY signatures (different leaves), each verifying.
//!   P2 a tampered signature, a wrong message, or the wrong root all fail.
//!   P3 the key refuses to reuse a leaf — capacity is exactly 2^height, then sign() returns None.

use synthyrion_verify::mss::{verify, MerkleKey};

fn seed(b: u8) -> [u8; 64] {
    [b; 64]
}

#[test]
fn one_root_authenticates_many_signatures() {
    let mut key = MerkleKey::keygen(&seed(1), 4); // 16 leaves
    let root = key.root;
    let height = key.height;

    // Sign several distinct messages; each verifies against the SAME published root.
    for i in 0..8u8 {
        let msg = [i.wrapping_mul(37); 64];
        let sig = key.sign(&msg).expect("capacity not exhausted");
        assert_eq!(sig.index, i as u32, "leaves are used in order");
        assert!(
            verify(&root, height, &msg, &sig),
            "signature {i} verifies against the one root"
        );
    }
}

#[test]
fn tampering_message_signature_or_root_fails() {
    let mut key = MerkleKey::keygen(&seed(2), 3);
    let root = key.root;
    let h = key.height;
    let msg = [0x5Au8; 64];
    let sig = key.sign(&msg).unwrap();
    assert!(verify(&root, h, &msg, &sig));

    // Wrong message.
    let mut other = msg;
    other[0] ^= 1;
    assert!(!verify(&root, h, &other, &sig), "a different message fails");

    // Tampered authentication path.
    let mut bad = MerkleKey::keygen(&seed(2), 3).sign(&msg).unwrap();
    bad.path[0][0] ^= 0xFF;
    assert!(!verify(&root, h, &msg, &bad), "a broken auth path fails");

    // Wrong root (another key's root).
    let wrong_root = MerkleKey::keygen(&seed(9), 3).root;
    assert!(
        !verify(&wrong_root, h, &msg, &sig),
        "the wrong root rejects the signature"
    );
}

#[test]
fn capacity_is_exactly_two_to_the_height_then_refuses() {
    let mut key = MerkleKey::keygen(&seed(3), 3); // 8 leaves
    assert_eq!(key.capacity(), 8);
    for i in 0..8 {
        assert!(key.sign(&[i as u8; 64]).is_some(), "leaf {i} available");
    }
    assert_eq!(key.used(), 8);
    assert!(
        key.sign(&[0u8; 64]).is_none(),
        "no leaf may be reused past capacity"
    );
}

// ══════════════════════════════════════════════════════════════════════════════════════════════
// P4 — THE PUBLISHED ROOT IS A SHA3-512 VALUE, ANCHORED AGAINST AN EXTERNAL LITERAL
// ══════════════════════════════════════════════════════════════════════════════════════════════
//
// Added 2026-08-24, lane HD, closing the half of work-queue D5's ruling that was never built.
//
// # What was missing, measured by plant
//
// D5's ruling was two clauses: *"re-point five hash calls at `sha3_512`; **add a KAT pinning the new
// root for a fixed seed** (it is pinned against nothing today)."* Lane FX did the first. The second
// was not done, and `synthyrion_verify::sha3`'s `pqsig_pk_is_a_sha3_output_not_a_sha512_one` does not cover
// it — that anchors `pqsig::keygen`'s output, not a Merkle root, and `mss`'s three hash sites
// (`leaf_hash`, `node_hash`, `leaf_seed`) are reachable without it.
//
// PLANT, 2026-08-24: `use crate::sha3::sha3_512;` in `src/mss.rs` replaced by
// `use crate::ledger::sha512 as sha3_512;` — the whole scheme silently back on SHA-512.
// `cargo test -p synthyrion_verify -p synthyrion_repro -p synthyrion_vcrypto` was **entirely GREEN**: every test in
// this file included. P1/P2/P3 sign-then-verify and never look at a fixed byte, so they hold just as
// well under one hash as under the other. The same plant applied to `src/pqsig.rs` turns THREE tests
// red, which is what a covered site looks like. `mss` was the uncovered one.
//
// # ⚠ THE ROOT IS THE PUBLISHED VALUE, WHICH IS WHY IT AND NOT THE SIGNATURE IS ANCHORED
//
// `MerkleKey::root` is the thing the module's own docs say to publish; a verifier holds nothing else.
// A drift that moved the root would invalidate every signature ever issued under a published root —
// and would be invisible to any self-consistency test, because both halves of a sign/verify pair move
// together. That is precisely change-list §9f's "migrating one side of a comparison": the `assert_ne!`
// in `tampering_message_signature_or_root_fails` passes HARDER as the algorithms diverge.
//
// # PROVENANCE OF THE LITERALS — external, and stated exactly
//
// Computed by an independent reference implementation of the scheme written against **CPython's
// `hashlib.sha3_512`** — a foreign Keccak, not `synthyrion_crypto::keccak`, not `synthyrion_vcrypto::sha3`, not
// this crate's own `sha3.rs`. That reference reproduces `sha3.rs`'s existing
// `pqsig_pk_is_a_sha3_output_not_a_sha512_one` literal (`79dace4b…4842127d`) byte-for-byte, which is
// what makes it trustworthy for the values it produces here that nothing else in the tree had.
//
// ⚠ The provenance comment on THAT test claimed the literal came from an `synthyrion_suitectl` xtask named
// `pqsig_migration_kat`. **No such xtask exists anywhere in the tree** (grepped 2026-08-24), and the
// next sentence of the same comment says the value was read back out of a deliberate panic — which is
// the truth and is not an external anchor. The value is correct; the claim about where it came from
// was not. Corrected in place; recorded here because a false provenance line on a crypto anchor is
// worse than no line, and this one survived because nobody re-derived it.

/// P4a — the published root for a fixed seed and height is exactly this SHA3-512 value.
///
/// Three heights, because a single height cannot distinguish a broken `leaf_hash` from a broken
/// `node_hash`: at height 1 there is one internal node, at height 3 there are seven, and a domain-tag
/// or ordering error scales differently through each.
#[test]
fn p4a_the_published_root_is_this_exact_sha3_512_value() {
    const EXPECTED: [(u32, &str); 3] = [
        (
            1,
            "9b3f2c71d33c7b2b4d20e7ef1d8a96b06786fd2ba1f2117d5b5df8cb0298bf90\
             6be1e475dbd06a695478270f57ee345c00e06ee8a0d5c3ebe6d46035f52631d3",
        ),
        (
            2,
            "fec47e09b78528be1cab7707e9fc821f58ea339e6e40959796ec8951e8f0046e\
             24b4836b395646b0265e03c7f382a2297e1b474832c3897797206134cb5cf728",
        ),
        (
            3,
            "22c761e9e309951070e3108299e7009b807ef484cf8ff988483302247e1a4664\
             884591613b0c5ee87ebf78ea6e28f45db3ea168c2a32eee03db444fa54f46951",
        ),
    ];
    for (height, want) in EXPECTED {
        let key = MerkleKey::keygen(&seed(0), height);
        assert_eq!(
            hex64(&key.root),
            want,
            "mss root drifted at height {height}. If the hash under `mss` moved, EVERY published \
             root moved with it and every signature issued under an old root is now unverifiable. \
             This value is an external SHA3-512 literal; do not update it to whatever the code now \
             prints without a ruling recorded in the work queue."
        );
    }
}

/// P4b — a different seed gives a different anchored root.
///
/// Without this, P4a is satisfiable by a `keygen` that ignores its seed entirely — which is the
/// vacuity a single-vector KAT cannot see. The literal is from the same external reference.
#[test]
fn p4b_the_root_is_seed_dependent_and_that_root_is_anchored_too() {
    let a = MerkleKey::keygen(&seed(0), 3).root;
    let b = MerkleKey::keygen(&seed(7), 3).root;
    assert_ne!(a, b, "two seeds must not produce the same published root");
    // `assert_ne!` above passes harder the more the two diverge, so it is redeemed by an
    // `assert_eq!` against an external literal beside it — change-list §9f.
    assert_eq!(
        hex64(&b),
        "2e3931675fa2522117d5733889887a1e4f7cfad6b0641a10853400f874059201\
         d6c9ec63ba9b66daa6304e2c8e2724b7b2df5bd24dd5444d1bdcfd3809a7f3c0",
        "the seed-0x07 root is anchored so the inequality above cannot be satisfied by drift"
    );
}

fn hex64(b: &[u8; 64]) -> String {
    let mut s = String::with_capacity(128);
    for byte in b {
        s.push_str(&format!("{byte:02x}"));
    }
    s
}

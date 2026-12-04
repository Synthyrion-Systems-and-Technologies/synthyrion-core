// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_mlkem` inside `synthyrion_kex` (with `synthyrion_crypto`). Running the full KEX and
//! checking both peers agree proves ML-KEM composes correctly inside key establishment — its
//! ciphertext really is what lets the responder and initiator reach the same secret.
//!
//! ⚠ **PROSE CORRECTED 2026-08-22 by lane EU, WHICH FOUND THIS FILE RED ON THE REAL TREE AND LEFT
//! THE QUESTION OPEN. RESOLVED THE SAME DAY — the test was the stale side.** The header read,
//! VERBATIM: *"`synthyrion_mlkem` as the post-quantum HALF of `synthyrion_kex` … The HYBRID handshake combines
//! X25519 with ML-KEM"*. There is no hybrid and no other half: the owner's post-quantum-only ruling of
//! 2026-08-18 removed X25519 from `synthyrion_kex`, whose manifest now reads *"Zero classical primitives:
//! no X25519"*.
//!
//! ```text
//! assertion `left == right` failed: offer = X25519 pub + ML-KEM encapsulation key
//!   left: 1568      <- synthyrion_kex::OFFER_LEN, which is now exactly synthyrion_mlkem::EK_LEN
//!  right: 1600      <- 32 + EK_LEN, the 32 being the removed X25519 public key
//! ```
//!
//! **WHICH SIDE WAS WRONG IS DECIDABLE FROM THE CODE, NOT A JUDGEMENT CALL.** `Offer::to_bytes`
//! returns `self.mlkem_ek.clone()` and nothing else, and `Offer::from_bytes` documents that a v1
//! hybrid offer *"is exactly 32 too long and fails the length test"*. The serializer is the wire
//! format; `OFFER_LEN`/`RESPONSE_LEN` agree with it. The `32 +` here was the deleted classical key.
//!
//! ⚠ **THE OBVIOUS REPAIR WOULD HAVE BEEN A TAUTOLOGY.** `OFFER_LEN` is *defined* as
//! `pub const OFFER_LEN: usize = synthyrion_mlkem::EK_LEN;`, so `assert_eq!(OFFER_LEN, EK_LEN)` is true at
//! COMPILE TIME — a verdict no input can change, and the estate's commonest defect class. The
//! assertions below therefore go through **`to_bytes()`**, the only thing that can actually disagree
//! with the constant. If someone re-adds a classical half to the wire, the serializer grows and these
//! two lines go red; the constant-vs-constant form would have stayed green through exactly that
//! change. The constants are still checked — against a **literal**, so a silent parameter-set swap
//! (ML-KEM-1024 → 768) is caught too.
//!
//! Renamed from `mlkem_carries_the_pq_half_of_the_hybrid_kex`: an item name is CODE, and that one
//! asserted a hybrid in the one place `algclaim` cannot read.

use synthyrion_crypto::ct_eq;
use synthyrion_kex::{initiator_finish, initiator_offer, responder_accept, OFFER_LEN, RESPONSE_LEN};
use synthyrion_mlkem::{CT_LEN, EK_LEN};

#[test]
fn mlkem_is_the_whole_kex_not_half_of_a_hybrid() {
    // ML-KEM-1024 as published (FIPS 203): both wire values are 1568 bytes. Checked against
    // LITERALS, not against each other — `EK_LEN`/`CT_LEN` are computed from the same K, so
    // comparing them to the crate's own constants would survive a parameter-set downgrade.
    assert_eq!(EK_LEN, 1568, "ML-KEM-1024 encapsulation key");
    assert_eq!(CT_LEN, 1568, "ML-KEM-1024 ciphertext");

    let (state, offer) = initiator_offer(&[2u8; 32], &[3u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[5u8; 32]).unwrap();

    // THE WIRE, NOT THE CONSTANT. `OFFER_LEN` is *defined* as `EK_LEN`, so asserting one against the
    // other cannot fail. `to_bytes()` can: re-adding a 32-byte classical half grows it and only these
    // two lines notice.
    assert_eq!(
        offer.to_bytes().len(),
        OFFER_LEN,
        "the serialized offer is exactly the ML-KEM encapsulation key — no classical half"
    );
    assert_eq!(
        resp.to_bytes().len(),
        RESPONSE_LEN,
        "the serialized response is exactly the ML-KEM ciphertext — no classical half"
    );

    // A hybrid-era peer is refused rather than tolerated, and the length check is what does it.
    let mut v1_offer = offer.to_bytes();
    v1_offer.extend_from_slice(&[0u8; 32]);
    assert!(
        synthyrion_kex::Offer::from_bytes(&v1_offer).is_none(),
        "an offer carrying 32 extra bytes where X25519 used to sit is rejected, not truncated"
    );

    assert_eq!(offer.mlkem_ek.len(), EK_LEN, "offer carries an ML-KEM key of the right size");
    assert_eq!(resp.mlkem_ct.len(), CT_LEN, "response carries an ML-KEM ciphertext");
    let sess_i = initiator_finish(&state, &resp).unwrap();
    assert!(ct_eq(&sess_i, &sess_r), "the ML-KEM ciphertext lets both peers reach the same secret");
}

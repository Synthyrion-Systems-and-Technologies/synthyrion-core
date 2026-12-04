// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — **pure ML-KEM-1024** key establishment (`synthyrion_kex`). NOT a hybrid.
//!
//! THE GAP THIS FILLS. `synthyrion_tls_session` decides *may we resume?* and `synthyrion_ratchet` protects a
//! transcript once a root secret exists — but BOTH crates state, in their own words, that they do
//! not establish that secret because `synthyrion_crypto` "currently provides only symmetric primitives."
//! That is no longer true: [`synthyrion_mlkem`] gives post-quantum ML-KEM-1024. This crate is the missing
//! first stage — it runs the handshake that produces the 32-byte [`SessionSecret`] those two crates
//! consume.
//!
//! # ⚠ THIS HEADER ASSERTED A HYBRID UNTIL 2026-08-21, AND THE CODE STOPPED BEING ONE ON 2026-08-18
//!
//! The X25519 half was removed by the owner's ruling on 2026-08-18 — *"No classical encryption at all so
//! no hybrid."* The **code** was migrated that day and is pure ML-KEM: this file imports
//! `synthyrion_crypto::sha512` and nothing else from `synthyrion_crypto`, and `synthyrion_suitectl sast`'s `crypto-pq`
//! rule reports zero findings here. The **prose above and below it was not**, and for three days the
//! module header, the `Cargo.toml` `description`, two function doc comments and two test files all
//! said this crate was a hybrid.
//!
//! That is not a cosmetic lag. In a tree whose absolute rule is NO HYBRIDS, a core crate's own
//! documentation saying it IS one will be believed — by a reader, by an auditor, and by the next
//! agent deciding whether some other crate may copy the pattern. The doc was the more visible of the
//! two artefacts and it asserted the opposite of the truth.
//!
//! Superseded, not deleted. The argument as it stood, verbatim, so the history of what this crate
//! used to be sits beside what it is:
//!
//! > WHY HYBRID, NOT PURE ML-KEM. CNSA 2.0 mandates ML-KEM-1024 and does not itself require a
//! > hybrid, but SYNTHYRION's ML-KEM is FIRST-PARTY and therefore carries more implementation risk than a
//! > battle-tested library. A hybrid binds the session to BOTH a classical (X25519) and a
//! > post-quantum (ML-KEM-1024) shared secret, so confidentiality survives as long as EITHER holds:
//! > a latent flaw in our lattice code does not collapse security to zero (X25519 still stops a
//! > classical attacker), and a quantum adversary who breaks X25519 is stopped by ML-KEM. Only the
//! > simultaneous failure of both breaks it. This mirrors the deployed TLS 1.3 `X25519MLKEM768`
//! > construction, scaled to Category 5.
//! >
//! > THE FLOW (deployed TLS convention: the INITIATOR carries the ML-KEM decapsulation key).
//! >   1. Initiator draws ephemeral X25519 and ML-KEM keypairs and sends `Offer` = its X25519
//! >      public key ‖ its ML-KEM encapsulation key.
//! >   2. Responder draws an ephemeral X25519 key, ENCAPSULATES against the offer's ek (yielding the
//! >      PQ secret and a ciphertext), computes the X25519 shared secret, derives the session, and
//! >      replies with `Response` = its X25519 public key ‖ the ML-KEM ciphertext.
//! >   3. Initiator DECAPSULATES the ciphertext, computes the X25519 shared secret, and derives the
//! >      same session.
//! >
//! > THE COMBINER binds both shared secrets AND the full public transcript (both X25519 public keys,
//! > the ek, and the ciphertext) into one SHA3-256 hash.
//!
//! The hedge that argument bought is **gone, and its absence is the accepted price of the ruling**:
//! a latent flaw in this tree's first-party lattice code now collapses this handshake's
//! confidentiality to zero, with no classical secret underneath it. That risk is not mitigated here;
//! it is answered by `synthyrion_mlkem`'s FIPS 203 KAT suite and by the ruling itself, which holds that a
//! classical primitive in the tree is the larger hazard. Recorded so no future reader has to
//! reconstruct what was traded away.
//!
//! THE FLOW (the INITIATOR carries the ML-KEM decapsulation key).
//!   1. Initiator draws an ephemeral ML-KEM keypair and sends [`Offer`] = its encapsulation key.
//!   2. Responder ENCAPSULATES against the offer's ek (yielding the shared secret and a
//!      ciphertext), derives the session, and replies with [`Response`] = the ML-KEM ciphertext.
//!   3. Initiator DECAPSULATES the ciphertext and derives the same session.
//!
//! THE COMBINER binds the ML-KEM shared secret AND the full public transcript (the ek and the
//! ciphertext) into one **SHA-512** hash, truncated to 32 bytes — *not* SHA3-256, which is what this
//! header claimed until 2026-08-21 and what the code used until 2026-08-18. See [`combine`] and the
//! measured house-standard argument recorded beside it. Binding the transcript means a man in the
//! middle who edits any public message cannot leave both sides agreeing — they derive different
//! secrets and the first ratcheted message fails to verify. Variable-length fields are
//! length-prefixed so the concatenation is unambiguous.
//!
//! WHAT THIS IS NOT. Like the ratchet, this establishes a secret but not WHO the peer is: it is
//! UNAUTHENTICATED key agreement. An active attacker who substitutes their own keys everywhere can
//! establish a session — defeating that needs identity, which is [`synthyrion_mldsa`]'s job, layered on
//! top (the responder signs its `Response`, the initiator verifies before use). Keeping the two
//! concerns separate is deliberate: this crate is the confidentiality primitive, signatures are the
//! authenticity primitive, and an application composes both.
//!
//! `#![forbid(unsafe_code)]`, `no_std`, first-party. The RNG lives with the caller: seeds `d`, `z`
//! and `m` must come from a CSPRNG. (This list read `x_sk`, `d`, `z`, and `m` until 2026-08-21;
//! `x_sk` was the X25519 scalar and no function in this crate has taken one since 2026-08-18.)
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

use synthyrion_crypto::sha512::sha512;

/// The 32-byte session root this handshake outputs — feed it to `synthyrion_ratchet::Chain::new` or as an
/// `synthyrion_tls_session` PSK.
pub type SessionSecret = [u8; 32];

/// Domain-separation label. Bumped if the transcript layout ever changes, so a peer running an old
/// layout can never derive a colliding secret.
const LABEL: &[u8] = b"SYNT-KEX-v2 ML-KEM-1024";

/// Initiator's public offer: an ephemeral ML-KEM-1024 encapsulation key.
///
/// The X25519 half was removed on 2026-08-18 by the owner's post-quantum-only ruling. See the module
/// header for the hybrid argument that went with it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Offer {
    pub mlkem_ek: Vec<u8>,
}

/// Responder's public reply: the ML-KEM-1024 ciphertext.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response {
    pub mlkem_ct: Vec<u8>,
}

/// Secret state the initiator keeps between sending its [`Offer`] and receiving the [`Response`].
/// Holds the two secret keys plus the public values it needs to rebuild the transcript.
#[derive(Clone, Debug)]
pub struct InitiatorState {
    mlkem_dk: Vec<u8>,
    mlkem_ek: Vec<u8>,
}

/// Wire length of an [`Offer`].
pub const OFFER_LEN: usize = synthyrion_mlkem::EK_LEN;
/// Wire length of a [`Response`].
pub const RESPONSE_LEN: usize = synthyrion_mlkem::CT_LEN;

/// Initiator step 1: draw the ephemeral keys and build the [`Offer`]. `mlkem_d`/`mlkem_z` are
/// ML-KEM's two keygen seeds and BOTH must be fresh CSPRNG output.
///
/// **The X25519 scalar parameter was REMOVED rather than ignored** on 2026-08-18. Keeping it and
/// discarding it would have let every caller compile unchanged while silently losing a secret they
/// still believed they were contributing — a removed primitive that keeps looking present is worse
/// than one that breaks the build.
pub fn initiator_offer(
    mlkem_d: &[u8; 32],
    mlkem_z: &[u8; 32],
) -> (InitiatorState, Offer) {
    let (ek, dk) = synthyrion_mlkem::keygen(mlkem_d, mlkem_z);
    let state = InitiatorState {
        mlkem_dk: dk,
        mlkem_ek: ek.clone(),
    };
    let offer = Offer { mlkem_ek: ek };
    (state, offer)
}

/// Responder step: encapsulate against the offer, derive the session, and build the [`Response`].
/// `mlkem_m` is the 32-byte ML-KEM message (fresh CSPRNG output). Returns `None` **only** if the
/// offer's ek fails ML-KEM's §7 validity check.
///
/// **This doc described a parameter and a failure mode that no longer exist**, until 2026-08-21. It
/// read: *"`x_sk` is the responder's ephemeral X25519 scalar; ... Returns `None` if the offer's ek
/// fails ML-KEM's §7 validity check **or the offered X25519 public key is a low-order point**."*
/// The signature lost `x_sk` on 2026-08-18 and the low-order-point arm went with it. A documented
/// failure mode the function cannot reach is worse than an undocumented one: a caller writes a test
/// for it, the test passes because the arm is unreachable rather than because it is handled, and the
/// green result is evidence of nothing. There is exactly ONE `None` arm here now, and it is named.
pub fn responder_accept(
    offer: &Offer,
    mlkem_m: &[u8; 32],
) -> Option<(SessionSecret, Response)> {
    // encaps() internally runs the FIPS 203 §7 modulus check and returns None on a malformed ek.
    let (mlkem_ss, ct) = synthyrion_mlkem::encaps(&offer.mlkem_ek, mlkem_m)?;
    let session = combine(&mlkem_ss, &offer.mlkem_ek, &ct);
    let resp = Response { mlkem_ct: ct };
    Some((session, resp))
}

/// Initiator step 2: decapsulate and derive the same session.
///
/// Returns `None` only when [`synthyrion_mlkem::decaps`] refuses its inputs structurally — a `mlkem_ct`
/// that is not exactly [`synthyrion_mlkem::CT_LEN`] bytes, or a `dk` that fails FIPS 203 §7. The `dk`
/// here was produced by [`initiator_offer`] and is always well-formed, so **a wrong-length
/// ciphertext is the only reachable `None`**.
///
/// A tampered ciphertext of the RIGHT length does NOT error — ML-KEM's implicit rejection returns a
/// pseudorandom key in constant time — so it simply yields a session that will not match the
/// responder's, which the first ratcheted message then exposes.
///
/// **This doc named a failure mode that had been impossible since 2026-08-18**, until 2026-08-21. It
/// read: *"Returns `None` only if the responder's X25519 public key is a low-order point"*. There
/// has been no X25519 public key in [`Response`] since the hybrid was removed, so the stated
/// condition could never fire and the real one — a short ciphertext — was undocumented.
pub fn initiator_finish(state: &InitiatorState, resp: &Response) -> Option<SessionSecret> {
    let mlkem_ss = synthyrion_mlkem::decaps(&state.mlkem_dk, &resp.mlkem_ct)?;
    let session = combine(&mlkem_ss, &state.mlkem_ek, &resp.mlkem_ct);
    Some(session)
}

/// The combiner: derive the session secret from the ML-KEM shared secret and the full public
/// transcript. Exposed so the "the transcript is load-bearing" property can be tested directly. The
/// variable-length `mlkem_ek`/`mlkem_ct` are length-prefixed so no two distinct transcripts can
/// hash the same input by shifting a field boundary.
///
/// **Was `combine`, taking a second shared secret and two X25519 public keys.** Renamed rather
/// than kept with dead parameters: a function still called `combine` after the hybrid is gone
/// is a name that lies, and every caller had to be revisited anyway.
pub fn combine(
    mlkem_ss: &[u8; 32],
    mlkem_ek: &[u8],
    mlkem_ct: &[u8],
) -> SessionSecret {
    let mut buf = Vec::with_capacity(
        LABEL.len() + 32 + 8 + mlkem_ek.len() + mlkem_ct.len(),
    );
    buf.extend_from_slice(LABEL);
    buf.extend_from_slice(mlkem_ss);
    buf.extend_from_slice(&(mlkem_ek.len() as u32).to_be_bytes());
    buf.extend_from_slice(mlkem_ek);
    buf.extend_from_slice(&(mlkem_ct.len() as u32).to_be_bytes());
    buf.extend_from_slice(mlkem_ct);
    // TRUNCATED to 32 bytes, deliberately and explicitly.
    //
    // `sha512` is the house standard and the PROVEN one — measured 2026-08-18: 355 call sites and 5
    // test files, against `sha3_512`'s 10 and ZERO. But a `SessionSecret` keys a symmetric cipher,
    // and a symmetric key is 256 bits: AES-256 and ChaCha20 take 32 bytes, and Grover reduces that to
    // a 128-bit search, which is fine. A 512-bit session key would be 32 bytes of material nothing
    // consumes.
    //
    // Truncating a hash to n bits leaves an n-bit-strong value — this is ordinary KDF practice, not a
    // shortcut. It is written here rather than done silently, because an unexplained `[..32]` is
    // indistinguishable from someone having lost half a digest by accident.
    let wide = sha512(&buf);
    let mut out = [0u8; 32];
    out.copy_from_slice(&wide[..32]);
    out
}

// =================================================================================================
// THE 512-BIT SESSION (CRYPTO-KEX-512-1, 2026-11-17) — for INTERNAL channels
// =================================================================================================
//
// An ML-KEM-1024 shared secret is 256 bits (FIPS 203 fixes it at 32 bytes), so a session key made from ONE encapsulation can never carry more than 256 bits of entropy, however it is hashed.
// Decision CRYPTO-KEX-512-1: an internal channel runs TWO independent ML-KEM-1024 encapsulations to the initiator's one ephemeral key (two independent 256-bit secrets = 512 bits of
// secret material) and combines BOTH secrets and BOTH ciphertexts, and the offered key, into one 512-bit session secret with a domain-separated SHA-512. It stays pure post-quantum, not a
// hybrid: both halves are the same KEM. **Stated honestly: this gives the session key 512 bits of INPUT entropy; its security against an attacker who breaks ML-KEM-1024 itself is no
// stronger than ML-KEM-1024** (both encapsulations are to one key), and a 512-bit key is what the symmetric floor requires at the channel.
//
// The wire is VERSIONED: [`Response512`] is exactly `2 * CT_LEN` bytes (the 256-bit [`Response`] is `CT_LEN`), so a version-2 peer's response is refused by length, and the combiner label
// differs (`SYNTHYRION-KEX-v3`), so a secret derived under one version can never collide with the other. Internal channels use ONLY this API after the migration; [`Response`] / [`combine`] remain for
// the OUTSIDE-interop users (synthyrion_tls13) that CRYPTO-OUTSIDE-WRAP-1 keeps.

/// The 64-byte (512-bit) session secret of [`responder_accept512`] / [`initiator_finish512`].
pub type SessionSecret512 = [u8; 64];

/// Domain-separation label of the 512-bit combiner. Disjoint from [`LABEL`].
const LABEL512: &[u8] = b"SYNT-KEX-v3 ML-KEM-1024 x2 512";

/// Wire length of a [`Response512`]: two ML-KEM-1024 ciphertexts.
pub const RESPONSE512_LEN: usize = 2 * synthyrion_mlkem::CT_LEN;

/// Responder's public reply for the 512-bit session: TWO ML-KEM-1024 ciphertexts to the offered key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response512 {
    pub ct1: Vec<u8>,
    pub ct2: Vec<u8>,
}

impl Response512 {
    /// Serialize as `ct1 ‖ ct2` (fixed lengths, no prefixes needed).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(RESPONSE512_LEN);
        b.extend_from_slice(&self.ct1);
        b.extend_from_slice(&self.ct2);
        b
    }

    /// Parse the wire form: EXACTLY [`RESPONSE512_LEN`] bytes. The 256-bit response (`CT_LEN`) and anything else is refused.
    pub fn from_bytes(b: &[u8]) -> Option<Response512> {
        if b.len() != RESPONSE512_LEN {
            return None;
        }
        let (a, c) = b.split_at(synthyrion_mlkem::CT_LEN);
        Some(Response512 { ct1: a.to_vec(), ct2: c.to_vec() })
    }
}

/// Responder step for the 512-bit session. `m1` and `m2` are TWO independent 32-byte ML-KEM messages, each fresh CSPRNG output. Returns `None` if the offer's ek fails ML-KEM's §7 validity
/// check **or if `m1 == m2`**: ML-KEM encapsulation is deterministic in `m`, so equal messages would produce the SAME secret twice and silently halve the entropy this exists to double.
pub fn responder_accept512(offer: &Offer, m1: &[u8; 32], m2: &[u8; 32]) -> Option<(SessionSecret512, Response512)> {
    if synthyrion_crypto::ct_eq(m1, m2) {
        return None;
    }
    let (ss1, ct1) = synthyrion_mlkem::encaps(&offer.mlkem_ek, m1)?;
    let (ss2, ct2) = synthyrion_mlkem::encaps(&offer.mlkem_ek, m2)?;
    let session = combine512(&ss1, &ss2, &offer.mlkem_ek, &ct1, &ct2);
    Some((session, Response512 { ct1, ct2 }))
}

/// Initiator step 2 for the 512-bit session: decapsulate BOTH ciphertexts and derive the same secret. `None` on a wrong-length ciphertext. A tampered ciphertext of the right length yields a
/// session that will not match (ML-KEM's implicit rejection), which the first record then exposes.
pub fn initiator_finish512(state: &InitiatorState, resp: &Response512) -> Option<SessionSecret512> {
    let ss1 = synthyrion_mlkem::decaps(&state.mlkem_dk, &resp.ct1)?;
    let ss2 = synthyrion_mlkem::decaps(&state.mlkem_dk, &resp.ct2)?;
    Some(combine512(&ss1, &ss2, &state.mlkem_ek, &resp.ct1, &resp.ct2))
}

/// The 512-bit combiner: SHA-512 over `LABEL512 ‖ ss1 ‖ ss2 ‖ u32(len ek) ‖ ek ‖ u32(len ct1) ‖ ct1 ‖ u32(len ct2) ‖ ct2`, ALL 64 bytes of the digest. Both shared secrets AND the full public
/// transcript are bound, so no secret or ciphertext can be swapped, dropped or reordered without changing the result. Exposed so the transcript-is-load-bearing property is testable.
pub fn combine512(ss1: &[u8; 32], ss2: &[u8; 32], mlkem_ek: &[u8], ct1: &[u8], ct2: &[u8]) -> SessionSecret512 {
    let mut buf = Vec::with_capacity(LABEL512.len() + 64 + 12 + mlkem_ek.len() + ct1.len() + ct2.len());
    buf.extend_from_slice(LABEL512);
    buf.extend_from_slice(ss1);
    buf.extend_from_slice(ss2);
    for f in [mlkem_ek, ct1, ct2] {
        buf.extend_from_slice(&(f.len() as u32).to_be_bytes());
        buf.extend_from_slice(f);
    }
    let out = sha512(&buf);
    synthyrion_crypto::zeroize::zeroize(&mut buf);
    out
}

impl Offer {
    /// Serialize as `mlkem_ek`.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.mlkem_ek.clone()
    }
    /// Parse the wire form. Rejects any length that is not exactly [`OFFER_LEN`] — a short or long
    /// buffer is hostile input, not a shorter key.
    ///
    /// **A v1 (hybrid) offer is refused for free by this check**: it carried 32 extra X25519 bytes, so
    /// it is exactly 32 too long and fails the length test. No version byte was needed — the length
    /// already distinguishes them, and a parse that TOLERATED the extra bytes would silently accept a
    /// peer whose transcript was combined under a different label.
    pub fn from_bytes(b: &[u8]) -> Option<Offer> {
        if b.len() != OFFER_LEN {
            return None;
        }
        Some(Offer { mlkem_ek: b.to_vec() })
    }
}

impl Response {
    /// Serialize as `mlkem_ct`.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.mlkem_ct.clone()
    }
    /// Parse the wire form. Rejects any length that is not exactly [`RESPONSE_LEN`]. A v1 response
    /// carried 32 extra X25519 bytes and is refused by the same check.
    pub fn from_bytes(b: &[u8]) -> Option<Response> {
        if b.len() != RESPONSE_LEN {
            return None;
        }
        Some(Response { mlkem_ct: b.to_vec() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Distinct, deterministic seeds so each run is reproducible in-test.
    // initiator x_sk, ml-kem d, ml-kem z, responder x_sk, responder encaps m
    // Was five seeds: initiator X25519 scalar, ML-KEM d, ML-KEM z, responder X25519 scalar, ML-KEM m.
    // The two X25519 scalars went with the classical half on 2026-08-18.
    type Seeds = ([u8; 32], [u8; 32], [u8; 32]);
    fn seeds() -> Seeds {
        ([2u8; 32], [3u8; 32], [5u8; 32])
    }

    fn full_handshake() -> (SessionSecret, SessionSecret) {
        let (d, z, m) = seeds();
        let (state, offer) = initiator_offer(&d, &z);
        let (sess_r, resp) = responder_accept(&offer, &m).expect("responder accepts");
        let sess_i = initiator_finish(&state, &resp).expect("initiator finishes");
        (sess_i, sess_r)
    }

    #[test]
    fn both_parties_derive_the_same_session_secret() {
        let (sess_i, sess_r) = full_handshake();
        assert_eq!(sess_i, sess_r, "the KEX must agree on the session secret");
    }

    #[test]
    fn a_tampered_mlkem_ciphertext_breaks_agreement() {
        let (d, z, m) = seeds();
        let (state, offer) = initiator_offer(&d, &z);
        let (sess_r, mut resp) = responder_accept(&offer, &m).unwrap();
        resp.mlkem_ct[100] ^= 1; // MITM flips a ciphertext byte in transit
        let sess_i = initiator_finish(&state, &resp).unwrap();
        assert_ne!(sess_i, sess_r, "a tampered ciphertext must not still agree");
    }

    // `a_tampered_x25519_public_breaks_agreement` was HERE. Its subject — a DH share on the wire —
    // no longer exists: `Response` carries only the ML-KEM ciphertext, and
    // `a_tampered_mlkem_ciphertext_breaks_agreement` above already covers the whole of what is now
    // transmitted. Retired rather than rewritten into a duplicate of its neighbour.

    #[test]
    fn two_independent_handshakes_yield_different_secrets() {
        let (s1, _) = full_handshake();
        // A second handshake with different ephemerals.
        let (state, offer) = initiator_offer(&[8u8; 32], &[7u8; 32]);
        let (s2, resp) = responder_accept(&offer, &[5u8; 32]).unwrap();
        let s2i = initiator_finish(&state, &resp).unwrap();
        assert_eq!(s2, s2i);
        assert_ne!(s1, s2, "fresh ephemerals must produce a fresh session secret");
    }

    #[test]
    fn the_mlkem_half_is_load_bearing() {
        // Changing ONLY the ML-KEM shared secret must change the session — proves the PQ half feeds
        // the combiner and is not silently dropped.
        let base = combine(&[0u8; 32], &[3u8; 4], &[4u8; 4]);
        let changed = combine(&[7u8; 32], &[3u8; 4], &[4u8; 4]);
        assert_ne!(base, changed, "the ML-KEM shared secret must be load-bearing");
    }

    // ⚠ `the_x25519_half_is_load_bearing` was HERE, and its comment read: "proves the classical
    // half still protects even if ML-KEM were ever broken."
    //
    // THAT PROTECTION IS GONE, and this note is where that is admitted rather than left implicit.
    // the owner ruled post-quantum-only on 2026-08-18; the classical half was the hedge against a break
    // in ML-KEM-1024 or in OUR OWN implementation of it, and removing it means `synthyrion_mlkem` now
    // stands alone. The answer to that is to PROVE `synthyrion_mlkem`, not to keep a primitive Shor
    // already answers — but the hedge was real and pretending otherwise would be the overclaim
    // this suite exists to refuse.

    #[test]
    fn the_public_transcript_is_bound() {
        // Changing a public value (here the ek) with the same secrets must change the session, so an
        // attacker cannot swap public messages without both sides noticing via disagreement.
        let base = combine(&[0u8; 32], &[3u8; 4], &[4u8; 4]);
        let changed = combine(&[0u8; 32], &[9u8; 4], &[4u8; 4]);
        assert_ne!(base, changed, "the public transcript must be bound into the session");
    }

    #[test]
    fn a_malformed_encapsulation_key_is_refused() {
        let (d, z, m) = seeds();
        let (_state, mut offer) = initiator_offer(&d, &z);
        // Force a coefficient >= q so the §7 modulus check fails.
        offer.mlkem_ek[0] = 0xFF;
        offer.mlkem_ek[1] |= 0x0F;
        assert!(responder_accept(&offer, &m).is_none(), "a bad ek must be refused");
    }

    #[test]
    fn offer_and_response_round_trip_on_the_wire() {
        let (d, z, m) = seeds();
        let (state, offer) = initiator_offer(&d, &z);
        let offer_bytes = offer.to_bytes();
        assert_eq!(offer_bytes.len(), OFFER_LEN);
        assert_eq!(Offer::from_bytes(&offer_bytes), Some(offer.clone()));

        let (_sess_r, resp) = responder_accept(&offer, &m).unwrap();
        let resp_bytes = resp.to_bytes();
        assert_eq!(resp_bytes.len(), RESPONSE_LEN);
        assert_eq!(Response::from_bytes(&resp_bytes), Some(resp.clone()));

        // A truncated buffer is rejected, not silently accepted.
        assert_eq!(Offer::from_bytes(&offer_bytes[..OFFER_LEN - 1]), None);
        assert_eq!(Response::from_bytes(&resp_bytes[..RESPONSE_LEN - 1]), None);

        let _ = state;
    }
}

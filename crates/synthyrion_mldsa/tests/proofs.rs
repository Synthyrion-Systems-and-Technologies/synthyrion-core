// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — PROOFS of `synthyrion_mldsa` (ML-DSA-87), against FIPS 204 read as a specification.
//!
//! # Why this file exists and what it is NOT
//!
//! `tests/kat.rs` already replays NIST's ACVP vectors byte-for-byte. That is the conformance
//! proof and nothing here replaces it. What a KAT cannot do is say anything about inputs NIST
//! did not publish a vector for, and this crate is the post-quantum **authenticity floor** —
//! twelve crates in this workspace decide "is this genuine" by calling [`verify`]. Every one of
//! them is downstream of the question "does a wrong answer here ever come back `true`".
//!
//! So the properties below are written the other way up from the KATs: they take the *structure*
//! FIPS 204 mandates and re-derive it independently, then check the implementation against that
//! derivation. Concretely:
//!
//!   * The encoded **lengths** are recomputed here from the ML-DSA-87 row of FIPS 204 Table 2
//!     (k=8, ℓ=7, η=2, d=13, γ1=2^19, γ2=(q−1)/32, ω=75, λ=256), not read from the crate's
//!     `PK_LEN`/`SK_LEN`/`SIG_LEN`. Those constants are then checked *against* the derivation.
//!   * The **field ranges** inside pk and sk are checked by a bit-unpacker written in this file,
//!     from the encoding widths in FIPS 204 §7.2, sharing no code with `src/lib.rs`.
//!   * `tr` is recomputed with SHAKE-256 directly, from the one line in Algorithm 6 that defines
//!     it (`tr ← H(pkEncode(ρ,t1), 64)`), not by asking the crate what it cached.
//!   * The pure/internal **framing** is rebuilt from the text of Algorithm 2 rather than by
//!     calling the wrapper and comparing it to itself.
//!
//! A property written as `verify(pk, m, c, sign(sk, m, c, r))` proves only that the crate agrees
//! with itself. Every property here has an answer that exists before the crate is called.
//!
//! # What these proofs do NOT establish
//!
//!   * **Nothing about the hardness assumption.** That a lattice adversary cannot forge is a
//!     mathematical claim about MLWE/SelfTargetMSIS, not something a test can reach. What is
//!     proven here is that the *implementation* rejects everything the specification says it
//!     must — which is the part that has historically been where signature schemes actually break.
//!   * **Nothing about side channels.** Every operation here is measured by its output, never by
//!     its timing or its memory trace. `sk_decode`, the rejection loop and `mul_mod` are all
//!     data-dependent in ways this file is blind to.
//!   * **Nothing about the RNG.** `rnd` arrives as a parameter. P8 proves it is *mixed in* — that
//!     hedging is real and not a dropped argument — but where the bytes come from is entirely the
//!     caller's problem, and **no component of this tree owns that question.**
//!
//!     This line used to name a component that has never existed, which `docs` reported on
//!     2026-08-21. Substituting the nearest real name would have been worse than the falsehood:
//!     the only randomness crate here is a **deterministic** PCG32 whose own header calls it
//!     "reproducible", and reproducible bytes are exactly what hedged signing must never be given
//!     — reusing `rnd` across two signatures of different messages is a known key-recovery route.
//!     So the true sentence is the one that discloses the GAP: hedged signing needs a
//!     cryptographic entropy source, this workspace has none, and every caller is on its own until
//!     one exists.
//!   * **Nothing about key storage.** `sk` is a `Vec<u8>` in the clear at this layer.
//!
//!   P1  SIZES ARE THE SPEC'S SIZES — pk/sk/sig lengths recomputed from FIPS 204 Table 2 in this
//!       file, and the real outputs match them. A transcription slip in any parameter shows up here.
//!   P2  ρ IS SHARED AND tr IS THE HASH IT CLAIMS TO BE — over 12 seeds, sk[0..32] == pk[0..32]
//!       and sk[64..128] == SHAKE-256(pk, 64), recomputed here. A stale or mis-scoped `tr` unbinds
//!       the signature from the public key and is exactly a key-substitution hole.
//!   P3  KEY FIELDS ARE IN-DOMAIN — an independent bit-unpacker shows every t1 coefficient is a
//!       10-bit value, every s1/s2 codepoint is a legal η=2 codepoint (5,6,7 are NOT), and every
//!       t0 field is 13-bit. Out-of-range values would silently corrupt their neighbours in the
//!       packed stream, and an out-of-distribution secret is a broken secret.
//!   P4  THE PURE INTERFACE IS EXACTLY Algorithm 2's FRAMING — `sign(sk,M,ctx,rnd)` is
//!       byte-identical to `sign_internal(sk, 0x00‖|ctx|‖ctx‖M, rnd)`, rebuilt from the spec text.
//!   P5  (ctx, M) IS UNAMBIGUOUS — the length prefix is what stops `ctx‖M` from being re-split.
//!       Every split of one fixed 8-byte string is swept; a signature made at one split verifies
//!       at that split and NOWHERE else. Without the prefix this whole matrix would be diagonal-free.
//!   P6  AN OVERLONG CONTEXT IS REFUSED, NOT TRUNCATED — |ctx| ∈ 256..=320 returns None from `sign`
//!       and false from `verify`; 255 still works. A `as u8` cast here would alias ctx 256 onto ctx 0.
//!   P7  EVERY BYTE OF THE SIGNATURE IS LOAD-BEARING — exhaustive over c̃ (64 bytes) and the hint
//!       tail (83 bytes), strided over z. The hint tail is where malleability lives: a byte that
//!       can be changed without changing the verdict is a second valid encoding of one signature.
//!   P8  rnd IS ACTUALLY MIXED IN — rnd = 0 reproduces byte-for-byte (the deterministic variant),
//!       distinct rnd give distinct signatures, and all of them verify. This is the property that
//!       fails if the hedging argument is ever quietly dropped.
//!   P9  KEYS ARE BOUND, SWEPT AS A MATRIX — 6 keys × 6 signatures: accepts on the diagonal and
//!       nowhere else, so "wrong key rejected" is proven over a cross product, not one other key.
//!   P11 THE HINT ENCODING IS CANONICAL — no SECOND byte string decodes to the same signature.
//!       Found by mutation: P7's byte-flip sweep cannot reach this. Flipping a hint byte changes the
//!       hint *set*, so w1 moves and c̃ rejects for an unrelated reason — the sortedness check can be
//!       deleted outright and every one of P7's 300 positions still refutes. Malleability is not a
//!       changed signature, it is a re-spelled one: permute two positions within a row and the
//!       decoded hint set is bit-for-bit identical. Only the sortedness rule rejects it.
//!   P10 MALFORMED INPUT IS REJECTED, NEVER PANICS — every truncation of a real signature, several
//!       extensions, wrong-length keys, and structured garbage. Plus the NON-VACUITY CENSUS: how
//!       many accepts and how many rejects each property above actually produced. Without it, P5,
//!       P7, P9 and P10 are all green against a `verify` that returns `false` unconditionally.

use core::cell::{Cell, RefCell};

use synthyrion_crypto::keccak::shake256;
use synthyrion_mldsa::{keygen_internal, sign, sign_internal, verify, verify_internal, PK_LEN, SIG_LEN, SK_LEN};
use synthyrion_verify::{for_all, for_all_in};

// ---------------------------------------------------------------- the specification, restated ----
//
// FIPS 204, Table 2, the ML-DSA-87 row. Written out as literals so that a change to the crate's
// own constants cannot move the oracle with it.

const SPEC_Q: u32 = 8_380_417;
const SPEC_D: u32 = 13;
const SPEC_TAU: usize = 60;
const SPEC_LAMBDA: usize = 256;
const SPEC_GAMMA1: u32 = 1 << 19;
const SPEC_K: usize = 8;
const SPEC_L: usize = 7;
const SPEC_ETA: u32 = 2;
const SPEC_OMEGA: usize = 75;

/// `bitlen(x)` as FIPS 204 uses it: the number of bits in the binary expansion of `x`.
const fn bitlen(x: u32) -> usize {
    (u32::BITS - x.leading_zeros()) as usize
}

/// FIPS 204 §7.2: pkEncode = ρ (32 bytes) ‖ k polynomials of 256 coefficients at
/// `bitlen(q−1) − d` bits each.
const fn spec_pk_len() -> usize {
    32 + SPEC_K * (32 * (bitlen(SPEC_Q - 1) - SPEC_D as usize))
}

/// FIPS 204 §7.2: skEncode = ρ (32) ‖ K (32) ‖ tr (64) ‖ (ℓ+k) polys at `bitlen(2η)` bits
/// ‖ k polys at `d` bits.
const fn spec_sk_len() -> usize {
    32 + 32
        + 64
        + (SPEC_K + SPEC_L) * (32 * bitlen(2 * SPEC_ETA))
        + SPEC_K * (32 * SPEC_D as usize)
}

/// FIPS 204 §7.2: sigEncode = c̃ (λ/4 bytes) ‖ ℓ polys at `1 + bitlen(γ1 − 1)` bits ‖ ω + k bytes.
const fn spec_sig_len() -> usize {
    SPEC_LAMBDA / 4 + SPEC_L * (32 * (1 + bitlen(SPEC_GAMMA1 - 1))) + SPEC_OMEGA + SPEC_K
}

/// Byte offset at which z begins inside an encoded signature.
const Z_OFF: usize = SPEC_LAMBDA / 4;
/// Byte offset at which the hint tail begins.
const H_OFF: usize = spec_sig_len() - (SPEC_OMEGA + SPEC_K);

/// A little-endian bit-stream unpacker, written here from the encoding rule in FIPS 204 §7.1
/// (`SimpleBitPack`/`BitPack` lay coefficients down LSB-first with no per-coefficient padding).
/// It shares nothing with `src/lib.rs`'s `unpack_bits`; if the crate's packer drifts, one of the
/// two is wrong and P3 says which values came out.
fn unpack(data: &[u8], bits: usize, count: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let mut v: u64 = 0;
        for b in 0..bits {
            let bit = i * bits + b;
            let byte = data[bit / 8];
            v |= (((byte >> (bit % 8)) & 1) as u64) << b;
        }
        out.push(v as u32);
    }
    out
}

fn keypair(seed: u8) -> (Vec<u8>, Vec<u8>) {
    keygen_internal(&[seed; 32])
}

/// The framing of FIPS 204 Algorithm 2 line 10, built as bytes here rather than by calling the
/// crate: `M′ ← IntegerToBytes(0,1) ‖ IntegerToBytes(|ctx|,1) ‖ ctx ‖ M`.
fn spec_framing(ctx: &[u8], msg: &[u8]) -> Vec<u8> {
    let mut m = Vec::with_capacity(2 + ctx.len() + msg.len());
    m.push(0u8);
    m.push(ctx.len() as u8);
    m.extend_from_slice(ctx);
    m.extend_from_slice(msg);
    m
}

// ------------------------------------------------------------------------------------ P1 ----

#[test]
fn proof_p1_encoded_sizes_are_the_specs_sizes() {
    // The derivation, then the constants, then the actual bytes. All three must agree.
    assert_eq!(spec_pk_len(), 2592, "FIPS 204 Table 2 arithmetic for pk");
    assert_eq!(spec_sk_len(), 4896, "FIPS 204 Table 2 arithmetic for sk");
    assert_eq!(spec_sig_len(), 4627, "FIPS 204 Table 2 arithmetic for sig");

    assert_eq!(PK_LEN, spec_pk_len(), "PK_LEN drifted from the spec");
    assert_eq!(SK_LEN, spec_sk_len(), "SK_LEN drifted from the spec");
    assert_eq!(SIG_LEN, spec_sig_len(), "SIG_LEN drifted from the spec");

    // And the emitted objects are those sizes, not merely the constants.
    let v = for_all_in(0, 5, |s| {
        let (pk, sk) = keypair(s as u8);
        let sig = sign(&sk, b"size check", b"synt", &[s as u8; 32]).expect("sign");
        pk.len() == spec_pk_len() && sk.len() == spec_sk_len() && sig.len() == spec_sig_len()
    });
    assert!(v.is_proven_nonvacuous(), "size mismatch at seed {:?}", v.counterexample());
    assert_eq!(v.cases(), 6);

    // β = τ·η, the quantity the norm checks are stated in terms of, is the spec's β.
    assert_eq!(SPEC_TAU * SPEC_ETA as usize, 120, "β = τ·η for ML-DSA-87");
}

// ------------------------------------------------------------------------------------ P2 ----

#[test]
fn proof_p2_rho_is_shared_and_tr_is_the_hash_of_the_public_key() {
    let v = for_all_in(1, 12, |s| {
        let (pk, sk) = keypair(s as u8);
        // FIPS 204 Alg 6: skEncode(ρ, K, tr, ...) — ρ is the SAME 32 bytes that head pkEncode.
        let rho_shared = pk[..32] == sk[..32];
        // FIPS 204 Alg 6 line 8: tr ← H(pkEncode(ρ, t1), 64), H = SHAKE-256. Recomputed here.
        let mut tr = [0u8; 64];
        shake256(&pk, &mut tr);
        rho_shared && sk[64..128] == tr
    });
    assert!(v.is_proven_nonvacuous(), "ρ/tr binding broken at seed {:?}", v.counterexample());
    assert_eq!(v.cases(), 12);

    // Non-vacuity for the hash half: tr must not be some constant that happens to match. Two
    // different keys have different tr, and neither tr is all-zero.
    let (pk_a, sk_a) = keypair(0x21);
    let (_pk_b, sk_b) = keypair(0x22);
    assert_ne!(sk_a[64..128], sk_b[64..128], "tr is key-dependent");
    assert!(sk_a[64..128].iter().any(|&b| b != 0), "tr is not a zero field");
    // And it is genuinely a hash OF THE PUBLIC KEY: perturbing the pk changes the recomputed tr.
    let mut pk_bad = pk_a.clone();
    pk_bad[100] ^= 1;
    let mut tr_bad = [0u8; 64];
    shake256(&pk_bad, &mut tr_bad);
    assert_ne!(sk_a[64..128], tr_bad, "tr would match a pk it was not taken over");
}

// ------------------------------------------------------------------------------------ P3 ----

#[test]
fn proof_p3_key_fields_are_in_their_specified_domains() {
    // The 3-bit η codepoint alphabet: BitPack stores η − c for c ∈ [−η, η], so with η = 2 the
    // legal codepoints are 0..=4 and 5, 6 and 7 are NOT reachable from any legal secret.
    let eta_bits = bitlen(2 * SPEC_ETA); // 3
    let t1_bits = bitlen(SPEC_Q - 1) - SPEC_D as usize; // 10
    assert_eq!((eta_bits, t1_bits), (3, 13 - 3), "encoding widths from FIPS 204 §7.2");

    // `for_all` takes an `Fn`, so the census counters live behind cells.
    let t1_seen_high = Cell::new(false); // did any t1 coefficient use the top bits at all?
    let eta_codepoints = RefCell::new([0usize; 8]);

    let v = for_all_in(1, 10, |s| {
        let (pk, sk) = keypair(s as u8);

        // pk = ρ ‖ k · SimpleBitPack(t1, 10 bits). Every coefficient must be a 10-bit value.
        let mut ok = true;
        for r in 0..SPEC_K {
            let start = 32 + r * (32 * t1_bits);
            let coeffs = unpack(&pk[start..start + 32 * t1_bits], t1_bits, 256);
            for c in coeffs {
                if c >= (1 << t1_bits) {
                    ok = false;
                }
                if c >= 1 << (t1_bits - 1) {
                    t1_seen_high.set(true);
                }
            }
        }

        // sk = ρ ‖ K ‖ tr ‖ (ℓ+k) · BitPack(s, 3 bits) ‖ k · BitPack(t0, 13 bits).
        let mut off = 128;
        for _ in 0..(SPEC_K + SPEC_L) {
            let width = 32 * eta_bits;
            for c in unpack(&sk[off..off + width], eta_bits, 256) {
                eta_codepoints.borrow_mut()[c as usize] += 1;
                if c > 2 * SPEC_ETA {
                    ok = false; // codepoint 5, 6 or 7 — no legal secret encodes to these
                }
            }
            off += width;
        }
        for _ in 0..SPEC_K {
            let width = 32 * SPEC_D as usize;
            for c in unpack(&sk[off..off + width], SPEC_D as usize, 256) {
                if c >= (1 << SPEC_D) {
                    ok = false;
                }
            }
            off += width;
        }
        assert_eq!(off, spec_sk_len(), "sk field layout consumed the whole key");
        ok
    });
    assert!(v.is_proven_nonvacuous(), "key field out of domain at seed {:?}", v.counterexample());
    assert_eq!(v.cases(), 10);

    // NON-VACUITY: a check that "no coefficient exceeds 10 bits" would also pass on an all-zero
    // key. Show the fields are actually populated across their range.
    assert!(t1_seen_high.get(), "t1 never used its high bits — the range check proved nothing");
    let cps = eta_codepoints.borrow();
    for cp in 0..=(2 * SPEC_ETA as usize) {
        assert!(cps[cp] > 0, "η codepoint {cp} never occurred — range check is vacuous");
    }
    for cp in (2 * SPEC_ETA as usize + 1)..8 {
        assert_eq!(cps[cp], 0, "illegal η codepoint {cp} was emitted");
    }
}

// ------------------------------------------------------------------------------------ P4 ----

#[test]
fn proof_p4_the_pure_interface_is_exactly_algorithm_2s_framing() {
    let (pk, sk) = keypair(0x41);
    let v = for_all(
        [
            (&b""[..], &b""[..]),
            (&b""[..], &b"message with an empty context"[..]),
            (&b"synt-ai-gate"[..], &b""[..]),
            (&b"synt-ai-gate"[..], &b"this model output is genuine"[..]),
            (&b"\x00\x01\x02"[..], &b"\xff\xfe"[..]),
        ],
        |&(ctx, msg)| {
            let rnd = [0x5Au8; 32];
            let via_pure = sign(sk.as_slice(), msg, ctx, &rnd).expect("pure sign");
            let framed = spec_framing(ctx, msg);
            let via_internal = sign_internal(&sk, &[&framed], &rnd).expect("internal sign");
            // Byte-identical, and each verifies through the other's door.
            via_pure == via_internal
                && verify_internal(&pk, &[&framed], &via_pure)
                && verify(&pk, msg, ctx, &via_internal)
        },
    );
    assert!(v.is_proven_nonvacuous(), "framing mismatch for {:?}", v.counterexample());
    assert_eq!(v.cases(), 5);

    // The 0x00 prefix is the domain separator between pure and pre-hashed ML-DSA. A signature made
    // over the framing WITHOUT it must not verify through the pure interface.
    let msg = b"domain separation matters";
    let ctx = b"synt";
    let unframed = sign_internal(&sk, &[&ctx[..], &msg[..]], &[0u8; 32]).expect("sign");
    assert!(!verify(&pk, msg, ctx, &unframed), "unframed signature accepted by the pure interface");
}

// ------------------------------------------------------------------------------------ P5 ----

#[test]
fn proof_p5_the_context_length_prefix_makes_the_split_unambiguous() {
    let (pk, sk) = keypair(0x51);
    // One fixed 8-byte string; every way of cutting it into (ctx, msg).
    const S: &[u8; 8] = b"ABCDEFGH";
    let sigs: Vec<Vec<u8>> = (0..=8)
        .map(|i| sign(&sk, &S[i..], &S[..i], &[0x77u8; 32]).expect("sign"))
        .collect();

    let mut accepts = 0usize;
    let mut rejects = 0usize;
    for (i, sig) in sigs.iter().enumerate() {
        for j in 0..=8usize {
            let got = verify(&pk, &S[j..], &S[..j], sig);
            if i == j {
                assert!(got, "signature at split {i} did not verify at its own split");
                accepts += 1;
            } else {
                assert!(!got, "signature at split {i} ALSO verified at split {j} — ctx/msg confusion");
                rejects += 1;
            }
        }
    }
    assert_eq!((accepts, rejects), (9, 72), "the full 9×9 split matrix was swept");
    // And the underlying signatures are genuinely different objects, not one signature nine times.
    let mut uniq = sigs.clone();
    uniq.sort();
    uniq.dedup();
    assert_eq!(uniq.len(), 9, "the nine splits produced nine distinct signatures");
}

// ------------------------------------------------------------------------------------ P6 ----

#[test]
fn proof_p6_an_overlong_context_is_refused_not_truncated() {
    let (pk, sk) = keypair(0x61);
    let msg = b"bounded context";

    // 255 is the last legal length and still works end to end.
    let ctx255 = vec![0xAAu8; 255];
    let sig = sign(&sk, msg, &ctx255, &[0u8; 32]).expect("|ctx| = 255 is legal");
    assert!(verify(&pk, msg, &ctx255, &sig));

    // 256..=320 must be refused. A `ctx.len() as u8` without the guard would alias 256 onto 0,
    // so the interesting failure is not a panic, it is a silent aliasing.
    let v = for_all_in(256, 320, |n| {
        let ctx = vec![0xAAu8; n as usize];
        sign(&sk, msg, &ctx, &[0u8; 32]).is_none() && !verify(&pk, msg, &ctx, &sig)
    });
    assert!(v.is_proven_nonvacuous(), "overlong ctx accepted at {:?}", v.counterexample());
    assert_eq!(v.cases(), 65);

    // The specific aliasing: a 256-byte context must not be treated as the empty context.
    let ctx256 = vec![0xAAu8; 256];
    let sig_empty = sign(&sk, msg, b"", &[0u8; 32]).expect("sign");
    assert!(!verify(&pk, msg, &ctx256, &sig_empty), "|ctx| = 256 aliased onto |ctx| = 0");
}

// ------------------------------------------------------------------------------------ P7 ----

#[test]
fn proof_p7_every_byte_of_the_signature_is_load_bearing() {
    let (pk, sk) = keypair(0x71);
    let msg = b"transfer authority to the holder of this key";
    let ctx = b"money-movement";
    let sig = sign(&sk, msg, ctx, &[0x13u8; 32]).expect("sign");
    assert!(verify(&pk, msg, ctx, &sig), "the honest signature verifies (else P7 is vacuous)");
    assert_eq!(sig.len(), spec_sig_len());

    // The positions swept. c̃ and the hint tail are covered EXHAUSTIVELY: c̃ is the commitment the
    // whole verdict hangs on, and the hint tail is where a second valid encoding of one signature
    // would live (HintBitUnpack's sortedness / count / zero-padding checks). z is swept on a stride
    // plus both boundary bytes of each of the ℓ = 7 packed polynomials, because 4480 verifications
    // at ~11 ms each is not a cost this suite should carry on every run.
    let mut positions: Vec<usize> = (0..Z_OFF).collect();
    positions.extend(H_OFF..spec_sig_len());
    positions.extend((Z_OFF..H_OFF).step_by(32));
    for p in 0..SPEC_L {
        positions.push(Z_OFF + p * 640);
        positions.push(Z_OFF + p * 640 + 639);
    }
    positions.sort_unstable();
    positions.dedup();

    // Coverage of the two exhaustively-swept regions, counted from the position set itself.
    let ctilde_seen = positions.iter().filter(|&&i| i < Z_OFF).count();
    let hint_seen = positions.iter().filter(|&&i| i >= H_OFF).count();

    let v = for_all(positions.clone(), |&i| {
        let mut bad = sig.clone();
        bad[i] ^= 0x01;
        let a = !verify(&pk, msg, ctx, &bad);
        // A second, structurally different perturbation of the same byte: flipping the top bit
        // reaches encoding positions that flipping bit 0 does not (e.g. a hint index's high bits).
        let mut bad2 = sig.clone();
        bad2[i] ^= 0x80;
        let b = !verify(&pk, msg, ctx, &bad2);
        a && b
    });
    assert!(
        v.is_proven_nonvacuous(),
        "signature byte {:?} can be changed without changing the verdict",
        v.counterexample()
    );
    assert_eq!(ctilde_seen, Z_OFF, "c̃ swept exhaustively (64 bytes)");
    assert_eq!(hint_seen, SPEC_OMEGA + SPEC_K, "hint tail swept exhaustively (83 bytes)");
    assert!(v.cases() >= 280, "sweep was not truncated: {} positions", v.cases());
}

// ------------------------------------------------------------------------------------ P8 ----

#[test]
fn proof_p8_rnd_is_actually_mixed_into_the_signature() {
    let (pk, sk) = keypair(0x81);
    let msg = b"hedged signing";
    let ctx = b"synt";

    // The deterministic variant (rnd = 0) is reproducible byte-for-byte.
    let d1 = sign(&sk, msg, ctx, &[0u8; 32]).expect("sign");
    let d2 = sign(&sk, msg, ctx, &[0u8; 32]).expect("sign");
    assert_eq!(d1, d2, "rnd = 0 is the deterministic variant and must reproduce");

    // Distinct rnd give DISTINCT signatures — the check that fails if `rnd` is ever dropped on the
    // floor, which would silently turn a hedged signer into a deterministic one — and all verify.
    let sigs = RefCell::new(vec![d1.clone()]);
    let v = for_all_in(1, 8, |r| {
        let s = sign(&sk, msg, ctx, &[r as u8; 32]).expect("sign");
        let fresh = !sigs.borrow().contains(&s);
        sigs.borrow_mut().push(s.clone());
        fresh && verify(&pk, msg, ctx, &s)
    });
    assert!(v.is_proven_nonvacuous(), "rnd was ignored at {:?}", v.counterexample());
    assert_eq!(v.cases(), 8);
    assert_eq!(sigs.borrow().len(), 9, "nine distinct signatures over one message");

    // A one-bit change in rnd is enough — the mixing is not a coarse bucketing.
    let mut rnd = [0u8; 32];
    rnd[31] = 1;
    let near = sign(&sk, msg, ctx, &rnd).expect("sign");
    assert_ne!(near, d1, "a single-bit rnd change did not move the signature");
    assert!(verify(&pk, msg, ctx, &near));
}

// ------------------------------------------------------------------------------------ P9 ----

#[test]
fn proof_p9_signatures_are_bound_to_their_key_over_a_full_matrix() {
    const N: usize = 6;
    let keys: Vec<(Vec<u8>, Vec<u8>)> = (0..N).map(|i| keypair(0x90 + i as u8)).collect();
    let msg = b"one message, six keys";
    let ctx = b"synt-key-binding";
    let sigs: Vec<Vec<u8>> = keys
        .iter()
        .enumerate()
        .map(|(i, (_, sk))| sign(sk, msg, ctx, &[i as u8; 32]).expect("sign"))
        .collect();

    // All six public keys are genuinely different, or the matrix below is meaningless.
    let mut pks: Vec<&Vec<u8>> = keys.iter().map(|(pk, _)| pk).collect();
    pks.sort();
    pks.dedup();
    assert_eq!(pks.len(), N, "six distinct public keys");

    let mut accepts = 0usize;
    let mut rejects = 0usize;
    for (i, sig) in sigs.iter().enumerate() {
        for (j, key) in keys.iter().enumerate() {
            let got = verify(&key.0, msg, ctx, sig);
            if i == j {
                assert!(got, "signature {i} failed under its own key");
                accepts += 1;
            } else {
                assert!(!got, "signature {i} verified under key {j}");
                rejects += 1;
            }
        }
    }
    assert_eq!((accepts, rejects), (N, N * N - N), "the whole 6×6 matrix was swept");
}

// ----------------------------------------------------------------------------------- P11 ----

#[test]
fn proof_p11_the_hint_encoding_admits_no_second_spelling() {
    // FIPS 204 §7.2 HintBitPack: the hint tail is ω position bytes followed by k running counts,
    // so row i owns positions [count[i−1], count[i]) and MUST list them in strictly increasing
    // order. Reordering a row is the canonical second-spelling: the decoded SET is unchanged, so
    // w1, µ and c̃ are all unchanged, and only Algorithm 21's sortedness rule stands between the
    // implementation and two byte strings that are one signature.
    let pos_off = H_OFF;
    let cnt_off = H_OFF + SPEC_OMEGA;

    let mut swaps_tried = 0usize;
    let mut dups_tried = 0usize;
    let mut pad_tried = 0usize;

    // Several keys, because how many hints a signature carries — and therefore whether any row has
    // two positions to swap — depends on the rejection loop's outcome.
    for seed in 0xC0u8..0xC8 {
        let (pk, sk) = keypair(seed);
        let msg = b"canonical encoding or nothing";
        let ctx = b"synt-malleability";
        let sig = sign(&sk, msg, ctx, &[seed; 32]).expect("sign");
        assert!(verify(&pk, msg, ctx, &sig), "honest signature verifies");

        let counts: Vec<usize> = (0..SPEC_K).map(|i| sig[cnt_off + i] as usize).collect();
        let mut lo = 0usize;
        for &hi in &counts {
            assert!(hi >= lo && hi <= SPEC_OMEGA, "running counts are monotone and bounded");
            // (a) Reorder: swap two positions inside one row. Same set, different bytes.
            for j in lo..hi.saturating_sub(1) {
                let mut re = sig.clone();
                re.swap(pos_off + j, pos_off + j + 1);
                assert_ne!(re, sig, "the swap changed the encoding");
                assert!(
                    !verify(&pk, msg, ctx, &re),
                    "an out-of-order hint row re-spelled the SAME signature and still verified \
                     (seed {seed:02x}, row bytes {lo}..{hi}) — signatures are malleable"
                );
                swaps_tried += 1;
            }
            // (b) Duplicate: repeat a position. Decodes to a hint set of lower weight if the
            //     duplicate is tolerated, so the count field no longer determines the weight.
            if hi > lo + 1 {
                let mut dup = sig.clone();
                dup[pos_off + lo + 1] = dup[pos_off + lo];
                assert!(!verify(&pk, msg, ctx, &dup), "a duplicated hint position was accepted");
                dups_tried += 1;
            }
            lo = hi;
        }

        // (c) Padding beyond the last used position must be zero — the other way to spell one
        //     signature twice. (This is the check P7 does reach; kept here so the canonicity claim
        //     is stated in one place.)
        for j in lo..SPEC_OMEGA {
            assert_eq!(sig[pos_off + j], 0, "padding is emitted as zero");
            let mut pad = sig.clone();
            pad[pos_off + j] = 0xAB;
            assert!(!verify(&pk, msg, ctx, &pad), "nonzero hint padding was accepted");
            pad_tried += 1;
        }
    }

    // NON-VACUITY. Every assertion above is inside a loop whose trip count depends on how many
    // hints the signatures happened to carry. If no row ever had two positions, the malleability
    // claim would be green having tested nothing at all — which is exactly the shape of the bug
    // this property exists to catch.
    assert!(swaps_tried >= 8, "only {swaps_tried} reorderings were reachable — P11 is near-vacuous");
    assert!(dups_tried >= 4, "only {dups_tried} duplications were reachable");
    assert!(pad_tried >= 8, "only {pad_tried} padding positions were reachable");
}

// ----------------------------------------------------------------------------------- P10 ----

#[test]
fn proof_p10_malformed_input_is_rejected_and_the_census_is_nonvacuous() {
    let (pk, sk) = keypair(0xA0);
    let msg = b"census";
    let ctx = b"synt";
    let sig = sign(&sk, msg, ctx, &[0x0Fu8; 32]).expect("sign");
    assert!(verify(&pk, msg, ctx, &sig));

    // Every truncation. `verify` must be false for all of them and must not panic on the short
    // buffer — a length check that ran after an index would be a panic, not a rejection.
    let v = for_all_in(0, (spec_sig_len() - 1) as u64, |n| !verify(&pk, msg, ctx, &sig[..n as usize]));
    assert!(v.is_proven_nonvacuous(), "truncation to {:?} verified", v.counterexample());
    assert_eq!(v.cases(), spec_sig_len() as u64);

    // Extensions.
    let v = for_all_in(1, 64, |extra| {
        let mut long = sig.clone();
        long.extend(core::iter::repeat_n(0u8, extra as usize));
        !verify(&pk, msg, ctx, &long)
    });
    assert!(v.is_proven_nonvacuous(), "extension by {:?} verified", v.counterexample());
    assert_eq!(v.cases(), 64);

    // Wrong-length public keys, including the empty one and one byte either side of PK_LEN.
    let v = for_all(
        [0usize, 1, 31, 32, PK_LEN - 1, PK_LEN + 1, SK_LEN],
        |&n| {
            let mut bad = pk.clone();
            bad.resize(n, 0);
            !verify(&bad, msg, ctx, &sig)
        },
    );
    assert!(v.is_proven_nonvacuous(), "pk of length {:?} verified", v.counterexample());
    assert_eq!(v.cases(), 7);

    // Structured garbage of the RIGHT length: all-zero, all-ones, and a counting pattern. These
    // are the shapes that get past a naive length check.
    for filler in [0x00u8, 0xFF, 0x5A] {
        let junk = vec![filler; spec_sig_len()];
        assert!(!verify(&pk, msg, ctx, &junk), "constant-{filler:02x} signature verified");
        let junk_pk = vec![filler; PK_LEN];
        assert!(!verify(&junk_pk, msg, ctx, &sig), "constant-{filler:02x} public key verified");
    }
    let counting: Vec<u8> = (0..spec_sig_len()).map(|i| i as u8).collect();
    assert!(!verify(&pk, msg, ctx, &counting), "counting-pattern signature verified");

    // Signing with a malformed secret key returns None rather than a signature over nothing.
    for n in [0usize, SK_LEN - 1, SK_LEN + 1] {
        let mut bad = sk.clone();
        bad.resize(n, 0);
        assert!(sign(&bad, msg, ctx, &[0u8; 32]).is_none(), "signed with a {n}-byte sk");
    }
    // ...and an sk of the right length full of illegal η codepoints (0xFF gives codepoints 7).
    assert!(
        sign(&vec![0xFFu8; SK_LEN], msg, ctx, &[0u8; 32]).is_none(),
        "signed with an out-of-distribution secret"
    );

    // NON-VACUITY CENSUS. Everything above asserts a rejection; this pins down that `verify` is
    // capable of the other answer under the same conditions, and how often each occurred.
    let mut accepts = 0usize;
    let mut rejects = 0usize;
    for s in 0..4u8 {
        let (p, k) = keypair(0xB0 + s);
        let good = sign(&k, msg, ctx, &[s; 32]).expect("sign");
        if verify(&p, msg, ctx, &good) {
            accepts += 1;
        } else {
            rejects += 1;
        }
        let mut bad = good.clone();
        bad[Z_OFF] ^= 0x40;
        if verify(&p, msg, ctx, &bad) {
            accepts += 1;
        } else {
            rejects += 1;
        }
    }
    assert_eq!((accepts, rejects), (4, 4), "verify produces BOTH answers: 4 accepts, 4 rejects");
}

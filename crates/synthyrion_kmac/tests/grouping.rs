// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `src/lib.rs` is an
// INNER attribute and reaches none of it. `forbid` — unlike `deny` — cannot be lifted by an inner
// `#[allow(unsafe_code)]`.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING for `synthyrion_kmac`: **the seven public entry points, the incremental `bytepad`
//! accounting and the cSHAKE fallback held to account as ONE construction**, against a second
//! implementation written from SP 800-185's own definitions.
//!
//! # What this file asks that neither existing suite can
//!
//! `src/tests.rs` drives the 10 published NIST sample vectors; `tests/kat.rs` drives 33 ACVP
//! answers. Both are the same kind of evidence: *this input produces that output*. They are strong
//! and they are also **fixed points** — every one of them uses one of three key lengths and one of
//! two message lengths, so the machinery between the inputs is only ever exercised at the handful of
//! offsets NIST happened to publish.
//!
//! * **K1 — THE INCREMENTAL `bytepad` IS AN OPTIMISATION NOBODY HAS CHECKED AGAINST THE SPEC.**
//!   `Feed`'s own documentation says so out loud: *"SP 800-185 defines `bytepad(X, w)` over a fully
//!   materialised byte string. Materialising it would mean allocating a buffer as large as the key…
//!   It is not necessary."* That is a correctness ARGUMENT, and no test in the crate turns it into a
//!   measurement. K1 builds the materialised form — `bytepad(encode_string(K), w) || X ||
//!   right_encode(L)` as one `Vec`, absorbed in a single call into `synthyrion_crypto`'s raw cSHAKE sponge
//!   — and requires it to equal the incremental result for **every key length from 0 to twice the
//!   rate**, on both sponges. Two independent answers, failing on disagreement, which is the rule
//!   this estate keeps re-learning. ⚠ **This is the only test in the crate that does not take the
//!   crate's own `Feed` as the definition of the answer.**
//! * **K2 — SEVEN ENTRY POINTS, ONE FUNCTION.** `kmac128`/`kmac256`/`kmac128_bits`/`kmac256_bits`/
//!   `kmac128_xof`/`kmac256_xof`/`kmac256_tag` are seven doors into one `kmac_into`. K2 pins every
//!   identity between them over a corpus, so a change to one door cannot silently move another.
//! * **K3 — IS THE `(K, X, S)` BOUNDARY UNAMBIGUOUS ACROSS EVERY RE-SPLIT AT ONCE?** The crate docs
//!   say the encodings exist so that *"no two distinct `(K, X, S)` triples produce the same absorbed
//!   byte string"*, and give `K="ab", X="c"` vs `K="a", X="bc"` as the example.
//!   `src/tests.rs::key_and_message_boundary_is_unambiguous` drives that ONE split, and
//!   `customization_string_actually_separates` drives ONE pair of `S` values. K3 drives all 91
//!   re-splits of a fixed byte string across the three inputs as one corpus and requires 91
//!   distinct tags. ⚠ **And it says out loud what that corpus cannot see** — see its own comment.
//! * **K4 — THE cSHAKE→SHAKE FALLBACK IS A CLIFF, AND CLIFFS ARE WHERE OFF-BY-ONES LIVE.** The
//!   fallback fires on `n.is_empty() && s.is_empty()`, and it changes the DOMAIN BYTE. K4 checks the
//!   step on both sides — one empty and the other not — and that KMAC can never reach it.
//! * **K5 — IS "A TAG CANNOT BE TRUNCATED INTO A SHORTER VALID TAG" A PROPERTY OF THE STANDARD OR OF
//!   ONE ENTRY POINT?** 🚨 See the finding.
//!
//! # 🚨 FINDING — what driving the whole construction refuted
//!
//! **K5 — `kmac256`'s docstring states a truncation property as a fact about the standard, and the
//! crate's own `*_bits` entry point does not have it.** Verbatim:
//!
//! > *"asking for 32 bytes and asking for 64 bytes give unrelated results and neither is a prefix of
//! > the other. **That is deliberate in the standard: a tag cannot be truncated into a shorter valid
//! > tag.**"*
//!
//! True of `kmac256`, which derives `L` from `out.len()`. **Not true of `kmac256_bits`**, which
//! takes `L` from the caller: `kmac256_bits(k, d, c, 512, &mut [0u8; 32])` returns exactly the first
//! 32 bytes of the 64-byte `kmac256_tag`, because `L` is what gets absorbed and the squeeze is a
//! stream. So the construction does NOT forbid producing a valid truncation of a longer tag — one
//! entry point forbids it by never asking, and the other, added for ACVP coverage, hands it over.
//! `k5` drives it. ✅ **No shipped verifier is reachable this way** — `kmac256_verify` takes
//! `[u8; TAG_BYTES]` and `synthyrion_macalg::Mac::tag` routes through `kmac256_tag` — so this is a
//! docstring that over-claims, not a live break. It is recorded because the sentence is the kind a
//! future caller reads as permission.
//!
//! ✅ **THE DOCSTRING WAS CORRECTED 2026-08-31 (lane MC), NOT DELETED.** `kmac256` now carries the
//! over-claiming sentence verbatim under a "CORRECTED" heading, splits the true half (different `L`
//! ⇒ unrelated streams — the standard's) from the false one (a fixed `L` squeeze is
//! prefix-consistent, so truncation is always obtainable — not forbidden by anything), states the
//! weaker guarantee that IS the standard's (the truncation is not a valid KMAC tag of the shorter
//! length, so a verifier recomputing at its own width rejects it), and names `kmac256_bits` as the
//! entry point that exposes it. `kmac256_bits` carries the matching warning at its own definition,
//! because a caller reading `kmac256_bits` may never open `kmac256`. **`k5` is unchanged — it was
//! already asserting the behaviour rather than the sentence, which is why the correction did not
//! move it.**
//!
//! # ✅ WHAT IS DEFENCE AND NOT COVERAGE
//!
//! **`k4`'s "KMAC can never take the cSHAKE fallback" arm is unfalsifiable through the public API,
//! and it says so.** `kmac_into` passes `KMAC_NAME` — a private `const` this test cannot reach and a
//! caller cannot influence — as `n`, and `KMAC_NAME` is never empty. There is no input to any public
//! function that makes the fallback fire on a KMAC path, so no test can make that arm go red from
//! outside. What `k4` CAN do, and does, is pin the fallback's own step function on the cSHAKE
//! entry points where a caller does control `n` and `s`; the KMAC arm is asserted as a
//! consequence — real, and defence rather than coverage.

use synthyrion_crypto::keccak::{shake128, shake256, Xof};
use synthyrion_kmac::{
    cshake128, cshake256, kmac128, kmac128_bits, kmac128_xof, kmac256, kmac256_bits, kmac256_tag,
    kmac256_verify, kmac256_xof, TAG_BYTES,
};

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// A SECOND IMPLEMENTATION, WRITTEN FROM SP 800-185 §2.3 AND §4.3 — the independent answer
// ─────────────────────────────────────────────────────────────────────────────────────────────────
//
// Deliberately naive and deliberately allocating. It exists to disagree with `src/lib.rs`, so it
// must not share `src/lib.rs`'s shape: where the crate absorbs incrementally and counts, this
// materialises the whole byte string and lets `Vec::len` do the counting. Nothing here is copied
// from the crate — it is transcribed from the specification's definitions, which are facts.

/// SP 800-185: `left_encode(x)` — the byte count, then `x` big-endian, minimum one value byte.
fn spec_left_encode(x: u64) -> Vec<u8> {
    let be = x.to_be_bytes();
    let first = be.iter().position(|b| *b != 0).unwrap_or(7);
    let mut v = vec![(8 - first) as u8];
    v.extend_from_slice(&be[first..]);
    v
}

/// SP 800-185: `right_encode(x)` — `x` big-endian, then the byte count as a suffix.
fn spec_right_encode(x: u64) -> Vec<u8> {
    let be = x.to_be_bytes();
    let first = be.iter().position(|b| *b != 0).unwrap_or(7);
    let mut v = be[first..].to_vec();
    v.push((8 - first) as u8);
    v
}

/// SP 800-185: `encode_string(S)` = `left_encode(len(S) in BITS) || S`.
fn spec_encode_string(s: &[u8]) -> Vec<u8> {
    let mut v = spec_left_encode(s.len() as u64 * 8);
    v.extend_from_slice(s);
    v
}

/// SP 800-185: `bytepad(X, w)` = `left_encode(w) || X`, zero-filled to a multiple of `w`.
fn spec_bytepad(x: &[u8], w: usize) -> Vec<u8> {
    let mut v = spec_left_encode(w as u64);
    v.extend_from_slice(x);
    while !v.len().is_multiple_of(w) {
        v.push(0);
    }
    v
}

/// SP 800-185 §4.3, materialised: cSHAKE(`bytepad(encode_string(K), w) || X || right_encode(L)`,
/// L, "KMAC", S). Absorbed in ONE call, so the crate's incremental accounting has nothing to hide
/// behind.
fn spec_kmac(algo256: bool, key: &[u8], data: &[u8], custom: &[u8], l_bits: u64, out: &mut [u8]) {
    let mut x = Xof::if_256(algo256);
    let w = x.rate();

    // The cSHAKE header, also materialised: bytepad(encode_string(N) || encode_string(S), w).
    let mut header = spec_encode_string(b"KMAC");
    header.extend_from_slice(&spec_encode_string(custom));
    x.absorb(&spec_bytepad(&header, w));

    let mut body = spec_bytepad(&spec_encode_string(key), w);
    body.extend_from_slice(data);
    body.extend_from_slice(&spec_right_encode(l_bits));
    x.absorb(&body);
    x.squeeze(out);
}

/// Tiny shim so `spec_kmac` reads as one function rather than two.
trait Pick {
    fn if_256(algo256: bool) -> Xof;
}
impl Pick for Xof {
    fn if_256(algo256: bool) -> Xof {
        if algo256 {
            Xof::cshake256_raw()
        } else {
            Xof::cshake128_raw()
        }
    }
}

fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        s.push(char::from_digit(u32::from(x >> 4), 16).unwrap());
        s.push(char::from_digit(u32::from(x & 15), 16).unwrap());
    }
    s
}

/// A deterministic sweep source — drives inputs, never keys that protect anything. Determinism is
/// what makes a failing round reproducible.
struct Sweep(u64);
impl Sweep {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| (self.next() & 0xff) as u8).collect()
    }
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// K1 — the incremental bytepad against the materialised spec, across every rate boundary
// ─────────────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn k1_the_incremental_bytepad_equals_the_materialised_spec_at_every_key_length_to_twice_the_rate() {
    // The two rates this crate runs at, named rather than assumed — and checked against the sponge
    // itself, because a wrong `rate()` would make BOTH implementations wrong in the same way.
    assert_eq!(Xof::cshake128_raw().rate(), 168, "cSHAKE-128 rate");
    assert_eq!(Xof::cshake256_raw().rate(), 136, "cSHAKE-256 rate");

    let mut s = Sweep(0x00C0_FFEE_1234_5678);
    let data = (0u8..=0xC7).collect::<Vec<u8>>();

    for (algo256, rate) in [(false, 168usize), (true, 136usize)] {
        // 0 ..= 2*rate covers: the empty key, the key that exactly fills the padded block, the key
        // one byte over it (the wrap `end_bytepad` computes with `written % w`), and the key that
        // fills two blocks. Those are the offsets no published vector visits.
        for klen in 0..=(2 * rate) {
            let key = s.bytes(klen);
            for custom in [b"".as_slice(), b"My Tagged Application".as_slice()] {
                let mut mine = [0u8; 64];
                let mut spec = [0u8; 64];
                if algo256 {
                    kmac256(&key, &data, custom, &mut mine);
                } else {
                    kmac128(&key, &data, custom, &mut mine);
                }
                spec_kmac(algo256, &key, &data, custom, 512, &mut spec);
                assert_eq!(
                    hex(&mine),
                    hex(&spec),
                    "INCREMENTAL bytepad DISAGREED WITH THE MATERIALISED SPEC: \
                     algo256={algo256} rate={rate} klen={klen} S={}",
                    custom.len()
                );
            }
        }
    }
}

#[test]
fn k1b_the_customization_string_crosses_the_same_boundaries_and_still_agrees() {
    // The key goes through `bytepad` in the BODY; `S` goes through `bytepad` in the cSHAKE HEADER,
    // jointly with the function name. That is a second, differently-shaped padded region, and K1
    // above holds `S` at two fixed lengths. This one sweeps it instead.
    let mut s = Sweep(0x0BAD_F00D_5EED);
    let key = (0x40u8..=0x5F).collect::<Vec<u8>>();
    let data = s.bytes(37);

    for (algo256, rate) in [(false, 168usize), (true, 136usize)] {
        for slen in 0..=(2 * rate) {
            let custom = s.bytes(slen);
            let mut mine = [0u8; 32];
            let mut spec = [0u8; 32];
            if algo256 {
                kmac256(&key, &data, &custom, &mut mine);
            } else {
                kmac128(&key, &data, &custom, &mut mine);
            }
            spec_kmac(algo256, &key, &data, &custom, 256, &mut spec);
            assert_eq!(hex(&mine), hex(&spec), "algo256={algo256} rate={rate} slen={slen}");
        }
    }
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// K2 — seven entry points, one function
// ─────────────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn k2_every_entry_point_is_the_same_construction_reached_a_different_way() {
    let mut s = Sweep(0xDEAD_BEEF_0001);
    for _ in 0..64 {
        let klen = 1 + (s.next() % 200) as usize;
        let key = s.bytes(klen);
        let dlen = (s.next() % 200) as usize;
        let data = s.bytes(dlen);
        let clen = (s.next() % 40) as usize;
        let custom = s.bytes(clen);

        for outlen in [1usize, 16, 32, 64, 137, 200] {
            let mut a = vec![0u8; outlen];
            let mut b = vec![0u8; outlen];

            // `kmac256(out)` == `kmac256_bits(L = out.len()*8)`
            kmac256(&key, &data, &custom, &mut a);
            kmac256_bits(&key, &data, &custom, outlen as u64 * 8, &mut b);
            assert_eq!(a, b, "kmac256 vs kmac256_bits at {outlen}");

            kmac128(&key, &data, &custom, &mut a);
            kmac128_bits(&key, &data, &custom, outlen as u64 * 8, &mut b);
            assert_eq!(a, b, "kmac128 vs kmac128_bits at {outlen}");

            // The XOF doors are `L = 0`, and they are PREFIX-CONSISTENT — that is their whole
            // reason to exist and it is what makes them right for key derivation.
            kmac256_xof(&key, &data, &custom, &mut a);
            kmac256_bits(&key, &data, &custom, 0, &mut b);
            assert_eq!(a, b, "kmac256_xof vs kmac256_bits(L=0) at {outlen}");
            kmac128_xof(&key, &data, &custom, &mut a);
            kmac128_bits(&key, &data, &custom, 0, &mut b);
            assert_eq!(a, b, "kmac128_xof vs kmac128_bits(L=0) at {outlen}");
        }

        // `kmac256_tag` is `kmac256` at exactly TAG_BYTES, and `kmac256_verify` accepts it.
        let mut wide = [0u8; TAG_BYTES];
        kmac256(&key, &data, &custom, &mut wide);
        let tag = kmac256_tag(&key, &data, &custom);
        assert_eq!(wide, tag, "kmac256_tag must be kmac256 at TAG_BYTES");
        assert!(kmac256_verify(&key, &data, &custom, &tag));

        // ...and the 128/256 families never answer the same thing on the same inputs.
        let mut small = [0u8; TAG_BYTES];
        kmac128(&key, &data, &custom, &mut small);
        assert_ne!(small, tag, "KMAC128 and KMAC256 collided");
    }

    // The XOF's prefix-consistency, stated as its own assertion rather than inferred.
    let (k, d, c) = (b"kkkk".as_slice(), b"dddd".as_slice(), b"cccc".as_slice());
    let mut short = [0u8; 32];
    let mut long = [0u8; 96];
    kmac256_xof(k, d, c, &mut short);
    kmac256_xof(k, d, c, &mut long);
    assert_eq!(short[..], long[..32], "KMACXOF must be prefix-consistent");
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// K3 — the (K, X, S) boundary, on all three sides
// ─────────────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn k3_no_two_distinct_key_message_customization_triples_absorb_identically() {
    // The crate's stated design property, driven over every re-split of a fixed 12-byte string
    // across the three inputs — 91 distinct triples that concatenate to the SAME bytes. If the
    // encodings did not disambiguate, whole families of these would collide.
    //
    // `src/tests.rs` drives the K/X boundary at one split. This drives K/X, X/S and K/S at all of
    // them, in one corpus, which is the thing neither a vector nor a single example can do.
    const FLAT: &[u8] = b"abcdefghijkl";
    let mut seen: Vec<(String, (usize, usize))> = Vec::new();

    for i in 0..=FLAT.len() {
        for j in i..=FLAT.len() {
            let (k, x, s) = (&FLAT[..i], &FLAT[i..j], &FLAT[j..]);
            let tag = hex(&kmac256_tag(k, x, s));
            if let Some((_, prev)) = seen.iter().find(|(t, _)| *t == tag) {
                panic!(
                    "TWO DISTINCT (K, X, S) TRIPLES ABSORBED IDENTICALLY: \
                     split {prev:?} and split {:?} both give {tag}",
                    (i, j)
                );
            }
            seen.push((tag, (i, j)));
        }
    }
    assert_eq!(seen.len(), 91, "the corpus must actually be 91 distinct splits");

    // And the specific pair the crate documentation names, kept as its own named assertion so a
    // failure quotes the doc rather than a split index.
    assert_ne!(
        kmac256_tag(b"ab", b"c", b""),
        kmac256_tag(b"a", b"bc", b""),
        "the crate docs' own example: K=\"ab\",X=\"c\" must not authenticate K=\"a\",X=\"bc\""
    );

    // ⚠ WHAT THE 91-SPLIT CORPUS ABOVE CANNOT SEE, WRITTEN DOWN RATHER THAN LEFT TO BE FOUND.
    //
    // The first draft of this test ended here, with two extra `assert_ne!`s labelled "the X/S
    // boundary" and "the K/S boundary". **They were mislabelled and this file's plant campaign
    // proved it**: an implementation that DROPS `S` entirely leaves every one of them green,
    // because in each pair the `X` or the `K` also moved. The corpus has the same blind spot —
    // `(i, j)` determines `K` and `X` uniquely, so no two of its 91 triples share a `(K, X)`, and
    // an `S` that never reached the sponge would still give 91 distinct tags.
    //
    // The corpus has a SECOND blind spot, found the same way: replacing
    // `absorb_encoded_string(key)` with a raw `absorb(key)` — deleting the very `encode_string` the
    // corpus is named after — leaves all 91 distinct, because `bytepad`'s zero-fill to the rate
    // ALSO separates `K` from `X`. Two complementary guards, neither of which the corpus can
    // isolate; `k1`'s materialised-spec comparison is what catches that one.
    //
    // The only shape that catches a dropped `S` is a pair that differs in NOTHING BUT `S`.
    let mut s_seen: Vec<(String, &[u8])> = Vec::new();
    for s in [
        b"".as_slice(),
        b"\x00".as_slice(),
        b"c".as_slice(),
        b"bc".as_slice(),
        b"role".as_slice(),
        b"cert".as_slice(),
        b"My Tagged Application".as_slice(),
    ] {
        let tag = hex(&kmac256_tag(b"k", b"m", s));
        if let Some((_, prev)) = s_seen.iter().find(|(t, _)| *t == tag) {
            panic!("S DID NOT REACH THE SPONGE: {prev:?} and {s:?} give the same tag over one (K, X)");
        }
        s_seen.push((tag, s));
    }

    // …and the boundary between `X` and `S` at a FIXED concatenation, which is the assertion the
    // two mislabelled ones were reaching for: `S` must be length-prefixed inside the cSHAKE header,
    // not merely appended after the message.
    assert_ne!(
        kmac256_tag(b"k", b"ab", b"c"),
        kmac256_tag(b"k", b"a", b"bc"),
        "the X/S boundary — real, but note it is also satisfied by an implementation that ignores S"
    );
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// K4 — the cSHAKE→SHAKE cliff. ⚠ The KMAC arm is DEFENCE, NOT COVERAGE — see the header.
// ─────────────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn k4_the_cshake_fallback_is_exact_on_both_sides_of_its_own_condition() {
    let data = (0u8..=0xC7).collect::<Vec<u8>>();
    let mut a = [0u8; 64];
    let mut b = [0u8; 64];

    // ON the condition: both empty is defined to BE plain SHAKE, domain byte included.
    cshake128(&data, b"", b"", &mut a);
    shake128(&data, &mut b);
    assert_eq!(a, b, "cSHAKE128 with no N and no S must be exactly SHAKE128");
    cshake256(&data, b"", b"", &mut a);
    shake256(&data, &mut b);
    assert_eq!(a, b, "cSHAKE256 with no N and no S must be exactly SHAKE256");

    // ONE BYTE off the condition, in each direction. These must NOT be the SHAKE stream — the
    // domain byte changes, so the step is a cliff and not a slope.
    for (n, s, why) in [
        (b"".as_slice(), b"\x00".as_slice(), "a single NUL customization is still a customization"),
        (b"\x00".as_slice(), b"".as_slice(), "a single NUL function name is still a function name"),
        (b"".as_slice(), b"x".as_slice(), "an ordinary one-byte S"),
    ] {
        cshake256(&data, n, s, &mut a);
        shake256(&data, &mut b);
        assert_ne!(a, b, "cSHAKE256 fell back to SHAKE256 when it must not: {why}");
        cshake128(&data, n, s, &mut a);
        shake128(&data, &mut b);
        assert_ne!(a, b, "cSHAKE128 fell back to SHAKE128 when it must not: {why}");
    }

    // ⚠ DEFENCE, NOT COVERAGE. `kmac_into` passes the private `KMAC_NAME` as `n`, so no public
    // input can make the fallback fire on a KMAC path. What is checkable from out here is the
    // CONSEQUENCE: a KMAC tag is never a SHAKE stream, at any S including the empty one.
    let mut tag = [0u8; 64];
    kmac256(b"", &data, b"", &mut tag);
    shake256(&data, &mut b);
    assert_ne!(tag, b, "an empty-key empty-S KMAC256 must not be a bare SHAKE256 stream");
    kmac128(b"", &data, b"", &mut tag);
    shake128(&data, &mut b);
    assert_ne!(tag, b, "…nor KMAC128 a bare SHAKE128 one");
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// K5 — the truncation claim
// ─────────────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn k5_the_no_truncation_property_belongs_to_one_entry_point_and_not_to_the_construction() {
    // 🚨 THE FINDING. `kmac256`'s docstring: "asking for 32 bytes and asking for 64 bytes give
    // unrelated results and neither is a prefix of the other. That is deliberate in the standard: a
    // tag cannot be truncated into a shorter valid tag."
    let (k, d, c) = (b"key".as_slice(), b"msg".as_slice(), b"S".as_slice());

    // TRUE of `kmac256`, which derives L from out.len(). This half is real coverage.
    let mut at32 = [0u8; 32];
    let at64 = kmac256_tag(k, d, c);
    kmac256(k, d, c, &mut at32);
    assert_ne!(at32[..], at64[..32], "kmac256 at two widths must not be prefix-related");

    // NOT TRUE of `kmac256_bits`, which takes L from the caller. Same L, shorter buffer, and the
    // squeeze is a stream: what comes back is exactly the truncation the sentence says the standard
    // forbids.
    let mut trunc = [0u8; 32];
    kmac256_bits(k, d, c, 512, &mut trunc);
    assert_eq!(
        trunc[..],
        at64[..32],
        "if this ever stops holding, the docstring has become true and this test must be re-read"
    );

    // ✅ AND THE REASON IT IS A DOCSTRING FAULT RATHER THAN A LIVE BREAK: no shipped verifier will
    // take the truncation. `kmac256_verify`'s parameter is `[u8; TAG_BYTES]`, so the question
    // cannot be asked of it — a 32-byte tag does not type-check as a KMAC256 tag at all.
    assert_eq!(TAG_BYTES, 64);
    let mut padded = [0u8; TAG_BYTES];
    padded[..32].copy_from_slice(&trunc);
    assert!(
        !kmac256_verify(k, d, c, &padded),
        "a zero-extended truncation must not verify as a full tag"
    );
    assert!(kmac256_verify(k, d, c, &at64), "…and the real tag still does, so this is not vacuous");

    // The same shape at 128, so the finding is about the `*_bits` doors and not about one of them.
    let full128 = {
        let mut o = [0u8; 64];
        kmac128(k, d, c, &mut o);
        o
    };
    let mut t128 = [0u8; 32];
    kmac128_bits(k, d, c, 512, &mut t128);
    assert_eq!(t128[..], full128[..32]);
}

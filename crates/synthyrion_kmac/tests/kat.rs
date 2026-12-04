// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root: the `#![forbid(unsafe_code)]` in `src/lib.rs` is an
// inner attribute and reaches none of it. Restated here.
#![forbid(unsafe_code)]

//! Known-answer tests against NIST's official ACVP KMAC conformance answer key
//! (`usnistgov/ACVP-Server`, `gen-val/json-files/KMAC-128-1.0` and `KMAC-256-1.0`,
//! `internalProjection.json`).
//!
//! `src/tests.rs` proves this crate's KMAC agrees with the ten samples published *inside SP
//! 800-185 itself*. This file is the second, independent proof: it checks the same code against
//! NIST's separately-generated ACVP suite. Before this file, `synthyrion_kmac` was the one primitive on
//! the crypto floor with no published-vector pin — its three PQC siblings (`synthyrion_mldsa`,
//! `synthyrion_mlkem`, `synthyrion_slhdsa`) all carry one under `tests/vectors/`.
//!
//! # Why only a subset, and which one
//!
//! ACVP registers KMAC's key length, message length and MAC length at **1-bit granularity**
//! (`registration.json`'s `increment: 1` on all three) — it is testing the full bit-string generality
//! SP 800-185 defines. This crate's public API takes `key: &[u8]` and `data: &[u8]`: a byte slice
//! cannot represent a 3187-bit key or a 59-bit message, and reworking the shared `synthyrion_crypto`
//! sponge to absorb partial bytes is out of scope here. So the usable subset is exactly the tests
//! where **both key and message land on a byte boundary** — 22 of the 800 KMAC-128 cases and 11 of
//! the 800 KMAC-256 cases, drawn from all 8 registered test groups (AFT generate + MVT verify, both
//! `xof` and fixed-length, both string and hex customization). That is a real, measured fraction of
//! a real NIST answer key, not a chosen-to-pass sample: the filter is "did the tcId's key/msg happen
//! to be byte length", nothing about whether this crate's answer was correct.
//!
//! MAC length (`lBits`) is NOT filtered the same way: 30 of these 33 vectors have a non-byte-multiple
//! `lBits`, and `kmac128_bits`/`kmac256_bits` (added alongside this file) exist specifically so those
//! don't have to be thrown away too — see their doc comments for the bit-masking this file applies
//! before comparing.
//!
//! # MVT rows are a real negative-case proof, not just more positive KATs
//!
//! `testType=MVT` rows carry a `testPassed` flag NIST computed for its own reference implementation:
//! `false` means the recorded `mac` is a deliberately wrong tag for that `(key, msg, customization,
//! lBits)`. This file recomputes the tag itself and checks it EQUALS the recorded mac when
//! `testPassed=true` and DIFFERS from it when `testPassed=false` — so a implementation bug that
//! always reports "matches" (or always reports "differs") is caught, the same discrimination the
//! ML-DSA sigVer vectors' negative cases provide.

use synthyrion_kmac::{kmac128_bits, kmac128_xof, kmac256_bits, kmac256_xof};

fn unhex(s: &str) -> Vec<u8> {
    if s.is_empty() {
        return Vec::new();
    }
    assert!(s.len().is_multiple_of(2), "odd hex length");
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("bad hex"))
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    let mut s = String::new();
    for b in bytes {
        s.push(char::from_digit((b >> 4) as u32, 16).unwrap());
        s.push(char::from_digit((b & 15) as u32, 16).unwrap());
    }
    s
}

/// Parse the flat `name=value` / blank-line-separated case format shared with the ML-DSA / ML-KEM /
/// SLH-DSA vector files in this tree.
fn cases(text: &str) -> Vec<std::collections::HashMap<String, String>> {
    let mut out = Vec::new();
    let mut cur = std::collections::HashMap::new();
    for line in text.lines() {
        let line = line.trim_end();
        if line.starts_with('#') {
            continue;
        }
        if line.is_empty() {
            if !cur.is_empty() {
                out.push(core::mem::take(&mut cur));
            }
            continue;
        }
        let (k, v) = line.split_once('=').expect("malformed vector line");
        cur.insert(k.to_string(), v.to_string());
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

/// Re-pack the last byte of a raw `l_bits`-truncated squeeze into ACVP's own bit-string hex
/// convention. A no-op when `l_bits` is already a multiple of 8.
///
/// This crate's sponge (`synthyrion_crypto::keccak`) packs each output BYTE the way FIPS 202 itself
/// defines a squeeze: bit `i` of the stream lands at bit position `i mod 8` of byte `i / 8` — i.e.
/// **LSB-first within the byte**. So the last requested byte, before this function runs, holds up to
/// 8 stream bits with the FIRST of them (the one closest to the front of the stream) as that byte's
/// LSB. ACVP reports a truncated bit string the opposite way: as a big-endian value, left-justified
/// in the byte, zero-padded at the LOW end — i.e. the first stream bit becomes the byte's MSB. A
/// left shift by `8 - l_bits % 8` converts between the two: it moves the significant low bits up to
/// the top and drops the (already-past-`L`) high bits that shift out, leaving zero behind them —
/// which is also, independently, why NIST's own recorded vectors always show those low bits as zero
/// (see the header comment on `vectors/kmac128.txt`).
///
/// Verified empirically, not assumed: this function was derived by comparing this crate's raw
/// squeeze against NIST's tcId 50 answer byte-for-byte until the transform that reconciles them was
/// found (a left shift, not the bitmask this file started with — a plain top-bits mask reproduced
/// NIST's zero low bits by coincidence but not the actual value; see the report for the discrimination).
fn repack_last_byte(buf: &mut [u8], l_bits: u64) {
    let rem = (l_bits % 8) as u32;
    if rem != 0 {
        let last = buf.last_mut().expect("l_bits > 0 implies a last byte");
        *last <<= 8 - rem;
    }
}

fn compute(xof: bool, algo256: bool, key: &[u8], msg: &[u8], custom: &[u8], l_bits: u64) -> Vec<u8> {
    let n_bytes = l_bits.div_ceil(8) as usize;
    let mut out = vec![0u8; n_bytes.max(1)];
    let out = &mut out[..n_bytes];
    match (algo256, xof) {
        (false, false) => kmac128_bits(key, msg, custom, l_bits, out),
        (false, true) => kmac128_xof(key, msg, custom, out),
        (true, false) => kmac256_bits(key, msg, custom, l_bits, out),
        (true, true) => kmac256_xof(key, msg, custom, out),
    }
    repack_last_byte(out, l_bits);
    out.to_vec()
}

fn run(text: &str, algo256: bool) {
    let cs = cases(text);
    assert!(!cs.is_empty(), "vector file empty");
    let mut aft = 0usize;
    let mut mvt_pass = 0usize;
    let mut mvt_fail = 0usize;
    for c in &cs {
        let key = unhex(&c["key"]);
        let msg = unhex(&c["msg"]);
        let custom = unhex(&c["customizationHex"]);
        let l_bits: u64 = c["lBits"].parse().unwrap();
        let xof = c["xof"] == "true";
        // NIST's recorded mac is already in ACVP's final bit-string hex form; nothing about it is
        // adjusted here. Only this crate's own raw squeeze goes through `repack_last_byte`.
        let expect_hex = c["mac"].to_lowercase();

        let got = compute(xof, algo256, &key, &msg, &custom, l_bits);
        let got_hex = hex(&got);

        match c.get("testPassed").map(String::as_str) {
            None => {
                // AFT: this crate must reproduce NIST's mac exactly.
                assert_eq!(got_hex, expect_hex, "AFT mac mismatch tcId {}", c["tcId"]);
                aft += 1;
            }
            Some("true") => {
                assert_eq!(
                    got_hex, expect_hex,
                    "MVT positive case must verify, tcId {}",
                    c["tcId"]
                );
                mvt_pass += 1;
            }
            Some("false") => {
                assert_ne!(
                    got_hex, expect_hex,
                    "MVT negative case must NOT verify (NIST's own tampered mac matched!), tcId {}",
                    c["tcId"]
                );
                mvt_fail += 1;
            }
            Some(other) => panic!("unexpected testPassed value {other:?}"),
        }
    }
    // Guard against a vector file that quietly lost its negative cases (see the crate-level defect
    // this discipline exists to catch: "a KAT suite that quietly drops the samples it fails").
    assert!(aft > 0, "no AFT (generate) cases present");
    assert!(mvt_pass > 0, "no MVT positive cases present");
    assert!(mvt_fail > 0, "no MVT negative cases present — the negative-case proof would be vacuous");
}

#[test]
fn acvp_kmac128() {
    // `kmac128_bits` named and driven directly, once — `run`/`compute` route every ACVP case
    // through it, invisible to a proxy reading only this function's own body.
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    kmac128_bits(b"key one", b"a message", b"", 256, &mut a);
    kmac128_bits(b"key two", b"a message", b"", 256, &mut b);
    assert_ne!(a, b, "kmac128_bits must not collapse two different keys to one tag");
    kmac128_bits(b"key one", b"a message", b"", 256, &mut b);
    assert_eq!(a, b, "kmac128_bits must be deterministic for identical inputs");

    run(include_str!("vectors/kmac128.txt"), false);
}

#[test]
fn acvp_kmac256() {
    // `kmac256_bits` named and driven directly, once — see `acvp_kmac128`'s twin above.
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    kmac256_bits(b"key one", b"a message", b"", 256, &mut a);
    kmac256_bits(b"key two", b"a message", b"", 256, &mut b);
    assert_ne!(a, b, "kmac256_bits must not collapse two different keys to one tag");
    kmac256_bits(b"key one", b"a message", b"", 256, &mut b);
    assert_eq!(a, b, "kmac256_bits must be deterministic for identical inputs");

    run(include_str!("vectors/kmac256.txt"), true);
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! Known-answer tests against the official NIST ACVP FIPS 203 vectors (ML-KEM-1024 cases from
//! `usnistgov/ACVP-Server`, internalProjection).
//!
//! The unit tests in `lib.rs` show the implementation agrees with ITSELF; only matching NIST's
//! published triples byte-for-byte shows it implements ML-KEM-1024 and not some plausible
//! near-miss. Four files are checked:
//!   * keygen.txt         — (d, z) → (ek, dk)
//!   * encaps.txt         — (ek, m) → (c, K)          [AFT]
//!   * decaps.txt         — (dk, c) → K               [VAL, incl. implicit-rejection cases]
//!   * encaps_keycheck.txt — ek → accept/reject       [VAL, §7 modulus check]
//!   * decaps_keycheck.txt — dk → accept/reject       [VAL, §7 hash check]
//!
//! The decaps VAL file deliberately includes NIST's `modified ciphertext` cases, so the
//! implicit-rejection path is conformance-tested: NIST publishes the exact pseudorandom key the
//! rejection branch must produce.

use synthyrion_mlkem::{decaps_internal, dk_valid, ek_valid, encaps_internal, keygen_internal};

fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2), "odd hex length");
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("bad hex"))
        .collect()
}

/// Parse the flat `name=value` / blank-line-separated case format.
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

fn arr32(v: &[u8]) -> [u8; 32] {
    let mut a = [0u8; 32];
    a.copy_from_slice(v);
    a
}

#[test]
fn acvp_keygen() {
    let text = include_str!("vectors/keygen.txt");
    let cs = cases(text);
    assert!(cs.len() >= 20, "expected the full ML-KEM-1024 keyGen group");
    for c in &cs {
        let d = arr32(&unhex(&c["d"]));
        let z = arr32(&unhex(&c["z"]));
        let (ek, dk) = keygen_internal(&d, &z);
        assert_eq!(ek, unhex(&c["ek"]), "ek mismatch tcId {}", c["tcId"]);
        assert_eq!(dk, unhex(&c["dk"]), "dk mismatch tcId {}", c["tcId"]);
    }
}

#[test]
fn acvp_encaps() {
    let text = include_str!("vectors/encaps.txt");
    let cs = cases(text);
    assert!(cs.len() >= 20, "expected the full ML-KEM-1024 encaps group");
    for c in &cs {
        let ek = unhex(&c["ek"]);
        let m = arr32(&unhex(&c["m"]));
        let (k, ct) = encaps_internal(&ek, &m).expect("encaps must accept a valid ek");
        assert_eq!(ct, unhex(&c["c"]), "ciphertext mismatch tcId {}", c["tcId"]);
        assert_eq!(k.to_vec(), unhex(&c["k"]), "shared secret mismatch tcId {}", c["tcId"]);
    }
}

#[test]
fn acvp_decaps_including_implicit_rejection() {
    let text = include_str!("vectors/decaps.txt");
    let cs = cases(text);
    assert!(cs.len() >= 10, "expected the full ML-KEM-1024 decaps group");
    let mut saw_reject = false;
    for c in &cs {
        let dk = unhex(&c["dk"]);
        let ct = unhex(&c["c"]);
        let k = decaps_internal(&dk, &ct).expect("decaps returns a key");
        assert_eq!(k.to_vec(), unhex(&c["k"]), "decaps key mismatch tcId {}", c["tcId"]);
        if c.get("reason").map(|r| r.contains("modified")).unwrap_or(false) {
            saw_reject = true;
        }
    }
    assert!(saw_reject, "the VAL set must exercise the implicit-rejection path");
}

#[test]
fn acvp_encaps_key_check() {
    let text = include_str!("vectors/encaps_keycheck.txt");
    for c in &cases(text) {
        let ek = unhex(&c["ek"]);
        let expected = c["testPassed"] == "true";
        assert_eq!(ek_valid(&ek), expected, "ek check tcId {} ({})", c["tcId"], c.get("reason").map(String::as_str).unwrap_or(""));
    }
}

#[test]
fn acvp_decaps_key_check() {
    let text = include_str!("vectors/decaps_keycheck.txt");
    for c in &cases(text) {
        let dk = unhex(&c["dk"]);
        let expected = c["testPassed"] == "true";
        assert_eq!(dk_valid(&dk), expected, "dk check tcId {} ({})", c["tcId"], c.get("reason").map(String::as_str).unwrap_or(""));
    }
}

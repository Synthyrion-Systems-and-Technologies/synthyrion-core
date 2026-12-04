// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! Known-answer tests against the official NIST ACVP FIPS 204 vectors (ML-DSA-87 cases from
//! `usnistgov/ACVP-Server`, vsId 42, internalProjection).
//!
//! These are the conformance proof. The unit tests in `lib.rs` show the implementation agrees
//! with ITSELF; only matching NIST's published (seed → key), (key, message → signature) and
//! (signature → accept/reject) triples byte-for-byte shows it implements ML-DSA-87 and not some
//! plausible near-miss. The sigVer file deliberately includes NIST's NEGATIVE cases (modified
//! message / signature / hint malleability) so the rejection paths are conformance-tested too.

use synthyrion_mldsa::{keygen_internal, sign, sign_internal, verify, verify_internal};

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

#[test]
fn acvp_keygen() {
    let cs = cases(include_str!("vectors/keygen.txt"));
    assert!(cs.len() >= 6, "vector file truncated");
    for c in &cs {
        let seed: [u8; 32] = unhex(&c["seed"]).try_into().unwrap();
        let (pk, sk) = keygen_internal(&seed);
        assert_eq!(pk, unhex(&c["pk"]), "pk mismatch tcId {}", c["tcId"]);
        assert_eq!(sk, unhex(&c["sk"]), "sk mismatch tcId {}", c["tcId"]);
    }
}

#[test]
fn acvp_siggen() {
    let cs = cases(include_str!("vectors/siggen.txt"));
    assert!(cs.len() >= 11, "vector file truncated");
    for c in &cs {
        let sk = unhex(&c["sk"]);
        let msg = unhex(&c["message"]);
        let ctx = unhex(&c["context"]);
        let rnd: [u8; 32] = unhex(&c["rnd"]).try_into().unwrap();
        let sig = match c["interface"].as_str() {
            "internal" => sign_internal(&sk, &[&msg], &rnd),
            "external" => sign(&sk, &msg, &ctx, &rnd),
            other => panic!("unknown interface {other}"),
        }
        .expect("signing failed");
        assert_eq!(sig, unhex(&c["signature"]), "sig mismatch tcId {}", c["tcId"]);
    }
}

#[test]
fn acvp_sigver() {
    let cs = cases(include_str!("vectors/sigver.txt"));
    assert!(cs.len() >= 20, "vector file truncated");
    let mut negatives = 0;
    for c in &cs {
        let pk = unhex(&c["pk"]);
        let msg = unhex(&c["message"]);
        let ctx = unhex(&c["context"]);
        let sig = unhex(&c["signature"]);
        let got = match c["interface"].as_str() {
            "internal" => verify_internal(&pk, &[&msg], &sig),
            "external" => verify(&pk, &msg, &ctx, &sig),
            other => panic!("unknown interface {other}"),
        };
        let expect = c["passed"] == "1";
        negatives += (!expect) as usize;
        assert_eq!(
            got, expect,
            "tcId {} expected {} (reason: {})",
            c["tcId"], expect, c["reason"]
        );
    }
    assert!(negatives >= 5, "vector set lost its negative cases ({negatives})");
}

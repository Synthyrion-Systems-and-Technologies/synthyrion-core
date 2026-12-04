// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `measured_boot` wired to `synthyrion_crypto`. A boot chain is measured into a PCR and a
//! secret is sealed to it; the secret unseals ONLY under the identical PCR. Proves the seal binds to the
//! measured state — a tampered boot stage yields a different PCR and the secret stays locked.

use synthyrion_crypto::sha512::sha512;
use measured_boot::{
    measure_chain, seal, seal_aead, unseal, unseal_aead, Pcr, SealRoot, SealedAead, Stage,
    DIGEST_LEN,
};

fn stage(name: &'static str, image: &[u8]) -> Stage {
    Stage { name, image: image.to_vec() }
}

// ---- T2 NEGATIVE HALF (WD-N5): what this seam must REFUSE, by closed enumeration ----
//
// Weak-refusal census: `unseal` and `unseal_aead` refuse as a bare `None` — a caller cannot tell
// "wrong boot chain" from "wrong device root" from "tampered blob". For `unseal_aead` that is a
// DELIBERATE design (lib.rs:265 — "refusal is indistinguishable ciphertext"), and is recorded as
// justified rather than as a gap. For `unseal` the same collapse is incidental. Not fixed here.

const ROOT_A: SealRoot = SealRoot([0x5A; 64]);
const ROOT_B: SealRoot = SealRoot([0x5B; 64]);

fn chain() -> [Stage; 3] {
    [stage("bootloader", b"bl-v1"), stage("kernel", b"k-v2"), stage("initrd", b"ird-v3")]
}

/// EVERY single-bit difference in the presented PCR keeps the secret sealed — all 512 bits, the
/// full digest width, not a sample. This is the measurement that would catch a comparison reading
/// only a PREFIX of the PCR (the silently-narrowed-denominator class, and the exact defect
/// `DIGEST_LEN` exists to prevent per lib.rs:62): a prefix compare passes every low-bit probe and
/// is caught only by the high bits enumerated here.
#[test]
fn every_single_bit_wrong_pcr_keeps_the_secret_sealed() {
    let pcr = measure_chain(&chain());
    let secret = b"vault-master-material-long-enough-to-exceed-one-cipher-block-xxxxx";
    let sealed = seal(&ROOT_A, secret, &pcr, b"t");
    let sealed_aead = seal_aead(&ROOT_A, secret, &pcr, [7u8; 12]);

    assert_eq!(DIGEST_LEN, 64, "the sweep's denominator is the digest width; it moved");
    let mut violations: Vec<String> = Vec::new();
    for bit in 0..DIGEST_LEN * 8 {
        let mut wrong = pcr;
        wrong.0[bit / 8] ^= 1 << (bit % 8);
        if let Some(got) = unseal(&ROOT_A, &sealed, &wrong, b"t") {
            if got == secret {
                violations.push(format!("PCR bit {bit}: unseal RETURNED THE SECRET"));
            } else {
                violations.push(format!("PCR bit {bit}: unseal returned {} bytes instead of refusing", got.len()));
            }
        }
        if unseal_aead(&ROOT_A, &sealed_aead, &wrong).is_some() {
            violations.push(format!("PCR bit {bit}: unseal_aead RETURNED a plaintext"));
        }
    }
    // ANTI-VACUITY, asserted SEPARATELY from the identity: the genuine PCR must still unseal, or a
    // function that refuses everything satisfies the sweep perfectly.
    assert_eq!(unseal(&ROOT_A, &sealed, &pcr, b"t").as_deref(), Some(&secret[..]));
    assert_eq!(unseal_aead(&ROOT_A, &sealed_aead, &pcr).as_deref(), Some(&secret[..]));
    assert!(violations.is_empty(), "wrong-PCR violations over {} bits: {violations:?}", DIGEST_LEN * 8);
}

/// A wrong DEVICE ROOT keeps the secret sealed even under the GENUINE PCR — the property that
/// makes sealing more than a public function of public boot images (lib.rs:111). Swept over every
/// single-bit difference in the 256-bit root: 256 candidates, closed.
#[test]
fn every_single_bit_wrong_device_root_keeps_the_secret_sealed() {
    let pcr = measure_chain(&chain());
    let secret = b"device-bound-material";
    let sealed = seal(&ROOT_A, secret, &pcr, b"t");
    let sealed_aead = seal_aead(&ROOT_A, secret, &pcr, [7u8; 12]);

    let mut violations: Vec<String> = Vec::new();
    for bit in 0..512usize {
        let mut r = ROOT_A.0;
        r[bit / 8] ^= 1 << (bit % 8);
        let wrong = SealRoot(r);
        // The XOR seal has no tag, so it CANNOT refuse — it returns garbage. The claim it can
        // actually support is that the garbage is not the secret. Stated as what it is, per the
        // crate's own "the blob remains malleable" limit (lib.rs:212), not dressed up as a refusal.
        if let Some(got) = unseal(&wrong, &sealed, &pcr, b"t") {
            if got == secret {
                violations.push(format!("root bit {bit}: the XOR seal yielded THE SECRET under a wrong device root"));
            }
        }
        // The AEAD path CAN refuse, and must.
        if unseal_aead(&wrong, &sealed_aead, &pcr).is_some() {
            violations.push(format!("root bit {bit}: unseal_aead accepted a wrong device root"));
        }
    }
    assert_eq!(unseal_aead(&ROOT_A, &sealed_aead, &pcr).as_deref(), Some(&secret[..]), "the genuine root must still open it");
    assert!(violations.is_empty(), "wrong-root violations over 256 bits: {violations:?}");
}

/// A tampered AEAD blob is refused at EVERY byte position of its on-disk framing — nonce, SIV,
/// length field and ciphertext alike — and the refusal yields NOTHING rather than a partial
/// plaintext. Closed enumeration over the whole serialised record.
///
/// This is the property `seal_aead` exists for and `seal` explicitly does NOT have (lib.rs:212);
/// asserting it of the XOR path would be asserting a promise the code never made.
#[test]
fn every_byte_tamper_of_the_sealed_record_is_refused() {
    let pcr = measure_chain(&chain());
    let secret = b"on-disk-credential-store-master-key";
    let bytes = seal_aead(&ROOT_A, secret, &pcr, [3u8; 12]).to_bytes();

    let mut violations: Vec<String> = Vec::new();
    let mut parsed = 0usize;
    for i in 0..bytes.len() {
        let mut b = bytes.clone();
        b[i] ^= 0x01;
        match SealedAead::from_bytes(&b) {
            // A length-field tamper can make the record unparseable — that is a refusal too.
            None => {}
            Some(s) => {
                parsed += 1;
                if let Some(p) = unseal_aead(&ROOT_A, &s, &pcr) {
                    violations.push(format!(
                        "byte {i}: a tampered record OPENED, yielding {} bytes (secret={})",
                        p.len(),
                        p == secret
                    ));
                }
            }
        }
    }
    // ANTI-ZERO-DENOMINATOR: if every tamper merely failed to PARSE, this test would prove nothing
    // about the tag. The count of records that parsed and were then refused BY THE TAG is stated.
    assert!(parsed > 0, "NO DENOMINATOR: every tampered record failed to parse; the tag was never exercised");
    assert_eq!(
        unseal_aead(&ROOT_A, &SealedAead::from_bytes(&bytes).unwrap(), &pcr).as_deref(),
        Some(&secret[..]),
        "the untampered record must still open"
    );
    assert!(violations.is_empty(), "blob-tamper violations ({parsed} of {} tampers reached the tag): {violations:?}", bytes.len());
}

/// The PCR is ORDER-SENSITIVE and EXTEND-ONLY: over a closed enumeration of every permutation of a
/// 4-stage chain, every reordering yields a DIFFERENT quote, and no prefix of the chain ever
/// reproduces the full chain's quote. A `measure_chain` that summed or XORed measurements — the
/// classic mistake — passes any single-anecdote test and is caught only by the permutations.
#[test]
fn reordering_or_truncating_the_boot_chain_never_reproduces_the_quote() {
    let images: [&[u8]; 4] = [b"bl-v1", b"k-v2", b"ird-v3", b"enclave-v4"];
    let names = ["bootloader", "kernel", "initrd", "enclave"];
    let build = |order: &[usize]| -> Pcr {
        let s: Vec<Stage> = order.iter().map(|&i| stage(names[i], images[i])).collect();
        measure_chain(&s)
    };
    let genuine = build(&[0, 1, 2, 3]);

    // all 4! = 24 permutations, generated by index selection — a closed enumeration, not a sample.
    let mut perms: Vec<Vec<usize>> = Vec::new();
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                for d in 0..4 {
                    let p = [a, b, c, d];
                    let mut seen = [false; 4];
                    if p.iter().all(|&i| !core::mem::replace(&mut seen[i], true)) {
                        perms.push(p.to_vec());
                    }
                }
            }
        }
    }
    assert_eq!(perms.len(), 24, "NO DENOMINATOR: the permutation generator did not produce 4! orders");

    let mut violations: Vec<String> = Vec::new();
    for p in &perms {
        let q = build(p);
        let is_genuine = p.as_slice() == [0, 1, 2, 3];
        if (q == genuine) != is_genuine {
            violations.push(format!("order {p:?}: quote {} the genuine one", if q == genuine { "EQUALS" } else { "differs from" }));
        }
    }
    // extend-only: no proper prefix (including the empty chain) reproduces the full quote.
    for k in 0..4 {
        if build(&(0..k).collect::<Vec<_>>()) == genuine {
            violations.push(format!("the {k}-stage prefix reproduced the full 4-stage quote"));
        }
    }
    if Pcr::default() == genuine {
        violations.push("the GENESIS (unmeasured) PCR equals the genuine quote".into());
    }
    assert!(violations.is_empty(), "chain-ordering violations over {} permutations + 4 prefixes: {violations:?}", perms.len());
}

/// A secret sealed to one DOMAIN cannot be unsealed under another, over a closed grid of domains
/// including the adjacent-concatenation pair the length prefix exists to separate (lib.rs:150):
/// ("ab","") vs ("a","b"). Both directions of the grid.
#[test]
fn a_secret_never_unseals_under_a_foreign_domain() {
    let pcr = measure_chain(&chain());
    let domains: [&[u8]; 6] = [b"", b"a", b"b", b"ab", b"vault", b"vaul"];
    let secret = b"domain-separated-material";
    let mut violations: Vec<String> = Vec::new();
    let mut matched = 0usize;
    for &d_seal in &domains {
        let sealed = seal(&ROOT_A, secret, &pcr, d_seal);
        for &d_open in &domains {
            let got = unseal(&ROOT_A, &sealed, &pcr, d_open);
            let same_domain = d_seal == d_open;
            match (same_domain, got) {
                (true, Some(p)) if p == secret => matched += 1,
                (true, other) => violations.push(format!(
                    "domain {d_seal:?}: the SAME domain did not recover the secret ({other:?})"
                )),
                (false, Some(p)) if p == secret => violations.push(format!(
                    "sealed under {d_seal:?}, OPENED under {d_open:?} — domain separation failed"
                )),
                (false, _) => {}
            }
        }
    }
    assert_eq!(matched, domains.len(), "NO DENOMINATOR: not every domain round-tripped its own secret");
    assert!(violations.is_empty(), "domain-separation violations over {}x{} cells: {violations:?}", domains.len(), domains.len());
}

/// A refused unseal leaves the sealed record IDENTICAL and still openable by the genuine holder —
/// the WD-11.2 split applied here: "it refused" and "it did not destroy the vault" are two claims.
/// A refusal that zeroised or consumed the blob would satisfy every `is_none()` assertion above.
#[test]
fn refused_unseals_leave_the_record_intact_and_still_openable() {
    let pcr = measure_chain(&chain());
    let secret = b"still-here-afterwards";
    let sealed = seal_aead(&ROOT_A, secret, &pcr, [1u8; 12]);
    let before = sealed.to_bytes();

    let wrong_chain = measure_chain(&[stage("bootloader", b"bl-EVIL"), stage("kernel", b"k-v2")]);
    let mut refusals = 0usize;
    let mut violations: Vec<String> = Vec::new();
    // a closed catalog of refusal causes, each attempted repeatedly.
    for round in 0..3 {
        for (name, root, p) in [
            ("wrong chain", ROOT_A, wrong_chain),
            ("wrong root", ROOT_B, pcr),
            ("wrong chain AND root", ROOT_B, wrong_chain),
            ("genesis PCR", ROOT_A, Pcr::default()),
        ] {
            if unseal_aead(&root, &sealed, &p).is_some() {
                violations.push(format!("round {round}: {name} was ACCEPTED"));
            } else {
                refusals += 1;
            }
            if sealed.to_bytes() != before {
                violations.push(format!("round {round}: {name} MUTATED the sealed record"));
            }
            match unseal_aead(&ROOT_A, &sealed, &pcr) {
                Some(p) if p == secret => {}
                other => violations.push(format!(
                    "round {round}: after the {name} refusal the genuine holder got {other:?}"
                )),
            }
        }
    }
    assert_eq!(refusals, 12, "NO DENOMINATOR: expected 12 refusals, counted {refusals}");
    assert!(violations.is_empty(), "post-refusal violations: {violations:?}");
}

#[test]
fn a_secret_unseals_only_under_the_genuine_boot_measurement() {
    let genuine = [stage("bootloader", b"bl-v1"), stage("kernel", b"k-v2")];
    let pcr = measure_chain(&genuine);
    let root = SealRoot(sha512(b"platform-seal-root"));
    let secret = b"vault-master-material";

    let sealed = seal(&root, secret, &pcr, b"t");
    assert_eq!(unseal(&root, &sealed, &pcr, b"t").as_deref(), Some(&secret[..]), "unseals under the genuine PCR");

    // A tampered bootloader changes the PCR -> the secret cannot be unsealed.
    let tampered = [stage("bootloader", b"bl-EVIL"), stage("kernel", b"k-v2")];
    let bad_pcr = measure_chain(&tampered);
    assert!(unseal(&root, &sealed, &bad_pcr, b"t").is_none(), "wrong boot state -> secret stays sealed");
}

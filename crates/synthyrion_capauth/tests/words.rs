// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A SEALED CAPABILITY AS WORDS NEVER GRANTS ANYTHING** (HEAP-1 stage 1a, lane SCHED-STATE, 2026-11-03). A kernel that keeps its queued messages in an object's frame stores each carried
//! capability as `SEALED_CAP_WORDS` words and rebuilds it on receipt. That constructor is a security surface: it must rebuild exactly what was stored, refuse words that describe no
//! capability, and never produce one that verifies unless it was minted. These tests pin that.
//!
//! Planted faults (`90_support/parity/sel4test/plants_cap_words.py`): decoding drops the containment check (a widened right is accepted), decoding raises the current rights to the maximum,
//! encoding drops a MAC word, decoding accepts an unknown kind.
use synthyrion_capauth::{CapAuthority, SealedCap, SEALED_CAP_WORDS};
use synthyrion_caps::{ObjKind, Rights};

const KINDS: [ObjKind; 6] = [ObjKind::Memory, ObjKind::Endpoint, ObjKind::Device, ObjKind::Vault, ObjKind::Task, ObjKind::Notification];

fn auth() -> CapAuthority {
    CapAuthority::new(*b"synt.capauth.words.test.key.0001")
}

fn next(x: &mut u64) -> u64 {
    *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *x >> 17
}

fn rights_from(b: u64) -> Rights {
    Rights::from_bits_truncate(b as u32)
}

/// **Every capability survives the words unchanged, and verifies exactly as it did.** Minted and attenuated, every kind, extreme object / epoch values, and the inert filler.
/// Planted faults: the current rights raised to the maximum on decode / a MAC word dropped on encode -> RED.
#[test]
fn a_capability_survives_its_words_unchanged_and_verifies_as_before() {
    let a = auth();
    let mut seed = 0x5EA1_ED_CA9u64;
    let mut checked = 0u32;
    for kind in KINDS {
        for object in [0u64, 1, 7, u64::MAX, 1 << 62, 0xDEAD_BEEF_0000_0001] {
            for _ in 0..40 {
                let max = rights_from(next(&mut seed));
                let cap = a.mint(kind, object, max);
                let keep = rights_from(next(&mut seed));
                for c in [cap, cap.attenuate(keep)] {
                    let words = c.to_words();
                    let back = SealedCap::from_words(&words).expect("a capability's own words decode");
                    assert_eq!(back, c, "the words rebuild the capability field for field");
                    assert_eq!(back.rights(), c.rights(), "and the CURRENT rights, which the MAC does not commit to");
                    assert_eq!(a.verify(&back), a.verify(&c), "and it verifies exactly as the original did");
                    assert!(a.verify(&back), "a minted or attenuated capability still verifies");
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 1000);
    let filler = SealedCap::FILLER;
    assert_eq!(SealedCap::from_words(&filler.to_words()), Some(filler), "the inert filler round trips word for word");
    assert!(!a.verify(&SealedCap::from_words(&filler.to_words()).expect("filler")), "and still never verifies");
}

/// **A forged MAC is refused after decode.** Flip every one of the 256 MAC bits of a stored capability: the words still decode (they describe a capability), but the decoded capability
/// does NOT verify. Decoding grants nothing; verification decides.
/// Planted fault: a MAC word is dropped when encoding (zero) -> the genuine capability no longer verifies after the round trip, so the first assertion goes RED.
#[test]
fn a_forged_mac_is_refused_after_decode() {
    let a = auth();
    let cap = a.mint(ObjKind::Endpoint, 42, Rights::READ.union(Rights::WRITE));
    let words = cap.to_words();
    assert!(a.verify(&SealedCap::from_words(&words).expect("decodes")), "the genuine words verify");
    for word in 4..SEALED_CAP_WORDS {
        for bit in 0..64 {
            let mut w = words;
            w[word] ^= 1u64 << bit;
            let forged = SealedCap::from_words(&w).expect("a flipped MAC bit still describes a capability");
            assert!(!a.verify(&forged), "MAC word {word} bit {bit}: a forged MAC must not verify");
        }
    }
    // a MAC taken from a capability of another key is no better
    let other = CapAuthority::new(*b"another.authority.key.not.ours.!");
    let theirs = other.mint(ObjKind::Endpoint, 42, Rights::READ.union(Rights::WRITE));
    let mut w = words;
    w[4..].copy_from_slice(&theirs.to_words()[4..]);
    assert!(!a.verify(&SealedCap::from_words(&w).expect("decodes")), "another authority's MAC does not verify here");
}

/// **Words that describe no capability are refused.** An unknown kind code, an undeclared rights bit (maximum or current), bits outside a field's width, and current rights beyond the
/// maximum the MAC commits to (a widened right: the MAC does not commit to current rights, so only the decode can refuse it).
/// Planted faults: decoding accepts an unknown kind / drops the containment check -> RED.
#[test]
fn words_that_describe_no_capability_are_refused() {
    let a = auth();
    let cap = a.mint(ObjKind::Memory, 9, Rights::READ.union(Rights::WRITE)).attenuate(Rights::READ);
    let words = cap.to_words();
    assert!(SealedCap::from_words(&words).is_some());
    // unknown kind
    for code in 6u64..256 {
        let mut w = words;
        w[0] = (w[0] & !0xFF) | code;
        assert_eq!(SealedCap::from_words(&w), None, "kind code {code}");
    }
    // an undeclared bit in the maximum rights and in the current rights
    let declared = Rights::ALL.bits() as u64;
    for bit in 0..32u64 {
        if declared & (1 << bit) != 0 {
            continue;
        }
        let mut w = words;
        w[0] |= (1 << bit) << 8;
        assert_eq!(SealedCap::from_words(&w), None, "undeclared maximum-rights bit {bit}");
        let mut w = words;
        w[2] |= 1 << bit;
        assert_eq!(SealedCap::from_words(&w), None, "undeclared current-rights bit {bit}");
    }
    // bits outside a field
    let mut w = words;
    w[0] |= 1 << 63;
    assert_eq!(SealedCap::from_words(&w), None, "bits above the maximum-rights field");
    let mut w = words;
    w[3] |= 1 << 32;
    assert_eq!(SealedCap::from_words(&w), None, "bits above the epoch field");
    // a WIDENED right: current rights beyond the maximum (the attenuated capability above holds READ of READ|WRITE; say WRITE|READ|EXECUTE)
    let mut w = words;
    w[2] = (w[2] & !0xFFFF_FFFF) | u64::from(Rights::ALL.bits());
    assert_eq!(SealedCap::from_words(&w), None, "current rights beyond the sealed maximum are refused at decode");
    // the only accepted shape with rights outside the maximum is the filler itself
    let mut w = SealedCap::FILLER.to_words();
    w[1] = 1;
    assert_eq!(SealedCap::from_words(&w), None, "a filler-shaped capability that names an object is not the filler");
}

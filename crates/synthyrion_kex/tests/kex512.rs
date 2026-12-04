// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! CRYPTO-KEX-512-1: the 512-bit session (two independent ML-KEM-1024 encapsulations, one SHA-512 over both secrets and the whole transcript).
use synthyrion_kex::*;

fn start() -> (InitiatorState, Offer) {
    initiator_offer(&[2u8; 32], &[5u8; 32])
}
const M1: [u8; 32] = [11u8; 32];
const M2: [u8; 32] = [13u8; 32];

#[test]
fn both_parties_derive_the_same_512_bit_secret() {
    let (st, offer) = start();
    let (r, resp) = responder_accept512(&offer, &M1, &M2).expect("accepts");
    let i = initiator_finish512(&st, &resp).expect("finishes");
    assert_eq!(i, r);
    assert_eq!(i.len(), 64);
    assert!(i[..32] != i[32..], "the two halves are not a repeated half");
}

#[test]
fn equal_messages_are_refused_because_they_would_give_only_256_bits() {
    let (_st, offer) = start();
    assert!(responder_accept512(&offer, &M1, &M1).is_none(), "m1 == m2 would encapsulate the same secret twice");
    // and the premise: equal messages really do give equal ciphertexts, which is why the refusal is needed
    let (_, c1) = synthyrion_mlkem::encaps(&offer.mlkem_ek, &M1).unwrap();
    let (_, c2) = synthyrion_mlkem::encaps(&offer.mlkem_ek, &M1).unwrap();
    assert_eq!(c1, c2);
}

#[test]
fn each_secret_changes_the_result_independently() {
    let (_st, offer) = start();
    let (a, _) = responder_accept512(&offer, &M1, &M2).unwrap();
    let (b, _) = responder_accept512(&offer, &M1, &[14u8; 32]).unwrap();
    let (c, _) = responder_accept512(&offer, &[12u8; 32], &M2).unwrap();
    assert_ne!(a, b, "the second message reaches the secret");
    assert_ne!(a, c, "the first message reaches the secret");
}

#[test]
fn a_tampered_ciphertext_in_either_position_breaks_agreement() {
    let (st, offer) = start();
    let (r, resp) = responder_accept512(&offer, &M1, &M2).unwrap();
    for which in [0usize, 1] {
        let mut t = resp.clone();
        if which == 0 { t.ct1[100] ^= 1 } else { t.ct2[100] ^= 1 }
        assert_ne!(initiator_finish512(&st, &t).unwrap(), r, "a flipped byte in ciphertext {which} must not still agree");
    }
}

#[test]
fn swapping_the_two_ciphertexts_changes_the_secret() {
    let (st, offer) = start();
    let (r, resp) = responder_accept512(&offer, &M1, &M2).unwrap();
    let swapped = Response512 { ct1: resp.ct2.clone(), ct2: resp.ct1.clone() };
    assert_ne!(initiator_finish512(&st, &swapped).unwrap(), r, "the order of the two encapsulations is bound");
}

#[test]
fn the_combiner_binds_every_input() {
    let (ek, c1, c2) = (vec![1u8; 40], vec![2u8; 40], vec![3u8; 40]);
    let base = combine512(&[7u8; 32], &[8u8; 32], &ek, &c1, &c2);
    assert_ne!(base, combine512(&[9u8; 32], &[8u8; 32], &ek, &c1, &c2), "ss1");
    assert_ne!(base, combine512(&[7u8; 32], &[9u8; 32], &ek, &c1, &c2), "ss2");
    assert_ne!(base, combine512(&[7u8; 32], &[8u8; 32], &[4u8; 40], &c1, &c2), "ek");
    assert_ne!(base, combine512(&[7u8; 32], &[8u8; 32], &ek, &[4u8; 40], &c2), "ct1");
    assert_ne!(base, combine512(&[7u8; 32], &[8u8; 32], &ek, &c1, &[4u8; 40]), "ct2");
    // a shifted field boundary cannot collide: (ct1 = A||x, ct2 = y) vs (ct1 = A, ct2 = x||y)
    assert_ne!(combine512(&[7u8; 32], &[8u8; 32], &ek, &[1, 2, 3], &[4, 5]), combine512(&[7u8; 32], &[8u8; 32], &ek, &[1, 2], &[3, 4, 5]));
    // and it is not the 256-bit combiner: a different label and width
    let narrow = combine(&[7u8; 32], &ek, &c1);
    assert_ne!(&base[..32], &narrow[..]);
}

#[test]
fn the_wire_is_versioned_by_length_and_refuses_the_old_response() {
    let (_st, offer) = start();
    let (_, resp) = responder_accept512(&offer, &M1, &M2).unwrap();
    let wire = resp.to_bytes();
    assert_eq!(wire.len(), RESPONSE512_LEN);
    assert_eq!(Response512::from_bytes(&wire), Some(resp));
    let (_, old) = responder_accept(&offer, &M1).unwrap();
    assert!(Response512::from_bytes(&old.to_bytes()).is_none(), "a 256-bit-session response is refused by the 512-bit parser");
    assert!(Response::from_bytes(&wire).is_none(), "and a 512-bit response is refused by the 256-bit parser");
    for cut in [0usize, 1, synthyrion_mlkem::CT_LEN, RESPONSE512_LEN - 1] {
        assert!(Response512::from_bytes(&wire[..cut]).is_none(), "truncated to {cut}");
    }
    let mut longer = wire.clone();
    longer.push(0);
    assert!(Response512::from_bytes(&longer).is_none());
}

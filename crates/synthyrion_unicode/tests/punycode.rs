// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// SPDX-License-Identifier: MIT OR Apache-2.0
// A `tests/` target is its own crate root: the workspace-level guard reaches none of it. `forbid`
// — unlike `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Added by the RED-TESTS
// lane, 2026-09-05, closing rootguard::the_real_tree_is_guarded_end_to_end.
#![forbid(unsafe_code)]
//! Punycode conformance — RFC 3492 §7.1's own worked example strings are the oracle.
//! Each `(code points, punycode)` pair is transcribed directly from the RFC's hex tables
//! (facts, rule 6a). We check BOTH directions (decode(puny) == cps and encode(cps) ==
//! puny) so a wrong table entry cannot be hidden by a one-directional bug, plus an
//! oracle-free round-trip (decode∘encode == identity) and malformed-input negative
//! controls that must be REJECTED, not silently accepted.

use synthyrion_unicode::punycode::{decode, encode, PunycodeError};

/// RFC 3492 §7.1 examples: (decoded scalar values, expected punycode without `xn--`).
/// Transcribed from the RFC's hexadecimal listings.
fn rfc_vectors() -> Vec<(&'static [u32], &'static str)> {
    vec![
        // (A) Arabic (Egyptian)
        (
            &[
                0x0644, 0x064A, 0x0647, 0x0645, 0x0627, 0x0628, 0x062A, 0x0643, 0x0644, 0x0645,
                0x0648, 0x0634, 0x0639, 0x0631, 0x0628, 0x064A, 0x061F,
            ],
            "egbpdaj6bu4bxfgehfvwxn",
        ),
        // (B) Chinese (simplified)
        (
            &[0x4ED6, 0x4EEC, 0x4E3A, 0x4EC0, 0x4E48, 0x4E0D, 0x8BF4, 0x4E2D, 0x6587],
            "ihqwcrb4cv8a8dqg056pqjye",
        ),
        // (C) Chinese (traditional)
        (
            &[0x4ED6, 0x5011, 0x7232, 0x4EC0, 0x9EBD, 0x4E0D, 0x8AAA, 0x4E2D, 0x6587],
            "ihqwctvzc91f659drss3x8bo0yb",
        ),
        // (D) Czech: Pro<ccaron>prost<ecaron>nemluv<iacute><ccaron>esky
        (
            &[
                0x0050, 0x0072, 0x006F, 0x010D, 0x0070, 0x0072, 0x006F, 0x0073, 0x0074, 0x011B,
                0x006E, 0x0065, 0x006D, 0x006C, 0x0075, 0x0076, 0x00ED, 0x010D, 0x0065, 0x0073,
                0x006B, 0x0079,
            ],
            "Proprostnemluvesky-uyb24dma41a",
        ),
        // (E) Hebrew
        (
            &[
                0x05DC, 0x05DE, 0x05D4, 0x05D4, 0x05DD, 0x05E4, 0x05E9, 0x05D5, 0x05D8, 0x05DC,
                0x05D0, 0x05DE, 0x05D3, 0x05D1, 0x05E8, 0x05D9, 0x05DD, 0x05E2, 0x05D1, 0x05E8,
                0x05D9, 0x05EA,
            ],
            "4dbcagdahymbxekheh6e0a7fei0b",
        ),
        // (F) Hindi (Devanagari)
        (
            &[
                0x092F, 0x0939, 0x0932, 0x094B, 0x0917, 0x0939, 0x093F, 0x0928, 0x094D, 0x0926,
                0x0940, 0x0915, 0x094D, 0x092F, 0x094B, 0x0902, 0x0928, 0x0939, 0x0940, 0x0902,
                0x092C, 0x094B, 0x0932, 0x0938, 0x0915, 0x0924, 0x0947, 0x0939, 0x0948, 0x0902,
            ],
            "i1baa7eci9glrd9b2ae1bj0hfcgg6iyaf8o0a1dig0cd",
        ),
        // (G) Japanese (kanji and hiragana)
        (
            &[
                0x306A, 0x305C, 0x307F, 0x3093, 0x306A, 0x65E5, 0x672C, 0x8A9E, 0x3092, 0x8A71,
                0x3057, 0x3066, 0x304F, 0x308C, 0x306A, 0x3044, 0x306E, 0x304B,
            ],
            "n8jok5ay5dzabd5bym9f0cm5685rrjetr6pdxa",
        ),
        // (H) Korean
        (
            &[
                0xC138, 0xACC4, 0xC758, 0xBAA8, 0xB4E0, 0xC0AC, 0xB78C, 0xB4E4, 0xC774, 0xD55C,
                0xAD6D, 0xC5B4, 0xB97C, 0xC774, 0xD574, 0xD55C, 0xB2E4, 0xBA74, 0xC5BC, 0xB9C8,
                0xB098, 0xC88B, 0xC744, 0xAE4C,
            ],
            "989aomsvi5e83db1d2a355cv1e0vak1dwrv93d5xbh15a0dt30a5jpsd879ccm6fea98c",
        ),
        // (I) Russian (Cyrillic)
        (
            &[
                0x043F, 0x043E, 0x0447, 0x0435, 0x043C, 0x0443, 0x0436, 0x0435, 0x043E, 0x043D,
                0x0438, 0x043D, 0x0435, 0x0433, 0x043E, 0x0432, 0x043E, 0x0440, 0x044F, 0x0442,
                0x043F, 0x043E, 0x0440, 0x0443, 0x0441, 0x0441, 0x043A, 0x0438,
            ],
            "b1abfaaepdrnnbgefbadotcwatmq2g4l",
        ),
        // (J) Spanish: Porqu<eacute>nopuedensimplementehablarenEspa<ntilde>ol
        (
            &[
                0x0050, 0x006F, 0x0072, 0x0071, 0x0075, 0x00E9, 0x006E, 0x006F, 0x0070, 0x0075,
                0x0065, 0x0064, 0x0065, 0x006E, 0x0073, 0x0069, 0x006D, 0x0070, 0x006C, 0x0065,
                0x006D, 0x0065, 0x006E, 0x0074, 0x0065, 0x0068, 0x0061, 0x0062, 0x006C, 0x0061,
                0x0072, 0x0065, 0x006E, 0x0045, 0x0073, 0x0070, 0x0061, 0x00F1, 0x006F, 0x006C,
            ],
            "PorqunopuedensimplementehablarenEspaol-fmd56a",
        ),
        // (S) Pure-ASCII with punctuation and spaces: "-> $1.00 <-"
        (
            &[
                0x002D, 0x003E, 0x0020, 0x0024, 0x0031, 0x002E, 0x0030, 0x0030, 0x0020, 0x003C,
                0x002D,
            ],
            "-> $1.00 <--",
        ),
    ]
}

fn cps_to_string(cps: &[u32]) -> String {
    cps.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

#[test]
fn rfc3492_decode_matches_examples() {
    let vecs = rfc_vectors();
    let mut passed = 0usize;
    for (cps, puny) in &vecs {
        let want = cps_to_string(cps);
        let got = decode(puny).unwrap_or_else(|e| panic!("decode({puny:?}) errored: {e:?}"));
        assert_eq!(got, want, "decode({puny:?}) mismatch");
        passed += 1;
    }
    eprintln!("RFC 3492 decode: {passed} of {} example vectors match", vecs.len());
    assert_eq!(passed, vecs.len());
}

#[test]
fn rfc3492_encode_matches_examples() {
    let vecs = rfc_vectors();
    let mut passed = 0usize;
    for (cps, puny) in &vecs {
        let src = cps_to_string(cps);
        let got = encode(&src).unwrap_or_else(|e| panic!("encode of {puny:?} errored: {e:?}"));
        assert_eq!(&got, puny, "encode -> punycode mismatch for expected {puny:?}");
        passed += 1;
    }
    eprintln!("RFC 3492 encode: {passed} of {} example vectors match", vecs.len());
    assert_eq!(passed, vecs.len());
}

#[test]
fn round_trip_is_identity() {
    // Oracle-free: decode(encode(x)) == x for every example plus some hand cases. This
    // catches an impl that is self-consistently WRONG in one direction against the RFC
    // strings but still internally invertible — so it is a distinct check, not a dup.
    let mut cases: Vec<String> = rfc_vectors().iter().map(|(c, _)| cps_to_string(c)).collect();
    cases.push("b\u{00FC}cher".into()); // bücher
    cases.push("\u{1F600}\u{1F601}".into()); // astral plane emoji
    cases.push("a".into());
    cases.push("".into());
    cases.push("ASCIIonly".into());
    for s in &cases {
        let enc = encode(s).unwrap_or_else(|e| panic!("encode({s:?}) errored: {e:?}"));
        let dec = decode(&enc).unwrap_or_else(|e| panic!("decode({enc:?}) errored: {e:?}"));
        assert_eq!(&dec, s, "round trip failed for {s:?} (via {enc:?})");
    }
    eprintln!("round trip: {} cases decode(encode(x)) == x", cases.len());
}

#[test]
fn negative_control_malformed_input_is_rejected() {
    // A non-base-36 code point in the extended part must be REJECTED (BadDigit), never
    // silently dropped. Here "a-!" has basic "a", then extended "!", which is not a digit.
    assert_eq!(decode("a-!"), Err(PunycodeError::BadDigit));

    // A non-ASCII code point in the extended part (no delimiter -> all extended) is also
    // not a digit.
    assert_eq!(decode("a\u{2603}"), Err(PunycodeError::BadDigit));

    // A pathological digit stream must be REJECTED, not silently accepted or wrapped —
    // whether it runs off the end mid-integer (UnexpectedEnd) or drives the accumulator
    // past u32 (Overflow). Either way it is an error, never a value.
    assert!(
        decode("zzzzzzzzzzzzzz").is_err(),
        "a pathological all-max-digit stream must be rejected"
    );
    // A crafted stream that forces the base-36 weight `w` past u32 returns Overflow
    // specifically: repeatedly staying at/above the threshold multiplies w by (base - t)
    // until it cannot fit. Prove that variant is actually reachable.
    assert_eq!(decode("00000000000"), Err(PunycodeError::Overflow));

    // Sanity: a well-formed label (RFC example A) must still DECODE — proving the negative
    // control rejects for the right reason, not because the decoder rejects everything.
    assert!(decode("egbpdaj6bu4bxfgehfvwxn").is_ok(), "decoder rejects a well-formed label");
    eprintln!("negative control: malformed punycode inputs rejected; a valid twin decodes");
}

/// **THE TWO REJECTIONS NOTHING DROVE, THE ONE THAT CANNOT FIRE, AND THE PROBE THAT PROVED
/// NOTHING.**
///
/// `PunycodeError`'s own doc says *"Every variant is a REJECTION the RFC mandates, never a
/// silently-swallowed condition"*. Measured 2026-09-10, three of its six variants had never been
/// reached by any test in this crate: `InvalidCodePoint`, `NotBasic` and
/// `BasicCodePointInExtended`. An untested rejection is a claim of protection, and this decoder
/// sits under IDNA -- where the thing being rejected IS the attack.
///
/// # The inputs are computed, not guessed
///
/// They invert RFC 3492 6.3's variable-length-integer emitter at `bias = INITIAL_BIAS` over an
/// empty output, so the decoder's FIRST insertion lands `n` on exactly the code point named:
///
///   * `"ib9b"`  -> `i = 55168`,   `n = 128 + 55168 = 0xD800` -- a HIGH SURROGATE. Not a scalar
///     value, and a decoder that emitted it would hand its caller an ill-formed string.
///   * `"en32g"` -> `i = 1113984`, `n = 0x110000` -- one past the last code point Unicode defines.
///   * `"dn32g"` -> `i = 1113983`, `n = 0x10FFFF` -- THE CONTROL, the last VALID code point, one
///     below the rejection. It must DECODE. Without it the two rejections above are equally
///     consistent with a decoder that refuses everything large, which is a negative control with
///     no positive control beside it.
///
/// # THE OBVIOUS PROBE PROVES NOTHING, AND THAT IS MEASURED RATHER THAN ASSERTED
///
/// The reading that suggests itself is that these inputs drive `decode`'s insert-time guard,
/// `if char::from_u32(n).is_none() { return Err(InvalidCodePoint) }`. They do not drive it
/// *alone*. DELETING THAT GUARD OUTRIGHT LEAVES ALL FIVE TESTS IN THIS FILE GREEN, measured
/// 2026-09-10: the assembly loop at the end of `decode` builds the `String` through
/// `char::from_u32(cp).ok_or(PunycodeError::InvalidCodePoint)?`, which refuses the identical
/// input with the identical error. THE PROPERTY IS DOUBLE-GUARDED AND NO SINGLE-SITE PROBE CAN
/// CONVICT IT. A row filed against either guard on the strength of one deletion would have been
/// a proof the code survives -- the trap V-498 records in the register in its other direction.
///
/// THE PROBE THAT DOES CONVICT is two-site: delete the insert-time guard AND change the assembly
/// loop to `char::from_u32(cp).unwrap_or('\u{FFFD}')`. This test then goes RED with
/// `left: Ok("\u{FFFD}"), right: Err(InvalidCodePoint)`, while THE OTHER FOUR TESTS IN THIS FILE
/// STAY GREEN -- the RFC 7.1 vectors in both directions, the round trip, and the malformed-input
/// negative control -- so the probe convicts the scalar-value property specifically and not
/// decoding wholesale. What this test therefore pins is the OBSERVABLE PROPERTY, *no surrogate
/// and no out-of-range value ever escapes `decode`*, and not the identity of the line enforcing
/// it. Said plainly here because a test that named one guard would be wrong about which.
///
/// # `BasicCodePointInExtended` is STRUCTURALLY UNREACHABLE and is recorded, not tested
///
/// Three facts about `decode` settle it without a run: `n` is `u32`; it is initialised to
/// `INITIAL_N` (128); and the only statement that ever changes it is `n = n.checked_add(...)`,
/// which cannot decrease it. So `if n < INITIAL_N` is dead on every input. RFC 3492 6.2 writes
/// that very step in braces -- `{if n is a basic code point then fail}` -- the RFC's own notation
/// for a step the preceding logic already guarantees. THE BRANCH IS CORRECT AND IS KEPT; what is
/// corrected is the claim that it protects anything, so no later reader counts it as live cover.
#[test]
fn a_decoded_surrogate_or_out_of_range_scalar_is_refused_and_the_last_valid_one_is_not() {
    // Rejections.
    assert_eq!(
        decode("ib9b"),
        Err(PunycodeError::InvalidCodePoint),
        "a stream placing n on the high surrogate U+D800 must be refused, not emitted"
    );
    assert_eq!(
        decode("en32g"),
        Err(PunycodeError::InvalidCodePoint),
        "a stream placing n one past U+10FFFF must be refused"
    );

    // THE CONTROL: one code point below the rejection, and it must decode to exactly that scalar.
    assert_eq!(
        decode("dn32g"),
        Ok(String::from("\u{10FFFF}")),
        "the last VALID code point must still decode -- otherwise the two refusals above prove \
         only that the decoder dislikes large numbers"
    );

    // A non-ASCII code point BEFORE the last delimiter is not a basic code point and the basic
    // part is copied verbatim, so it must be refused rather than copied through.
    assert_eq!(
        decode("\u{e9}-a"),
        Err(PunycodeError::NotBasic),
        "a non-basic code point in the basic part must be refused"
    );
    // Its ASCII twin, same shape, must decode -- so NotBasic convicts the code point and not the
    // presence of a delimiter.
    assert!(decode("e-a").is_ok(), "the all-ASCII twin of the NotBasic case must still decode");

    eprintln!(
        "punycode boundary: U+D800 and U+110000 refused, U+10FFFF decodes, non-basic basic-part \
         refused, its ASCII twin decodes"
    );
}

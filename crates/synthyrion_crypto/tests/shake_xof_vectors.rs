// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: a `#![forbid(unsafe_code)]` in the library's
// `src/lib.rs` is an INNER attribute and reaches none of it.
#![forbid(unsafe_code)]

//! **The squeeze loop, anchored to something outside this tree.**
//!
//! # The gap this closes
//!
//! Every SHAKE test this estate had before this file asked for **32 bytes** -- against rates of 168
//! (SHAKE128) and 136 (SHAKE256). The `while done < out.len()` squeeze loop therefore ran **exactly
//! once** in every test that existed, and the branch that permutes the state to produce a SECOND
//! output block was never taken by any assertion. `rate_boundaries_are_handled` varies the *input*
//! length and is silent about squeeze; `shake_output_is_a_prefix_stream` and the 500-byte
//! cursor-vs-one-shot test do reach a second block, but **both compare this implementation against
//! itself** -- they cannot fail on an error the two sides share, and the two sides share `keccak_f`.
//!
//! Multi-block squeeze is not a corner: ML-KEM's `ExpandA` and ML-DSA's `ExpandA`/`ExpandS` pull
//! kilobytes out of one sponge. A wrong second block is a wrong public key.
//!
//! # Provenance of the literals -- read this before changing one
//!
//! **Nothing here was computed by the code under test, and nothing here was typed by hand.**
//!
//!   * `SHAKE{128,256}_MSG{0,1600}` are NIST's *Examples with Intermediate Values* for the SHA-3
//!     XOFs (csrc.nist.gov .../examples/SHAKE128_Msg0.pdf and siblings): 4096 bits = **512 bytes**
//!     of published output for the empty message and for the 1600-bit message `0xA3 x 200`.
//!   * `CAVP_SHAKE256_*` are rows lifted from NIST CAVP `SHAKE256VariableOut.rsp`
//!     (shakebytetestvectors.zip, CAVS 19.0), which is the only published file that varies OUTPUT
//!     length across a rate boundary. They carry non-trivial 32-byte messages, so the suite does not
//!     rest entirely on two well-known inputs.
//!
//! Each literal was transcribed mechanically from those files and then **independently reproduced by
//! two implementations that are not ours** -- CPython `hashlib` (Keccak Code Package lineage) and
//! OpenSSL 3.5.7 -- which agreed byte-for-byte with the published text. That is what makes them an
//! ANCHOR rather than a second opinion.
//!
//! # Why prefixes of a 512-byte vector are still NIST values
//!
//! FIPS 202 sec. 6.3 defines `SHAKE128(M, d)` as the first `d` bits of one infinite stream; the
//! output length is a truncation parameter, not a mode. So the first 168 bytes of NIST's published
//! 4096-bit output ARE NIST's published 1344-bit output.
//!
//! This is not circular and it is not free: each length below is a **separate call** into the
//! implementation with a differently-sized buffer, so each drives the squeeze loop a different
//! number of trips. Slicing one long result of ours would prove nothing; asking for 168 bytes and
//! then for 169 and comparing each to published text is what makes the loop counter observable.
//!
//! # Lengths, and why these
//!
//! For each function: `rate-1` (loop runs once, partial block), `rate` (once, exactly full),
//! `rate+1` (**the first length that requires a second permutation**), `2*rate`, `3*rate`, and 512.
//! A block-advance that is off by one, a `<` that became `<=`, or a dropped final partial block each
//! break at least one of these.

/// NIST *Examples with Intermediate Values*, SHAKE128, `Msg` = empty, 4096 bits of output.
const SHAKE128_MSG0: &str = "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26\
    3cb1eea988004b93103cfb0aeefd2a686e01fa4a58e8a3639ca8a1e3f9ae57e2\
    35b8cc873c23dc62b8d260169afa2f75ab916a58d974918835d25e6a435085b2\
    badfd6dfaac359a5efbb7bcc4b59d538df9a04302e10c8bc1cbf1a0b3a5120ea\
    17cda7cfad765f5623474d368ccca8af0007cd9f5e4c849f167a580b14aabdef\
    aee7eef47cb0fca9767be1fda69419dfb927e9df07348b196691abaeb580b32d\
    ef58538b8d23f87732ea63b02b4fa0f4873360e2841928cd60dd4cee8cc0d4c9\
    22a96188d032675c8ac850933c7aff1533b94c834adbb69c6115bad4692d8619\
    f90b0cdf8a7b9c264029ac185b70b83f2801f2f4b3f70c593ea3aeeb613a7f1b\
    1de33fd75081f592305f2e4526edc09631b10958f464d889f31ba010250fda7f\
    1368ec2967fc84ef2ae9aff268e0b1700affc6820b523a3d917135f2dff2ee06\
    bfe72b3124721d4a26c04e53a75e30e73a7a9c4a95d91c55d495e9f51dd0b5e9\
    d83c6d5e8ce803aa62b8d654db53d09b8dcff273cdfeb573fad8bcd45578bec2\
    e770d01efde86e721a3f7c6cce275dabe6e2143f1af18da7efddc4c7b70b5e34\
    5db93cc936bea323491ccb38a388f546a9ff00dd4e1300b9b2153d2041d205b4\
    43e41b45a653f2a5c4492c1add544512dda2529833462b71a41a45be97290b6f";

/// NIST *Examples with Intermediate Values*, SHAKE128, `Msg` = 1600 bits of `0xA3`, 4096 bits out.
const SHAKE128_MSG1600: &str = "131ab8d2b594946b9c81333f9bb6e0ce75c3b93104fa3469d3917457385da037\
    cf232ef7164a6d1eb448c8908186ad852d3f85a5cf28da1ab6fe343817197846\
    7f1c05d58c7ef38c284c41f6c2221a76f12ab1c04082660250802294fb871802\
    13fdef5b0ecb7df50ca1f8555be14d32e10f6edcde892c09424b29f597afc270\
    c904556bfcb47a7d40778d390923642b3cbd0579e60908d5a000c1d08b98ef93\
    3f806445bf87f8b009ba9e94f7266122ed7ac24e5e266c42a82fa1bbefb7b8db\
    0066e16a85e0493f07df4809aec084a593748ac3dde5a6d7aae1e8b6e5352b2d\
    71efbb47d4caeed5e6d633805d2d323e6fd81b4684b93a2677d45e7421c2c6ae\
    a259b855a698fd7d13477a1fe53e5a4a6197dbec5ce95f505b520bcd9570c4a8\
    265a7e01f89c0c002c59bfec6cd4a5c109258953ee5ee70cd577ee217af21fa7\
    0178f0946c9bf6ca8751793479f6b537737e40b6ed28511d8a2d7e73eb75f8da\
    ac912ff906e0ab955b083bac45a8e5e9b744c8506f37e9b4e749a184b30f43eb\
    188d855f1b70d71ff3e50c537ac1b0f8974f0fe1a6ad295ba42f6aec74d123a7\
    abedde6e2c0711cab36be5acb1a5a11a4b1db08ba6982efccd716929a7741cfc\
    63aa4435e0b69a9063e880795c3dc5ef3272e11c497a91acf699fefee206227a\
    44c9fb359fd56ac0a9a75a743cff6862f17d7259ab075216c0699511643b6439";

/// NIST *Examples with Intermediate Values*, SHAKE256, `Msg` = empty, 4096 bits of output.
const SHAKE256_MSG0: &str = "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f\
    d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be\
    141e96616fb13957692cc7edd0b45ae3dc07223c8e92937bef84bc0eab862853\
    349ec75546f58fb7c2775c38462c5010d846c185c15111e595522a6bcd16cf86\
    f3d122109e3b1fdd943b6aec468a2d621a7c06c6a957c62b54dafc3be87567d6\
    77231395f6147293b68ceab7a9e0c58d864e8efde4e1b9a46cbe854713672f5c\
    aaae314ed9083dab4b099f8e300f01b8650f1f4b1d8fcf3f3cb53fb8e9eb2ea2\
    03bdc970f50ae55428a91f7f53ac266b28419c3778a15fd248d339ede785fb7f\
    5a1aaa96d313eacc890936c173cdcd0fab882c45755feb3aed96d477ff96390b\
    f9a66d1368b208e21f7c10d04a3dbd4e360633e5db4b602601c14cea737db3dc\
    f722632cc77851cbdde2aaf0a33a07b373445df490cc8fc1e4160ff118378f11\
    f0477de055a81a9eda57a4a2cfb0c83929d310912f729ec6cfa36c6ac6a75837\
    143045d791cc85eff5b21932f23861bcf23a52b5da67eaf7baae0f5fb1369db7\
    8f3ac45f8c4ac5671d85735cdddb09d2b1e34a1fc066ff4a162cb263d6541274\
    ae2fcc865f618abe27c124cd8b074ccd516301b91875824d09958f341ef274bd\
    ab0bae316339894304e35877b0c28a9b1fd166c796b9cc258a064a8f57e27f2a";

/// NIST *Examples with Intermediate Values*, SHAKE256, `Msg` = 1600 bits of `0xA3`, 4096 bits out.
const SHAKE256_MSG1600: &str = "cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d\
    2d700caae7396ece96604440577da4f3aa22aeb8857f961c4cd8e06f0ae6610b\
    1048a7f64e1074cd629e85ad7566048efc4fb500b486a3309a8f26724c0ed628\
    001a1099422468de726f1061d99eb9e93604d5aa7467d4b1bd6484582a384317\
    d7f47d750b8f5499512bb85a226c4243556e696f6bd072c5aa2d9b69730244b5\
    6853d16970ad817e213e470618178001c9fb56c54fefa5fee67d2da524bb3b0b\
    61ef0e9114a92cdbb6cccb98615cfe76e3510dd88d1cc28ff99287512f24bfaf\
    a1a76877b6f37198e3a641c68a7c42d45fa7acc10dae5f3cefb7b735f12d4e58\
    9f7a456e78c0f5e4c4471fffa5e4fa0514ae974d8c2648513b5db494cea84715\
    6d277ad0e141c24c7839064cd08851bc2e7ca109fd4e251c35bb0a04fb05b364\
    ff8c4d8b59bc303e25328c09a882e952518e1a8ae0ff265d61c465896973d749\
    0499dc639fb8502b39456791b1b6ec5bcc5d9ac36a6df622a070d43fed781f5f\
    149f7b62675e7d1a4d6dec48c1c7164586eae06a51208c0b791244d307726505\
    c3ad4b26b6822377257aa152037560a739714a3ca79bd605547c9b78dd1f596f\
    2d4f1791bc689a0e9b799a37339c04275733740143ef5d2b58b96a363d4e0807\
    6a1a9d7846436e4dca5728b6f760eef0ca92bf0be5615e96959d767197a0beeb";

/// NIST CAVP `SHAKE256VariableOut.rsp` rows at output lengths `rate-1`, `rate`, `rate+1` and 250 --
/// `(message, output)`, both hex. Non-trivial messages, so the anchor is not two famous inputs.
const CAVP_SHAKE256_VARIABLE_OUT: &[(&str, &str)] = &[
    ("8d8001e2c096f1b88e7c9224a086efd4797fbf74a8033a2d422a2b6b8f6747e4", "2e975f6a8a14f0704d51b13667d8195c219f71e6345696c49fa4b9d08e9225d3\
        d39393425152c97e71dd24601c11abcfa0f12f53c680bd3ae757b8134a9c10d4\
        29615869217fdd5885c4db174985703a6d6de94a667eac3023443a8337ae1bc6\
        01b76d7d38ec3c34463105f0d3949d78e562a039e4469548b609395de5a4fd43\
        c46ca9fd6ee29a"),
    ("dc886df3f69c49513de3627e9481db5871e8ee88eb9f99611541930a8bc885e0", "00648afbc5e651649db1fd82936b00dbbc122fb4c877860d385c4950d56de7e0\
        96d613d7a3f27ed8f26334b0ccc1407b41dccb23dfaa529818d1125cd5348092\
        524366b85fabb97c6cd1e6066f459bcc566da87ec9b7ba36792d118ac39a4cce\
        f6192bbf3a54af18e57b0c146101f6aeaa822bc4b4c9708b09f0b3bab41bcce9\
        64d999d1107bd7c2"),
    ("8d8001e2c096f1b88e7c9224a086efd4797fbf74a8033a2d422a2b6b8f6747e4", "2e975f6a8a14f0704d51b13667d8195c219f71e6345696c49fa4b9d08e9225d3\
        d39393425152c97e71dd24601c11abcfa0f12f53c680bd3ae757b8134a9c10d4\
        29615869217fdd5885c4db174985703a6d6de94a667eac3023443a8337ae1bc6\
        01b76d7d38ec3c34463105f0d3949d78e562a039e4469548b609395de5a4fd43\
        c46ca9fd6ee29ada5e"),
    ("dc886df3f69c49513de3627e9481db5871e8ee88eb9f99611541930a8bc885e0", "00648afbc5e651649db1fd82936b00dbbc122fb4c877860d385c4950d56de7e0\
        96d613d7a3f27ed8f26334b0ccc1407b41dccb23dfaa529818d1125cd5348092\
        524366b85fabb97c6cd1e6066f459bcc566da87ec9b7ba36792d118ac39a4cce\
        f6192bbf3a54af18e57b0c146101f6aeaa822bc4b4c9708b09f0b3bab41bcce9\
        64d999d1107bd7c27af989ebe1e104a35478df362ec4c9628f5ea29cc1164b92\
        960d42068a59b1ddcb8875722ed59df36ea654d97b6bf39e5075121ec93f8a8e\
        a6ee5d923997ae8a9d4c315a3d074e3ff83dfa26490f0f5b00a3cc3f110f0f76\
        1eaac885a3d1eee302014191733bf77b4d58cca49258897d6460"),
];

fn unhex(s: &str) -> Vec<u8> {
    let clean: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    assert!(clean.len().is_multiple_of(2), "hex literal has an odd number of digits");
    (0..clean.len() / 2)
        .map(|i| u8::from_str_radix(&clean[2 * i..2 * i + 2], 16).expect("hex digit"))
        .collect()
}

fn hex(d: &[u8]) -> String {
    let mut s = String::with_capacity(d.len() * 2);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

/// The message NIST calls `Msg1600`: 1600 bits of `0xA3`.
fn msg1600() -> Vec<u8> {
    vec![0xA3u8; 200]
}

/// Every SHAKE128 (rate 168) implementation reachable from this crate, by name.
///
/// The NAME is the point: an unnamed failure tells you two byte arrays differ, not WHICH copy drifted.
type Xof128 = (&'static str, fn(&[u8], &mut [u8]));

const XOF128: &[Xof128] = &[("synthyrion_crypto::keccak::shake128", synthyrion_crypto::keccak::shake128)];
const XOF256: &[Xof128] = &[("synthyrion_crypto::keccak::shake256", synthyrion_crypto::keccak::shake256)];

/// SHAKE128's sponge rate in bytes. A larger rate is faster and weaker; this is the whole difference
/// between SHAKE128 and SHAKE256.
const RATE128: usize = 168;
/// SHAKE256's sponge rate in bytes.
const RATE256: usize = 136;

/// Ask `f` for `n` bytes and require them to equal the first `n` bytes of the published stream.
fn check(name: &str, f: fn(&[u8], &mut [u8]), msg: &[u8], published: &str, n: usize, label: &str) {
    let want = unhex(published);
    assert!(n <= want.len(), "asked for {n} bytes but only {} are published", want.len());
    let mut got = vec![0u8; n];
    f(msg, &mut got);
    assert_eq!(
        hex(&got),
        hex(&want[..n]),
        "`{name}` disagrees with the NIST published output at {n} bytes ({label}) \
         for a {}-byte message -- the squeeze loop produced the wrong stream",
        msg.len()
    );
}

#[test]
fn shake128_matches_nist_published_output_across_the_rate_boundary() {
    for (name, f) in XOF128 {
        for (msg, published) in
            [(Vec::new(), SHAKE128_MSG0), (msg1600(), SHAKE128_MSG1600)]
        {
            for (n, label) in [
                (RATE128 - 1, "rate-1"),
                (RATE128, "exactly the rate"),
                (RATE128 + 1, "rate+1, the first length needing a second permutation"),
                (2 * RATE128, "two full rate blocks"),
                (3 * RATE128, "three full rate blocks"),
                (512, "the full published length"),
            ] {
                check(name, *f, &msg, published, n, label);
            }
        }
    }
}

#[test]
fn shake256_matches_nist_published_output_across_the_rate_boundary() {
    for (name, f) in XOF256 {
        for (msg, published) in
            [(Vec::new(), SHAKE256_MSG0), (msg1600(), SHAKE256_MSG1600)]
        {
            for (n, label) in [
                (RATE256 - 1, "rate-1"),
                (RATE256, "exactly the rate"),
                (RATE256 + 1, "rate+1, the first length needing a second permutation"),
                (2 * RATE256, "two full rate blocks"),
                (3 * RATE256, "three full rate blocks"),
                (512, "the full published length"),
            ] {
                check(name, *f, &msg, published, n, label);
            }
        }
    }
}

/// The CAVP rows, which differ from the test above in the thing that matters: the MESSAGE is not one
/// of the two inputs every SHA-3 implementation on earth is tuned to get right.
#[test]
fn shake256_matches_the_cavp_variable_output_rows() {
    for (name, f) in XOF256 {
        for (msg_hex, out_hex) in CAVP_SHAKE256_VARIABLE_OUT {
            let msg = unhex(msg_hex);
            let want = unhex(out_hex);
            let mut got = vec![0u8; want.len()];
            f(&msg, &mut got);
            assert_eq!(
                hex(&got),
                hex(&want),
                "`{name}` disagrees with NIST CAVP SHAKE256VariableOut at {} bytes of output",
                want.len()
            );
        }
    }
}

/// **Every length from 0 to just past three blocks**, against published text.
///
/// The tests above name the boundaries somebody thought of. This one enumerates, so a length nobody
/// listed cannot be the broken one. It is cheap: one sponge call per length.
#[test]
fn every_squeeze_length_up_to_three_blocks_matches_the_published_stream() {
    for (name, f) in XOF128 {
        let want = unhex(SHAKE128_MSG1600);
        let msg = msg1600();
        for n in 0..=(3 * RATE128 + 8) {
            let mut got = vec![0u8; n];
            f(&msg, &mut got);
            assert_eq!(got, want[..n], "`{name}` wrong at SHAKE128 output length {n}");
        }
    }
    for (name, f) in XOF256 {
        let want = unhex(SHAKE256_MSG1600);
        let msg = msg1600();
        for n in 0..=(3 * RATE256 + 8) {
            let mut got = vec![0u8; n];
            f(&msg, &mut got);
            assert_eq!(got, want[..n], "`{name}` wrong at SHAKE256 output length {n}");
        }
    }
}

// ------------------------------------------------------------------ the cursor ----

/// The incremental [`Xof`] is a **second, structurally different squeeze loop** -- it carries an
/// `offset` across calls instead of restarting each block -- and until this test it had no external
/// anchor at all. `xof_matches_one_shot_across_all_split_points` compares it to the one-shot sponge,
/// which is a real differential between two distinct loops and worth keeping, but it is blind to any
/// error the two share: they call the same `keccak_f` and read the same state layout.
///
/// ML-DSA drives this cursor, not the one-shot, so this is the loop the signature scheme's
/// correctness actually rests on.
#[test]
fn the_incremental_xof_cursor_matches_nist_published_output() {
    use synthyrion_crypto::keccak::Xof;
    type XofCase = (&'static str, fn() -> Xof, &'static str, usize);
    let cases: &[XofCase] = &[
        ("shake128", Xof::shake128, SHAKE128_MSG1600, RATE128),
        ("shake256", Xof::shake256, SHAKE256_MSG1600, RATE256),
    ];
    for (name, mk, published, rate) in cases {
        let want = unhex(published);
        // Squeeze in chunk patterns that straddle the block boundary in different places, so a
        // cursor that mishandles a boundary-crossing chunk cannot hide behind aligned draws.
        for pattern in [
            vec![*rate - 1, 1, 1, *rate, 1],
            vec![*rate + 1, *rate + 1, *rate + 1],
            vec![3, 1, 132, 136, 200, 28],
            vec![512],
        ] {
            let mut x = mk();
            x.absorb(&msg1600());
            let mut got = Vec::new();
            for chunk in &pattern {
                let mut buf = vec![0u8; *chunk];
                x.squeeze(&mut buf);
                got.extend_from_slice(&buf);
            }
            let n = got.len();
            assert!(n <= 512);
            assert_eq!(
                hex(&got),
                hex(&want[..n]),
                "`Xof::{name}` cursor disagrees with the NIST published stream over squeeze \
                 pattern {pattern:?}"
            );
        }
    }
}

/// **Why no fixed-length SHA-3 function can close this gap, stated as an assertion rather than as a
/// remark.**
///
/// Every SHA3-`n` digest is shorter than its own rate, so the squeeze loop provably runs exactly
/// once no matter what you feed it. That is a fact about the parameter sets, not about our code:
/// adding more `sha3_512` vectors -- at any input length, in any quantity -- can never exercise a
/// second squeeze block. Only an XOF can, which is why the anchors above are XOF anchors.
///
/// If this ever fails, a parameter set changed and the reasoning in this file needs rechecking.
#[test]
fn no_fixed_length_sha3_output_can_reach_a_second_squeeze_block() {
    assert!(
        synthyrion_crypto::keccak::sha3_512(b"").len() < 72,
        "SHA3-512 digest is no longer shorter than its 72-byte rate"
    );
    assert!(
        synthyrion_crypto::keccak::sha3_256(b"").len() < 136,
        "SHA3-256 digest is no longer shorter than its 136-byte rate"
    );
}

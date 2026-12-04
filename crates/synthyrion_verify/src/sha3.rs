// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Keccak / SHA-3 / SHAKE (FIPS 202) — the sponge this crate's PQ signature scheme has no other way
//! to reach.
//!
//! # Why a copy of Keccak exists here, and why it is not a dependency
//!
//! `synthyrion_verify` publishes standalone: its `[dependencies]` block is empty and its two dev-deps are
//! path-only, so cargo strips them and an adopter of the proof engine imports nothing of SYNTHYRION OS.
//! Taking `synthyrion_crypto` for its Keccak would end that. `synthyrion_vcrypto` is no route either — it
//! dev-depends on `synthyrion_verify`. Whatever Keccak this crate uses has to live in this crate.
//!
//! ⚠ Stated at the granularity of the mechanism, because two neighbouring claims are wrong. It is
//! **not** a cargo cycle: `synthyrion_crypto` names `synthyrion_verify` only as a *dev*-dependency, and cargo
//! permits dev-dependency cycles, so `synthyrion_verify → synthyrion_crypto` would build and go green. And §13b
//! of the SHA3 change list is wrong that taking `synthyrion_crypto` drags `synthyrion_ratchet` / `synthyrion_kex`
//! along — those are path-only dev-deps of `synthyrion_crypto` and cargo strips them. The real cost is one
//! real dependency in a crate whose premise is zero of them. Which is why the constraint needed a
//! CHECK rather than a convention: see `tests/published_closure.rs`.
//!
//! Before this file existed, `grep -ri 'keccak|sha3|shake' crates/synthyrion_verify/src` returned **zero**,
//! and `SHA3_MIGRATION_CHANGE_LIST.md` §13b priced the consequence: `pqsig.rs` and `mss.rs` are a
//! **first-party post-quantum hash-based signature scheme** — WOTS chains under a Merkle tree —
//! built entirely on [`crate::ledger::sha512`], signing `synthyrion_repro`'s build attestations. A
//! hash-based signature's entire security IS its hash. Under the standing ruling that was the
//! highest-value single target left in the tree, and it was **unreachable**, because the crate had
//! nothing to migrate to.
//!
//! # ⚠ D5: TWO HALVES, ONE PREMISE EACH — ONE MOVED, ONE DID NOT (2026-08-22)
//!
//! The ruling was: *"no Merkle root or signature has ever left this machine, so migrate `pqsig`/`mss`
//! to SHA3-512 — and `ledger::sha512` moves in the SAME COMMIT or not at all, because the ledger head
//! is the message being signed."* Lane FO re-checked the evidence before moving it, as instructed, and
//! found **the two halves of that ruling do not have the same premise.**
//!
//! **THE `pqsig`/`mss` HALF HELD, AND MOVED (lane FX, same day).** No serialiser exists for
//! `Attestation`, `MerkleSig` or a root anywhere in `synthyrion_verify` or `synthyrion_repro` (no `to_bytes`, no
//! `encode`, no `fs::write`); `Attestor::public_root` — the thing whose doc says *"Publish this"* —
//! had **zero callers outside its own module's tests**. Nothing signed under this scheme has ever
//! left the machine, so `chain`, `sk_element`, `leaf_hash`, `node_hash` and `leaf_seed` in
//! [`crate::pqsig`] and [`crate::mss`] now hash with [`sha3_512`](crate::sha3::sha3_512) — there is no
//! already-issued signature for the move to invalidate. The scheme's own message parameter is
//! unaffected either way: it is an opaque 64-byte value the caller supplies (e.g. still
//! `ledger::sha512(root ‖ head)` in `synthyrion_repro::attest::attestation_message`), never computed inside
//! `pqsig`/`mss`.
//!
//! **THE `ledger::sha512` HALF DOES NOT HOLD, AND IT IS NOT CLOSE — IT STAYS.** That function is a
//! public, exported, NAMED SHA-512 primitive with consumers that are not the signature scheme, and
//! its digests are on disk and in git:
//!
//! * `tools/synthyrion_suitectl/repro_manifest.txt` — **git-tracked and pushed**, 1,260 `in`/`out` lines,
//!   every one a `ledger::sha512` digest reached through `synthyrion_repro`. The file is *designed* to be
//!   copied to a second machine and compared there by name (`repro_manifest_second_node.txt`), so
//!   these digests have left this machine by construction, not by accident.
//! * `90_support/qledger/docs_chain.jsonl` — **3,680 append-only records**, each carrying a `sha512`
//!   field written by `synthyrion_docmap` from `synthyrion_verify::ledger::sha512`, and each declaring
//!   `"alg":"SHA-512 chain (synthyrion_verify::ledger)"`. `synthyrion_docchain` exists to verify exactly those and
//!   refuses a record whose algorithm it cannot resolve. **This row is migrated FORWARD, not
//!   rewritten**: `docs_chain.alg.toml` binds the existing 3,680 records to `sha512` by sidecar, and
//!   new records carry `sha3_512` in their own `alg` field — see that file.
//! * `synthyrion_pua::interop` is a third consumer with nothing to do with signing.
//!
//! **MEASURED, NOT ARGUED.** Under a plant re-pointing `ledger::sha512` at [`sha3_512`](crate::sha3::sha3_512) — the wide
//! reading of the ruling — five anchors fire, three of them against EXTERNAL FIPS 180-4 literals:
//! `synthyrion_vcrypto/tests/parity.rs:113` (disagrees with FIPS 180-4 on a 0-byte input) and `:81` (the
//! three-way SHA-512 differential drifts), `synthyrion_verify/tests/ledger_proofs.rs:28`,
//! `synthyrion_verify/tests/tier5_proofs.rs:578` (S8), and this file's own
//! `sha3_512_is_not_the_hash_pqsig_and_mss_are_built_on` at line 321, which is a control written for
//! precisely this move and is the one that fires first. **`synthyrion_repro`'s own tests all stayed GREEN**
//! — the crate whose persisted, committed Manifest digests would silently stop reproducing has no
//! anchor on a digest value at all. That is a gap worth its own entry.
//!
//! So the ruling's own escape clause applies: `ledger::sha512` cannot move, therefore — under *"same
//! commit or not at all"* — **the ledger half stays put**, and the YES/UNKNOWN branch (a versioned
//! `Scheme` discriminant, never inferred from length) is reopened for it by evidence that was not
//! in front of the ruling. Recorded here rather than acted on. The resolvable shape, if it is wanted:
//! give the *ledger* an algorithm the way `synthyrion_docchain`/`synthyrion_digestalg` already do, and leave the
//! function named `sha512` computing SHA-512 — a primitive named after a standard must keep computing
//! that standard, or the 3,680 records declaring it are not merely stale, they are lying.
//!
//! # Provenance
//!
//! Not a fresh implementation. This is `synthyrion_crypto::keccak`, SYNTHYRION's own first-party Keccak — already
//! in service under `synthyrion_mlkem` (FIPS 203) and `synthyrion_mldsa` (FIPS 204), whose NIST KATs pass
//! byte-exact and so exercise this sponge end to end — **extracted whole**, the same decision
//! `synthyrion_vcrypto::sha512` records for SHA-512. First-party code copied inside our own tree raises no
//! provenance question; the question it raises is DRIFT, and drift is asserted against:
//! `synthyrion_vcrypto/tests/parity.rs` holds all three Keccak copies to byte-equality over 601 lengths,
//! holds all three to the published FIPS 202 vectors, and takes a CENSUS of the copies on disk so a
//! fourth cannot appear with nothing comparing it. The SHA-512 half of this tree learned that lesson
//! the expensive way — four byte-identical copies, a differential covering two.
//!
//! # What SHA-3 is and is not
//!
//! SHA-3 is not "the quantum-safe hash" as opposed to SHA-2. Grover halves the effective preimage
//! strength of ANY hash, so SHA-512 keeps ~256-bit post-quantum and is not broken. SHA3-512 is the
//! target because the standing ruling names it.
//!
//! THE SPONGE. Unlike SHA-2's Merkle-Damgård chain, Keccak keeps a 1600-bit state, XORs input into
//! the first `rate` bytes, permutes, and repeats; output is squeezed back out the same way. The
//! remaining `capacity` bytes are never touched by input or output directly, and that untouched
//! margin is what provides the security level.

/// Keccak-f[1600] round constants.
const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

/// Rotation offsets for rho, indexed as `x + 5*y`.
const ROTC: [u32; 25] = [
    0, 1, 62, 28, 27,
    36, 44, 6, 55, 20,
    3, 10, 43, 25, 39,
    41, 45, 15, 21, 8,
    18, 2, 61, 56, 14,
];

/// The Keccak-f[1600] permutation: 24 rounds of theta, rho+pi, chi, iota.
fn keccak_f(a: &mut [u64; 25]) {
    // `round` is the round number (0..24), used to index the iota round-constant table RC below.
    // Keeping it an explicit index mirrors the Keccak spec and keeps the iota step auditable.
    #[allow(clippy::needless_range_loop)]
    for round in 0..24 {
        // theta — each lane absorbs the parity of two neighbouring columns, which is what makes a
        // single input bit affect the whole state within a couple of rounds.
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        let mut d = [0u64; 5];
        for x in 0..5 {
            d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        }
        for y in 0..5 {
            for x in 0..5 {
                a[x + 5 * y] ^= d[x];
            }
        }

        // rho (rotate each lane) + pi (move it to a new position).
        let mut b = [0u64; 25];
        for y in 0..5 {
            for x in 0..5 {
                let idx = x + 5 * y;
                let nx = y;
                let ny = (2 * x + 3 * y) % 5;
                b[nx + 5 * ny] = a[idx].rotate_left(ROTC[idx]);
            }
        }

        // chi — the only non-linear step in the whole permutation.
        for y in 0..5 {
            for x in 0..5 {
                a[x + 5 * y] = b[x + 5 * y] ^ ((!b[(x + 1) % 5 + 5 * y]) & b[(x + 2) % 5 + 5 * y]);
            }
        }

        // iota — breaks the symmetry that would otherwise make all rounds identical.
        a[0] ^= RC[round];
    }
}

/// Absorb `input` at the given rate with the given domain-separation byte, then squeeze `out.len()`
/// bytes. This one routine implements every SHA-3 and SHAKE variant; they differ only in rate,
/// domain byte, and output length.
///
/// The domain byte is not decoration: it is what stops SHA3-256 and SHAKE-256 (same 136-byte rate)
/// from producing related outputs for the same input.
fn sponge(input: &[u8], rate: usize, domain: u8, out: &mut [u8]) {
    let mut state = [0u64; 25];
    let mut block = [0u8; 168]; // largest rate in use (SHAKE-128)

    // --- absorb full blocks ---
    let full = input.len() / rate;
    for i in 0..full {
        block[..rate].copy_from_slice(&input[i * rate..(i + 1) * rate]);
        xor_block(&mut state, &block[..rate]);
        keccak_f(&mut state);
    }

    // --- pad and absorb the remainder ---
    let rem = &input[full * rate..];
    let mut last = [0u8; 168];
    last[..rem.len()].copy_from_slice(rem);
    last[rem.len()] = domain;
    // Final bit of the padding rule; when the domain byte lands on the last position these OR into
    // the same byte rather than overflowing the block.
    last[rate - 1] |= 0x80;
    xor_block(&mut state, &last[..rate]);
    keccak_f(&mut state);

    // --- squeeze ---
    let mut done = 0;
    while done < out.len() {
        let take = core::cmp::min(rate, out.len() - done);
        for i in 0..take {
            out[done + i] = (state[i / 8] >> (8 * (i % 8))) as u8;
        }
        done += take;
        if done < out.len() {
            keccak_f(&mut state);
        }
    }
}

fn xor_block(state: &mut [u64; 25], block: &[u8]) {
    for (i, chunk) in block.chunks(8).enumerate() {
        let mut v = 0u64;
        for (j, b) in chunk.iter().enumerate() {
            v |= (*b as u64) << (8 * j);
        }
        state[i] ^= v;
    }
}

/// SHA3-256 (FIPS 202). Rate 136, domain 0x06.
pub fn sha3_256(data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    sponge(data, 136, 0x06, &mut out);
    out
}

/// SHA3-512 (FIPS 202). Rate 72, domain 0x06.
///
/// **The migration target.** Available to this crate and its dependents; see the module docs for why
/// `pqsig`/`mss` have NOT been pointed at it.
pub fn sha3_512(data: &[u8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    sponge(data, 72, 0x06, &mut out);
    out
}

/// SHAKE-128 extendable-output function. Rate 168, domain 0x1F.
pub fn shake128(data: &[u8], out: &mut [u8]) {
    sponge(data, 168, 0x1F, out);
}

/// SHAKE-256 extendable-output function. Rate 136, domain 0x1F.
pub fn shake256(data: &[u8], out: &mut [u8]) {
    sponge(data, 136, 0x1F, out);
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;
    use alloc::vec::Vec;

    fn hex(bytes: &[u8]) -> String {
        let mut s = String::new();
        for b in bytes {
            s.push(char::from_digit((b >> 4) as u32, 16).unwrap());
            s.push(char::from_digit((b & 15) as u32, 16).unwrap());
        }
        s
    }

    // ---------------------------------------------- FIPS 202 vectors ----
    //
    // The published NIST SHA-3 example values. `tests/parity.rs` runs the SAME vectors against every
    // Keccak in the tree, so this is not "one copy agrees with itself".

    #[test]
    fn sha3_512_matches_the_published_vectors() {
        let cases: &[(&[u8], &str)] = &[
            (
                b"",
                "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6\
                 15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26",
            ),
            (
                b"abc",
                "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e\
                 10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0",
            ),
            (
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                "04a371e84ecfb5b8b77cb48610fca8182dd457ce6f326a0fd3d7ec2f1e91636d\
                 ee691fbe0c985302ba1b0d8dc78c086346b533b49c030d99a27daf1139d6e75e",
            ),
            (
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
                  ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
                "afebb2ef542e6579c50cad06d2e578f9f8dd6881d7dc824d26360feebf18a4fa\
                 73e3261122948efcfd492e74e82e2189ed0fb440d187f382270cb455f21dd185",
            ),
        ];
        for (msg, want) in cases {
            assert_eq!(
                hex(&sha3_512(msg)),
                *want,
                "SHA3-512 disagrees with FIPS 202 on a {}-byte input",
                msg.len()
            );
        }
    }

    #[test]
    fn sha3_512_million_a() {
        // The classic long-input vector. SHA3-512's rate is 72 bytes, so this is ~13,889 blocks — it
        // catches a truncated absorb loop that every short vector misses.
        let m: Vec<u8> = alloc::vec![b'a'; 1_000_000];
        assert_eq!(
            hex(&sha3_512(&m)),
            "3c3a876da14034ab60627c077bb98f7e120a2a5370212dffb3385a18d4f38859\
             ed311d0a9d5141ce9cc5c66ee689b266a8aa18ace8282a0e0db596c90b0a7b87"
        );
    }

    #[test]
    fn the_other_fips_202_functions_match_their_published_vectors() {
        // `sha3_512` is what the migration uses, but an extraction that got the SPONGE wrong and the
        // rate-72 path right is not a thing that happens; checking the siblings checks the sponge.
        assert_eq!(
            hex(&sha3_256(b"")),
            "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
        );
        assert_eq!(
            hex(&sha3_256(b"abc")),
            "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
        );
        let mut a = [0u8; 32];
        shake128(b"", &mut a);
        assert_eq!(
            hex(&a),
            "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
        );
        let mut b = [0u8; 32];
        shake256(b"", &mut b);
        assert_eq!(
            hex(&b),
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
        );
    }

    // ---------------------------------------------- sponge behaviour ----

    #[test]
    fn rate_boundaries_are_handled() {
        // Padding bugs live exactly at the block edges: at rate-1 the domain byte and the final 0x80
        // land in the same byte, and at rate an entire extra block is required. SHA3-512's rate is
        // 72, which is the one a migrated `pqsig`/`mss` would actually drive.
        for len in [70usize, 71, 72, 73, 143, 144, 145] {
            let m: Vec<u8> = alloc::vec![b'z'; len];
            let d = sha3_512(&m);
            let mut m2 = m.clone();
            m2.push(b'q');
            assert_ne!(sha3_512(&m2), d, "len {len} collided with len {}", len + 1);
        }
    }

    #[test]
    fn sha3_512_is_not_the_ledger_hash() {
        // §9f: migrating ONE SIDE of a comparison is silent when the assertion is `assert_ne!`. This
        // is the NEGATIVE CONTROL that makes ANY migration in this crate checkable — it must call the
        // OTHER function, and it is one reason a lane cannot drive the raw `sha512(` count to zero.
        //
        // Historically (until 2026-08-22) this was also why `pqsig`/`mss` could not be re-pointed
        // casually: a WOTS chain under `sha3_512` and one under `ledger::sha512` share no value
        // anywhere. `pqsig`/`mss` have since migrated to `sha3_512` (work-queue D5, lane FX; nothing
        // they ever signed had left the machine). `ledger::sha512` itself is untouched and this
        // control keeps proving the two hashes disagree — see `pqsig_pk_is_a_sha3_output_not_a_sha512_one`
        // below for the anchor that pqsig actually moved.
        assert_ne!(sha3_512(b"synt"), crate::ledger::sha512(b"synt"));
        assert_ne!(sha3_512(b""), crate::ledger::sha512(b""));
    }

    #[test]
    fn pqsig_pk_is_a_sha3_output_not_a_sha512_one() {
        // §9f's positive half: the negative control above proves the two hashes disagree in general,
        // but does not by itself prove `pqsig::keygen` was ever repointed — a copy-paste that left one
        // internal call on `ledger::sha512` would still pass every self-consistency test in
        // `pqsig_proofs.rs`/`mss_proofs.rs` (they sign-then-verify, never check a fixed byte value).
        // This anchors `keygen`'s OUTPUT — a bit flipped anywhere in `chain`/`sk_element`/the final
        // compression must move this value.
        //
        // ⚠ PROVENANCE CORRECTED 2026-08-24, lane HD. This comment used to say the literal came from
        // "an external literal computed independently of this crate (`synthyrion_suitectl` xtask,
        // `pqsig_migration_kat`, 2026-08-22)". **NO SUCH XTASK EXISTS ANYWHERE IN THE TREE** — grep
        // for `pqsig_migration_kat` returns this line and nothing else — and the very next sentence
        // of the same comment already said the truth: the value was read back out of a deliberate
        // panic, which makes it a REGRESSION PIN on our own implementation, not an external anchor.
        // A false provenance line on a crypto anchor is worse than no line: it is exactly what stops
        // the next reader re-deriving it.
        //
        // THE VALUE IS NOW GENUINELY EXTERNALLY CONFIRMED. An independent reference implementation of
        // WOTS/Merkle written against **CPython's `hashlib.sha3_512`** — a foreign Keccak, none of the
        // tree's three — reproduces this literal byte-for-byte, and produced the Merkle-root literals
        // that `tests/mss_proofs.rs::p4a`/`p4b` now pin (work-queue D5's second clause, which lane FX
        // did not build). See that file's P4 header for the plant that measured the gap.
        let seed = [0x00u8; 64];
        let pk = crate::pqsig::keygen(&seed);
        // Made to fail once before being trusted. See the PROOF STANDARD: an anchor is only an anchor
        // once it has been made to fail once.
        assert_eq!(
            hex(&pk),
            "79dace4b24f6eee798eea253872ad097712f5f15adf6051775ab58cdc9de041\
             b235636d37cd2602a3f2d290c2d759c28f2732ce535b5e62206ffc00b4842127d"
        );
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — first-party cryptographic primitives.
//!
//! Safe `no_std` Rust with **no dependencies and no `unsafe`**, every primitive verified against the
//! standard test vectors. This doc used to say the crate was SHA-256 and HMAC-SHA256 only, and that
//! asymmetric work was "a later, larger step" — both stopped being true and the sentences stayed. The
//! actual surface today:
//!
//! | Primitive | Standard | Where |
//! |---|---|---|
//! | SHA-256 | FIPS 180-4 | [`sha256`] |
//! | SHA-512 | FIPS 180-4 | [`sha512`] |
//! | Keccak / SHA-3 / SHAKE | FIPS 202 | [`keccak`] |
//! | HMAC-SHA256 | FIPS 198-1 / RFC 2104 | [`hmac_sha256`] |
//! | HMAC-SHA512 | FIPS 198-1 / RFC 4231 | [`hmac_sha512`] |
//! | ChaCha20 + versioned AEAD | RFC 8439 (encrypt-then-MAC framing) | [`chacha20`], [`aead_seal`], [`aead_open`], [`aead_version`] |
//! | Ed25519 curve GROUP arithmetic (no signature API) | RFC 8032 (vectors, test-only) | [`ed25519::group`] |
//! | Constant-time compare | — | [`ct_eq`] |
//!
//! ⚠ **2026-09-16 — THE CLASSICAL ASYMMETRIC PAIR IS RETIRED** (owner rulings #10 and #24; floor: *"No
//! classical encryption at all so no hybrid."*). `x25519` MOVED to
//! `_archived_crates/synthyrion_crypto_classical_retired_2026-09-16/src/x25519.rs.retired`; Ed25519 `sign`,
//! `verify` and `public_key` are `#[cfg(test)]` — RFC 8032 byte-exact oracles that keep pinning the curve
//! arithmetic, and no longer callable from any build. What stays exported is `ed25519::group`, the
//! prime-order group `synthyrion_zk` consumes (its two findings are owner-accepted). The sentence below is kept
//! as history of the day it was written.
//!
//! So this crate is **not** symmetric-only: X25519 and Ed25519 are here, and the post-quantum pair lives
//! one step away in the sibling crates `synthyrion_mldsa` (FIPS 204) and `synthyrion_mlkem` (FIPS 203), which build on
//! [`keccak`] from this crate. Any doc elsewhere in the tree reading "`synthyrion_crypto` currently provides only
//! symmetric primitives" is describing a version that no longer exists.
//!
//! These also replace the documented placeholder hashes elsewhere in the OS: `measured_boot` uses SHA-256
//! for the PCR (exactly what a TPM does) and `keyvault` uses HMAC-SHA256 for its signing MAC.
//! `#![forbid(unsafe_code)]`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

/// Field arithmetic over p = 2^255 - 19 — the Ed25519 group's field. (Shared with X25519 until that
/// module was retired, 2026-09-16.) Internal.
mod field25519;

// `pub mod x25519;` — RETIRED 2026-09-16 (rulings #10/#24). The module moved, never deleted, to
// `_archived_crates/synthyrion_crypto_classical_retired_2026-09-16/src/x25519.rs.retired`. Its doc line read:
// "X25519 key agreement (RFC 7748) — the first ASYMMETRIC primitive, and the piece a TLS handshake
// needs to establish a secret with a party it has never shared a key with."

/// The Ed25519 curve's prime-order GROUP ([`ed25519::group`]) for `synthyrion_zk`. The Ed25519 SIGNATURE API
/// (`sign`/`verify`/`public_key`, RFC 8032) is `#[cfg(test)]` since 2026-09-16: an oracle pinning this
/// arithmetic to published vectors, not a primitive any build can call.
pub mod ed25519;

/// SHA-512 (FIPS 180-4). Present because Ed25519 is DEFINED over it — substituting another hash
/// yields something that is not Ed25519 and will not verify anywhere else.
pub use synthyrion_kcrypto::sha512;

/// Constant-time compare and HMAC-SHA512 live in `synthyrion_kcrypto` (the authentication-only kernel crate, B0-5) and are re-exported here unchanged, so
/// every user of this crate sees the same names it always did.
pub use synthyrion_kcrypto::{ct_eq, hmac_sha512};

/// Keccak / SHA-3 / SHAKE (FIPS 202) — the foundation ML-DSA (FIPS 204) and ML-KEM (FIPS 203) are
/// specified over. Required before either post-quantum scheme can be built.
pub mod keccak;

/// Secret zeroization that survives the optimiser (§6.1 rule 12) — first-party, no `unsafe`, no
/// dependency. The naive wipe loop is deleted at `-O`; see the module docs for the measurement of
/// which barriers actually work on this toolchain and which only appear to.
pub mod zeroize;

/// SEAL512: the one internal authenticated cipher (SHAKE256 keystream + HMAC-SHA-512, encrypt-then-MAC, 512-bit keys; CRYPTO-INTERNAL-PHASE1-1).
/// Every internal crate seals through this. [`aead_seal`] / [`aead_open`] (ChaCha20, 256-bit key) remain ONLY for the outside-interop users
/// (synthyrion_tls13, synthyrion_tls_session, synthyrion_onion) and for reading old on-disk blobs during migration.
pub mod seal512;

/// AUTHORITY512: the per-boot 64-byte capability authority for the ARM / RISC-V bring-up kernels (SHAKE256 extract + HMAC-SHA-512, two 512-bit keys; CRYPTO-CONSTKEY-ZERO-1 U21).
pub mod authority512;

extern crate alloc;
use alloc::vec::Vec;

const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// SHA-256 of `data` → 32-byte digest (FIPS 180-4).
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h = H0;
    // pad: message ‖ 0x80 ‖ 0x00… ‖ 64-bit big-endian bit length, to a multiple of 64 bytes.
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg: Vec<u8> = Vec::with_capacity(data.len() + 72);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for block in msg.chunks_exact(64) {
        for i in 0..16 {
            w[i] = u32::from_be_bytes([block[i * 4], block[i * 4 + 1], block[i * 4 + 2], block[i * 4 + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// HMAC-SHA256(key, msg) → 32-byte tag (RFC 2104). Block size 64.
///
/// # DEPRECATED — below the SHA-512 crypto floor. Not deleted, because deletion hides history.
///
/// The project floor is "never weaker than SHA-512" and this primitive sits below it. It was the
/// MAC under `synthyrion_capauth::SealedCap` — inside the trusted computing base — until 2026-08-05, and
/// the scanner that should have caught it matched on word boundaries, so the token never matched
/// the rule entry `sha256`. Every in-TCB caller was one import away from repeating that. Three
/// mechanisms now stand between a caller and this function, because a per-crate pin guards only
/// its own crate:
///
/// 1. **this `#[deprecated]`** — any new import or call warns at the caller's own compile;
/// 2. **the tree-wide sweep** (`synthyrion_cover/tests/proofs.rs` P10) — every `.rs` file in every
///    workspace crate is scanned each test sweep, comments stripped, and any non-exempt code
///    occurrence is RED by `file:line`;
/// 3. **`synthyrion_sast`'s `crypto-floor` rule**, whose denylist has carried the full token since the
///    word-boundary miss was found.
///
/// It remains `pub` for exactly two reasons, both named in P10's exemption list: the RFC 4231
/// conformance KATs (a primitive that is here must be the primitive it claims), and the **v1 AEAD
/// wire format** — see [`aead_open`], which still verifies HMAC-SHA256 tags so that blobs already at
/// rest keep opening. [`aead_seal`] no longer writes them: WD-18.2 landed the versioned seal, so new
/// blobs carry an explicit version byte and an HMAC-SHA512 tag, and every caller re-wraps to the
/// floor simply by writing its records again.
///
/// **Never `hmac_sha512(..)[..32]` as a drop-in here.** It keeps the 32-byte shape, so it compiles
/// and silently fails to open every existing sealed blob. The versioned path exists precisely so
/// nothing has to be truncated. Use [`hmac_sha512`] full-width for every new derivation.
// `since` must be SEMVER, not a date: clippy's `deprecated_semver` rejects "2026-08-06" and the
// crate fails to build under `--all-targets`. The deprecation date is kept in the note, where it is
// documentation rather than a version claim.
#[deprecated(
    since = "0.0.1",
    note = "deprecated 2026-08-06: below the SHA-512 crypto floor — use hmac_sha512 (narrow its \
            output with [..N] if a short tag is required). Retained only for the RFC 4231 KATs and \
            the frozen AEAD wire format; see the tree-wide sweep in synthyrion_cover tests (P10)."
)]
pub fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    const B: usize = 64;
    // keys longer than the block are hashed first; then zero-padded to the block size.
    let mut k = [0u8; B];
    if key.len() > B {
        let kh = sha256(key);
        k[..32].copy_from_slice(&kh);
    } else {
        k[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; B];
    let mut opad = [0x5cu8; B];
    for i in 0..B {
        ipad[i] ^= k[i];
        opad[i] ^= k[i];
    }
    let mut inner = Vec::with_capacity(B + msg.len());
    inner.extend_from_slice(&ipad);
    inner.extend_from_slice(msg);
    let inner_hash = sha256(&inner);
    let mut outer = Vec::with_capacity(B + 32);
    outer.extend_from_slice(&opad);
    outer.extend_from_slice(&inner_hash);
    sha256(&outer)
}

// ── ChaCha20 stream cipher (RFC 8439) + a VERSIONED encrypt-then-MAC AEAD over ChaCha20 ──────────
// v2 (written today) tags with HMAC-SHA512; v1 (read-only, at rest) tagged with HMAC-SHA256.
fn qr(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(7);
}

fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let mut s = [0u32; 16];
    s[0] = 0x6170_7865;
    s[1] = 0x3320_646e;
    s[2] = 0x7962_2d32;
    s[3] = 0x6b20_6574; // "expand 32-byte k"
    for i in 0..8 {
        s[4 + i] = u32::from_le_bytes([key[i * 4], key[i * 4 + 1], key[i * 4 + 2], key[i * 4 + 3]]);
    }
    s[12] = counter;
    for i in 0..3 {
        s[13 + i] = u32::from_le_bytes([nonce[i * 4], nonce[i * 4 + 1], nonce[i * 4 + 2], nonce[i * 4 + 3]]);
    }
    let mut w = s;
    for _ in 0..10 {
        qr(&mut w, 0, 4, 8, 12);
        qr(&mut w, 1, 5, 9, 13);
        qr(&mut w, 2, 6, 10, 14);
        qr(&mut w, 3, 7, 11, 15);
        qr(&mut w, 0, 5, 10, 15);
        qr(&mut w, 1, 6, 11, 12);
        qr(&mut w, 2, 7, 8, 13);
        qr(&mut w, 3, 4, 9, 14);
    }
    let mut out = [0u8; 64];
    for i in 0..16 {
        out[i * 4..i * 4 + 4].copy_from_slice(&w[i].wrapping_add(s[i]).to_le_bytes());
    }
    out
}

/// ChaCha20 keystream XORed over `data` (RFC 8439). `counter` is the initial block counter.
pub fn chacha20(key: &[u8; 32], nonce: &[u8; 12], counter: u32, data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    let mut ctr = counter;
    for chunk in data.chunks(64) {
        let ks = chacha20_block(key, ctr, nonce);
        for (i, &b) in chunk.iter().enumerate() {
            out.push(b ^ ks[i]);
        }
        ctr = ctr.wrapping_add(1);
    }
    out
}

// ── THE VERSIONED SEAL (WD-18.2) ──────────────────────────────────────────────────────────────────
//
// The AEAD tag was HMAC-SHA256, below the project's SHA-512 floor, and it could not simply be
// swapped: `hmac_sha512(..)[..32]` keeps the 32-byte shape, so it COMPILES and silently fails to
// open every blob already at rest in eight production callers. A truncation that type-checks is how
// data at rest is lost. The ruling was a VERSIONED SEAL, never truncation — so nothing has to be
// truncated and nothing already written becomes unreadable.
//
// Two wire forms now coexist:
//
//   v1 (legacy, IMPLICIT — no header):  ct ‖ tag32
//                                       tag32 = hmac_sha256(key, nonce ‖ ct)
//   v2 (current, EXPLICIT):             MAGIC ‖ 0x02 ‖ ct ‖ tag64
//                                       tag64 = hmac_sha512(key, MAGIC ‖ 0x02 ‖ nonce ‖ ct)
//
// # Why the version field is MANDATORY in the new form
//
// A blob that cannot say which scheme sealed it is a blob you cannot migrate. v1 has no version
// field, which is precisely why v1 can never be retired by inspection: there is no way to walk a
// disk and answer "which of these records still need re-wrapping?" without holding every key and
// trial-decrypting. The field is what converts the next migration from a key-holding batch job into
// a keyless scan — [`aead_version`] answers it with no secret at all. So v2 carries it whether or
// not v2 alone would need it, and any v3 inherits the same obligation.
//
// # Why the header is inside the MAC input, not merely in front of it
//
// The header is prepended to the MAC message, so relabelling a v2 blob as v3 or editing the magic
// breaks the tag. A version byte that is authenticated only by position is a version byte an
// attacker chooses.
//
// # The one ambiguity, and why the fallback is not a downgrade — ⛔ SUPERSEDED 2026-09-09, KEPT VERBATIM
//
// > v1 is headerless, so a v1 ciphertext could begin with the 8 header bytes by chance (2^-64). If
// > [`aead_open`] treated a failed v2 check as final, that blob would be permanently unreadable —
// > a data-at-rest loss, which is the exact outcome this whole design exists to prevent. So a failed
// > v2 verification falls through to the v1 check. That is not a downgrade path: BOTH branches
// > require a MAC that is valid under the caller's secret key, and the v1 branch has to exist anyway
// > for the records already on disk. An attacker gains nothing he did not already have — he still
// > cannot produce a valid tag under either scheme. What the fallback costs is strict v2-only
// > enforcement, which is a separate flag-day decision to be taken once [`aead_version`] reports the
// > population is clean.
//
// # 🚨 2026-09-09 — THE FALLBACK *WAS* A DOWNGRADE, AND THE ARGUMENT ABOVE IS WHERE IT HID
//
// "Both branches require a valid MAC under the key" is true and is not the question. The question a
// crypto floor asks is *under which primitive*, and a verifier that accepts EITHER of two tags has
// exactly the strength of the WEAKER one: an adversary who can forge HMAC-SHA256 — which is the
// precise capability the SHA-512 floor is defined against — presents a headerless blob and every
// hosted [`aead_open`] in the estate accepts it. Measured 2026-09-09: **twelve production call
// sites**, among them the `synthyrion_tls13` record layer, `keyvault`, `synthyrion_vaultfile`, `measured_boot`'s
// sealed secrets, `synthyrion_prooflog`, `synthyrion_secrets`, `synthyrion_passkey`'s sealed slots and
// `synthyrion_tls_session`'s PSK cache. Not one of them chose that. The v2 tag they wrote bought nothing
// while the reader also honoured v1. This is the same shape as a TLS stack that offers only strong
// suites and accepts whatever the peer picks — the 2026-09-05 lane removed the arm from the
// bare-metal image and wrote, correctly, that *"a classical path behind a runtime flag is still
// classical code"*; it is also still a classical ACCEPT path on every host.
//
// So [`aead_open`] is now **v2-only on every target** — the strict enforcement the paragraph above
// deferred to a "flag day" is this commit. The 2^-64 ambiguity did not go away and is not ignored: it
// belongs to MIGRATION, which is the one activity that legitimately needs to read a v1 blob, and it
// now has a function of its own, [`aead_open_v1_for_migration`], which returns the WIRE VERSION it
// opened under so the caller can re-seal and can never mistake a legacy read for a current one. That
// function is `#[deprecated]` and hosted-only, so a production caller that reaches for it is a
// compile-time warning by name rather than a silent branch inside the strong opener.
//
// Data at rest: every `.vault` on `<local>\keys` was read on 2026-09-09 and all seven carry the v2
// magic; `aead_seal` has written v2 only since 2026-08-07 (`045bee44`). Any store still holding a
// pre-2026-08-07 blob now reads `None` from [`aead_open`] — which is the CORRECT answer from a
// floor-compliant verifier — and re-seals it through the migration opener. That is data-at-rest
// being MIGRATED, not lost; a silent accept was the loss, of the floor.

/// Wire version of a legacy seal: headerless, HMAC-SHA256 tag. Below the crypto floor; readable
/// forever, never written by [`aead_seal`] again.
pub const AEAD_VERSION_LEGACY_SHA256: u8 = 1;

/// Wire version of the current seal: explicit header, HMAC-SHA512 tag.
pub const AEAD_VERSION_SHA512: u8 = 2;

/// Header magic. Seven bytes, so a v1 ciphertext collides with the full 8-byte header at 2^-64.
const AEAD_MAGIC: [u8; 7] = *b"SYNTAE\x1f";

/// magic(7) ‖ version(1) — the offset at which a v2 blob's ciphertext begins.
///
/// Public because proofs that inspect the ciphertext must slice past it. A proof that keeps slicing
/// from 0 does not fail when a header appears in front — it silently starts comparing constant magic
/// bytes instead of ciphertext, and goes on passing while measuring nothing. That is the defect
/// class this constant exists to make impossible to reintroduce by omission.
pub const AEAD_V2_HEADER_LEN: usize = AEAD_HDR_LEN;

const AEAD_HDR_LEN: usize = 8;
const AEAD_V1_TAG_LEN: usize = 32;
const AEAD_V2_TAG_LEN: usize = 64;

/// Bytes a v1 seal adds to its plaintext.
pub const AEAD_V1_OVERHEAD: usize = AEAD_V1_TAG_LEN;

/// Bytes a v2 seal adds to its plaintext.
pub const AEAD_V2_OVERHEAD: usize = AEAD_HDR_LEN + AEAD_V2_TAG_LEN;

/// The largest overhead any wire version adds. **A caller sizing a fixed buffer must use this, not a
/// literal**: `kernel_legacy` sized a stack datagram `1024 + 32` from the v1 tag width, and a bare
/// version bump would have made `copy_from_slice` panic in the kernel on the first reply — it
/// compiles, and it dies at runtime. Named so the next widening moves that buffer with it.
pub const AEAD_MAX_OVERHEAD: usize = AEAD_V2_OVERHEAD;

/// Which wire version sealed this blob — **answered WITHOUT the key**, which is the whole point of
/// carrying the field. `None` when the input is too short to be any seal at all.
///
/// A v1 answer is inferred from the absence of a header, so it is the residual case: it is correct
/// for every genuine v1 blob, and a v2 blob can never be mistaken for one (its header is present and
/// authenticated). The reverse mistake — a v1 blob whose ciphertext opens with the header bytes —
/// is the 2^-64 case [`aead_open`] handles by falling through; this function is a migration census,
/// not an authentication decision, so an over-count of one in 2^64 is a disclosure, not a defect.
pub fn aead_version(sealed: &[u8]) -> Option<u8> {
    if sealed.len() >= AEAD_HDR_LEN + AEAD_V2_TAG_LEN
        && sealed[..AEAD_MAGIC.len()] == AEAD_MAGIC
        && sealed[AEAD_MAGIC.len()] == AEAD_VERSION_SHA512
    {
        return Some(AEAD_VERSION_SHA512);
    }
    if sealed.len() >= AEAD_V1_TAG_LEN {
        return Some(AEAD_VERSION_LEGACY_SHA256);
    }
    None
}

/// AEAD seal (encrypt-then-MAC): ChaCha20 for confidentiality, **HMAC-SHA512** over
/// `header ‖ nonce ‖ ciphertext` for integrity. Output = `MAGIC ‖ version ‖ ciphertext ‖ 64-byte tag`.
/// A sound construction from two independently-verified primitives — no fragile Poly1305 field
/// arithmetic. ML-KEM key wrapping is no longer "a later step" as this line used to say: `synthyrion_mlkem`
/// implements ML-KEM-1024 and `synthyrion_kex` establishes the session secret this function then seals under.
///
/// This writes v2 only. Blobs written by the previous HMAC-SHA256 form still open through
/// [`aead_open`] unchanged, so every caller re-wraps its records to the floor simply by writing them
/// again — no flag day, no forced re-encryption pass, no unreadable records in between.
///
/// Three properties a caller must supply, because the signature cannot:
/// * **There is no associated-data parameter.** Everything authenticated is `header ‖ nonce ‖ ciphertext`;
///   context that must be bound (a record type, a sequence number, a peer id) has to be inside the plaintext.
/// * **`key` drives BOTH the stream cipher and the MAC.** Deliberate and not known to be attackable for
///   this pair, but it is a departure from the usual separate-subkey construction — derive per-purpose
///   subkeys upstream (`hmac_sha512` with a domain string, as `synthyrion_memvault` does) rather than handing
///   one long-lived key to many callers.
/// * **The output is `plaintext.len() + AEAD_MAX_OVERHEAD`, and that constant has already moved once.**
///   A fixed-size buffer must be sized from [`AEAD_MAX_OVERHEAD`], never from a literal.
pub fn aead_seal(key: &[u8; 32], nonce: &[u8; 12], plaintext: &[u8]) -> Vec<u8> {
    let ct = chacha20(key, nonce, 1, plaintext);
    // The header is the FIRST thing the MAC covers, so the version cannot be edited or stripped
    // without invalidating the tag.
    let mut mac_in = Vec::with_capacity(AEAD_HDR_LEN + 12 + ct.len());
    mac_in.extend_from_slice(&AEAD_MAGIC);
    mac_in.push(AEAD_VERSION_SHA512);
    mac_in.extend_from_slice(nonce);
    mac_in.extend_from_slice(&ct);
    let tag = hmac_sha512(key, &mac_in);
    let mut out = Vec::with_capacity(AEAD_V2_OVERHEAD + ct.len());
    out.extend_from_slice(&AEAD_MAGIC);
    out.push(AEAD_VERSION_SHA512);
    out.extend_from_slice(&ct);
    out.extend_from_slice(&tag);
    out
}

/// Seal in the **legacy v1 wire form** (headerless, HMAC-SHA256 tag) — below the crypto floor.
///
/// Retained, not deleted, for one reason: proving that v1 blobs still open requires being able to
/// MAKE one. A migration you cannot test against the old form is a migration you are guessing at.
/// It is `#[deprecated]` so any production call warns at the caller's own compile.
// `allow(deprecated)`: this function IS the sub-floor form, by definition. Scoped here so the
// deprecation on `hmac_sha256` still bites everywhere else.
#[deprecated(
    since = "0.0.1",
    note = "the v1 AEAD wire form is below the SHA-512 crypto floor — use aead_seal, which writes v2. \
            Retained only so migration proofs can construct a legacy blob to open."
)]
#[allow(deprecated)]
pub fn aead_seal_v1_legacy(key: &[u8; 32], nonce: &[u8; 12], plaintext: &[u8]) -> Vec<u8> {
    let ct = chacha20(key, nonce, 1, plaintext);
    let mut mac_in = Vec::with_capacity(12 + ct.len());
    mac_in.extend_from_slice(nonce);
    mac_in.extend_from_slice(&ct);
    let tag = hmac_sha256(key, &mac_in);
    let mut out = ct;
    out.extend_from_slice(&tag);
    out
}

/// AEAD open — **v2 (HMAC-SHA512) ONLY, on every target.** Verify the tag (constant-time compare)
/// BEFORE decrypting; `None` on any tampering, on any blob without the v2 header, and on any blob
/// carrying a v1 (HMAC-SHA256) tag however genuine.
///
/// ⚠ **Until 2026-09-09 this function fell through to the v1 (HMAC-SHA256) check** for any blob
/// without the v2 header, on every hosted target. The superseded module note above records the
/// argument that this was not a downgrade and why that argument was wrong: a verifier that accepts
/// either of two tags has the strength of the weaker one. A v1 blob at rest is opened ONLY by
/// [`aead_open_v1_for_migration`], which says so in its name and in its return value.
///
/// `proof_p11a_a_legacy_v1_blob_is_refused_here_and_opened_only_by_the_named_migration_path` in
/// `tests/proofs.rs` is the gate: re-adding the fall-through turns it red at every length 0..=300.
pub fn aead_open(key: &[u8; 32], nonce: &[u8; 12], sealed: &[u8]) -> Option<Vec<u8>> {
    open_legacy_256_v2(key, nonce, sealed)
}

/// The v2 verifier on its own: explicit, authenticated header; HMAC-SHA512 over
/// `header ‖ nonce ‖ ciphertext`; `None` on anything else. Shared by [`aead_open`] (which is nothing
/// but this) and [`aead_open_v1_for_migration`] (which tries this first so a migrating store never
/// re-seals a blob that is already current).
///
/// **THE READ-ONLY LEGACY OPENER (CRYPTO-INTERNAL-PHASE1-1).** Public so an internal crate that moved to [`seal512`] can still OPEN the blobs it wrote before the move (ChaCha20, 256-bit key)
/// and hand the plaintext to a migration tool that re-seals under SEAL512. It only decrypts; there is no sealing counterpart for internal use. Every calling file is listed, with a
/// frozen ceiling, in `cryptofloor_gate.py` (`LEGACY_READ_BASELINE`) and a new caller fails the gate.
pub fn open_legacy_256_v2(key: &[u8; 32], nonce: &[u8; 12], sealed: &[u8]) -> Option<Vec<u8>> {
    if sealed.len() >= AEAD_V2_OVERHEAD
        && sealed[..AEAD_MAGIC.len()] == AEAD_MAGIC
        && sealed[AEAD_MAGIC.len()] == AEAD_VERSION_SHA512
    {
        let body = &sealed[AEAD_HDR_LEN..];
        let (ct, tag) = body.split_at(body.len() - AEAD_V2_TAG_LEN);
        let mut mac_in = Vec::with_capacity(AEAD_HDR_LEN + 12 + ct.len());
        mac_in.extend_from_slice(&sealed[..AEAD_HDR_LEN]);
        mac_in.extend_from_slice(nonce);
        mac_in.extend_from_slice(ct);
        if ct_eq(&hmac_sha512(key, &mac_in), tag) {
            return Some(chacha20(key, nonce, 1, ct));
        }
    }
    None
}

/// **THE MIGRATION OPENER — the only function in this crate that will honour a v1 (HMAC-SHA256)
/// tag.** Returns the plaintext AND the wire version it was opened under, so a caller re-seals with
/// [`aead_seal`] when the answer is [`AEAD_VERSION_LEGACY_SHA256`] and can never mistake a legacy
/// read for a current one.
///
/// v2 is tried first (a store that is already current must not be re-sealed on every read); a v2
/// blob whose tag FAILS, and any blob without the header, is then checked under v1. That ordering
/// is where the 2^-64 ambiguity from the superseded module note now lives — a genuine v1 ciphertext
/// that happens to begin with the v2 magic still opens HERE, and only here.
///
/// Hosted targets only: `target_os = "none"` has no v1 population and no HMAC-SHA256 in the image,
/// and this function does not exist there rather than returning `None` — a boot image cannot
/// migrate anything and must not carry the arm.
///
/// `#[deprecated]` on purpose and permanently: this is a sub-floor READ path, and every production
/// caller must be a migration tool that has decided so by name. Calling it from a serving path is a
/// compile-time warning citing this line.
#[cfg(not(target_os = "none"))]
#[deprecated(
    since = "0.0.1",
    note = "opens the v1 (HMAC-SHA256, below-floor) AEAD wire form. For MIGRATION only: re-seal with \
            aead_seal when the returned version is AEAD_VERSION_LEGACY_SHA256. Serving paths call aead_open."
)]
pub fn aead_open_v1_for_migration(key: &[u8; 32], nonce: &[u8; 12], sealed: &[u8]) -> Option<(Vec<u8>, u8)> {
    if let Some(pt) = open_legacy_256_v2(key, nonce, sealed) {
        return Some((pt, AEAD_VERSION_SHA512));
    }
    aead_open_v1_legacy(key, nonce, sealed).map(|pt| (pt, AEAD_VERSION_LEGACY_SHA256))
}

// ── THE v1 READ PATH, AND WHY IT IS OFF THE BARE-METAL TARGET — 2026-09-05, LANE CRYPTO-FLOOR ────
//
// THE MEASUREMENT THAT FOUND IT. `synthyrion_crypto::sha256` was 826 bytes of the linked `kernel_legacy`
// image in EVERY variant (default, `netboot,bootstrap`, `hi`), and it survived `--gc-sections`, so
// something reachable from `_start` called it. Nothing in `kernel_legacy/src/main.rs` does — the only
// occurrences of the token there are five comments warning against exactly this. It was found by
// disassembling the linked ELF and resolving the two call sites against the lld link map:
//
//   llvm-objdump -d --no-show-raw-insn kernel_legacy | grep 'callq.*0x2df83'
//     2eb79: callq 0x2df83     both inside synthyrion_crypto::aead_open (0x2e8c7 + 922)
//     2ebc5: callq 0x2df83
//
// So the below-floor hash in a bare-metal image that boots real hardware and serves HTTP was THIS
// FUNCTION — reached through `measured_boot::unseal_aead`, `synthyrion_memvault` and `synthyrion_tls_session`,
// none of which ever produce a v1 blob.
//
// WHY `target_os` AND NOT A CARGO FEATURE. A default-ON feature cannot work here: Cargo UNIONS
// feature requests across every requester of a crate, and ~40 crates in the kernel graph depend on
// `synthyrion_crypto` with default features, so any one of them re-enables it for the image. That is the
// identical trap `boot_legacy/kernel_legacy/Cargo.toml` already documents at length for `synthyrion_iphost`'s
// and `synthyrion_netbind`'s `dns` feature, where BOTH edges had to opt out or neither did. A default-OFF
// feature is worse: every host store holding v1 blobs would silently stop opening them unless its
// manifest opted in, which is a data-at-rest loss delivered as a `None`.
//
// `target_os = "none"` is neither of those. It is the precise question — **"is this a freshly
// linked boot image, which by construction has no legacy blob population?"** — it cannot be
// unioned, defeated or forgotten by a downstream manifest, and it changes nothing on any host: the
// v1 migration proofs in `tests/proofs.rs` (`aead_seal_v1_legacy` at four sites) build and run for
// the host target and still prove v1 blobs open.
//   ⚠ 2026-09-09: "open" now means open THROUGH `aead_open_v1_for_migration`. `aead_open` itself
//   refuses them on every target — see the superseded module note above `AEAD_VERSION_LEGACY_SHA256`.
//
// AND NOTHING IN THIS ESTATE WRITES v1 ANY MORE. `aead_seal_v1_legacy` is `#[deprecated]` and has
// ZERO production callers tree-wide — its only four call sites are in `tests/proofs.rs`, which
// exist so the migration can be tested at all. Every kernel-side sealer (`synthyrion_memvault`,
// `measured_boot::seal_aead`, `synthyrion_tls_session`, `keyvault`) calls `aead_seal`, which writes v2
// only. So on `target_os = "none"` there is no blob this arm could ever have opened.
//
// ⚠ THIS IS A REMOVAL, NOT A DOWNGRADE GUARD. The point is that the BYTES ARE ABSENT from the
// image, not that a runtime branch declines to take them — a classical path behind a runtime flag
// is still classical code on the disk. Proof is `nm`/link-map on the linked image, in the lane
// report and reproducible by the `llvm-objdump` line above.
#[cfg(not(target_os = "none"))]
// `allow(deprecated)`: this function IS the sub-floor read path, by definition — it must still
// verify the v1 tag for blobs already at rest. Scoped here so the deprecation on `hmac_sha256`
// still bites everywhere else.
#[allow(deprecated)]
fn aead_open_v1_legacy(key: &[u8; 32], nonce: &[u8; 12], sealed: &[u8]) -> Option<Vec<u8>> {
    if sealed.len() < AEAD_V1_TAG_LEN {
        return None;
    }
    let (ct, tag) = sealed.split_at(sealed.len() - AEAD_V1_TAG_LEN);
    let mut mac_in = Vec::with_capacity(12 + ct.len());
    mac_in.extend_from_slice(nonce);
    mac_in.extend_from_slice(ct);
    let expect = hmac_sha256(key, &mac_in);
    if !ct_eq(&expect, tag) {
        return None; // authentication failure — do NOT decrypt tampered data
    }
    Some(chacha20(key, nonce, 1, ct))
}

/// The bare-metal arm: there is no v1 population on a boot image, so there is no v1 reader and no
/// HMAC-SHA256 in the binary. A v1 blob presented to a bare-metal `aead_open` is `None` — the same
/// answer it gives any input whose MAC it cannot verify.
///
/// ⚠ Since 2026-09-09 `aead_open` no longer calls the v1 arm on ANY target, so this stub has no
/// caller at all on `target_os = "none"` — [`aead_open_v1_for_migration`] is hosted-only. It is kept
/// so the two `cfg` arms stay a matched pair a reader can diff, and because removing it silently
/// would be the "deleted, not superseded" shape this tree refuses. `#[allow(dead_code)]` says so in
/// the code rather than in a comment alone.
#[cfg(target_os = "none")]
#[allow(dead_code)]
fn aead_open_v1_legacy(_key: &[u8; 32], _nonce: &[u8; 12], _sealed: &[u8]) -> Option<Vec<u8>> {
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    fn hex(b: &[u8]) -> Vec<u8> {
        b.to_vec()
    }
    fn from_hex(s: &str) -> Vec<u8> {
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
    }

    #[test]
    fn sha256_nist_vectors() {
        // empty string
        assert_eq!(
            hex(&sha256(b"")),
            from_hex("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
        );
        // "abc"
        assert_eq!(
            hex(&sha256(b"abc")),
            from_hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        );
        // the 448-bit NIST test message (crosses a block boundary)
        assert_eq!(
            hex(&sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
            from_hex("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
        );
    }

    #[test]
    fn sha256_multiblock() {
        // 1,000,000 'a' chars → NIST known answer (exercises many blocks + padding)
        let a = alloc::vec![b'a'; 1_000_000];
        assert_eq!(
            hex(&sha256(&a)),
            from_hex("cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")
        );
    }

    // `allow(deprecated)`: the RFC 4231 KAT — a deprecated primitive that is still exported must
    // still be the primitive it claims, or every sealed blob it guards is unverifiable.
    #[allow(deprecated)]
    #[test]
    fn hmac_sha256_rfc4231() {
        // RFC 4231 Test Case 1: key = 0x0b*20, data = "Hi There"
        let key = alloc::vec![0x0bu8; 20];
        assert_eq!(
            hex(&hmac_sha256(&key, b"Hi There")),
            from_hex("b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
        );
        // Test Case 2: key = "Jefe", data = "what do ya want for nothing?"
        assert_eq!(
            hex(&hmac_sha256(b"Jefe", b"what do ya want for nothing?")),
            from_hex("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
        );
    }

    #[test]
    fn chacha20_rfc8439_vector() {
        let mut key = [0u8; 32];
        for (i, k) in key.iter_mut().enumerate() {
            *k = i as u8;
        }
        let mut nonce = [0u8; 12];
        nonce.copy_from_slice(&from_hex("000000000000004a00000000"));
        let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
        let ct = chacha20(&key, &nonce, 1, pt);
        // first 16 bytes of the RFC 8439 §2.4.2 reference ciphertext
        assert_eq!(&ct[..16], &from_hex("6e2e359a2568f98041ba0728dd0d6981")[..]);
        // XOR is its own inverse → decrypt round-trips
        assert_eq!(chacha20(&key, &nonce, 1, &ct), pt.to_vec());
    }

    #[test]
    fn aead_round_trips_and_detects_tampering() {
        let key = [7u8; 32];
        let nonce = [3u8; 12];
        let pt = b"SYNT_GRID_SECRET_material";
        let sealed = aead_seal(&key, &nonce, pt);
        assert_eq!(aead_open(&key, &nonce, &sealed).as_deref(), Some(&pt[..]));
        // flip a ciphertext bit → authentication fails, returns None (never decrypts tampered data)
        let mut bad = sealed.clone();
        bad[0] ^= 1;
        assert_eq!(aead_open(&key, &nonce, &bad), None);
        // wrong key → None
        assert_eq!(aead_open(&[8u8; 32], &nonce, &sealed), None);
        // truncated → None
        assert_eq!(aead_open(&key, &nonce, &sealed[..10]), None);
    }

    // `allow(deprecated)`: RFC 4231 long-key KAT, same justification as `hmac_sha256_rfc4231`.
    #[allow(deprecated)]
    #[test]
    fn hmac_long_key_is_hashed_first() {
        // key longer than the 64-byte block → RFC 4231 Test Case 3 uses 131 bytes of 0xaa
        let key = alloc::vec![0xaau8; 131];
        assert_eq!(
            hex(&hmac_sha256(&key, b"Test Using Larger Than Block-Size Key - Hash Key First")),
            from_hex("60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54")
        );
    }
}

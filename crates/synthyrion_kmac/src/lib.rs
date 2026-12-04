// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — **KMAC128 / KMAC256 and cSHAKE**, NIST SP 800-185.
//!
//! # Why this crate exists
//!
//! A survey of the estate's SHA-3 migration surface classified 438 hash sites. 399 of them are
//! UNKEYED digests and can move to SHA3-512 the moment their store records an algorithm
//! (`synthyrion_digestalg`). **39 are keyed — HMAC over SHA-512 — and they could not move at all**, for a
//! reason that is not a refusal and not a policy: the tree contained **no KMAC, no cSHAKE and no
//! HMAC-SHA3**. There was no sponge-family MAC to migrate a keyed site *to*. That is a missing
//! primitive, so this crate builds it.
//!
//! This crate deliberately migrates **nothing**. It is the primitive plus its proof. Several of
//! those 39 sites derive keys that other stores bind to, so moving them is a separate piece of work
//! with its own binder analysis.
//!
//! # Why KMAC and not "HMAC with SHA-3"
//!
//! HMAC-SHA3 is well defined and would be perfectly secure. It is also **redundant**, and the reason
//! is worth stating because the next reader will ask.
//!
//! HMAC exists to solve a specific problem with Merkle–Damgård hashes (MD5, SHA-1, SHA-2). In that
//! construction the digest *is* the entire internal state at the end of the message, so anyone
//! holding `H(m)` can resume the computation and produce `H(m || padding || suffix)` **without
//! knowing `m`** — the length-extension attack. That is exactly why the naive keyed hash `H(K || m)`
//! is broken for SHA-2, and exactly why HMAC wraps the hash twice with two derived keys.
//!
//! Keccak is a **sponge**, not Merkle–Damgård. Its output is a squeeze of `rate` bytes off a 1600-bit
//! state whose `capacity` bytes are never exposed, so the digest is not the state and the computation
//! cannot be resumed from it. Length extension does not apply. Wrapping a sponge in HMAC therefore
//! buys nothing and costs two extra permutations plus a second key schedule — it is a repair kit
//! bolted to a machine that never had the fault.
//!
//! NIST reached the same conclusion and specified **KMAC** (SP 800-185) as the sponge-native MAC:
//! one pass, keyed by absorbing `bytepad(encode_string(K), rate)` ahead of the message, with an
//! unambiguous encoding so that no two distinct `(K, X, S)` triples produce the same absorbed byte
//! string. That last property is the substance of the design, and [`left_encode`]-style prefixing is
//! how it is obtained — see "Why the encodings matter" below.
//!
//! **Decision: KMAC.** HMAC-SHA3 was considered and rejected as strictly-worse-and-equal — no
//! security gain, more work per call, and a second construction to audit. The one argument for
//! HMAC-SHA3 would be interoperating with an outside party that only speaks HMAC; the estate has no
//! such party, and the outer-layer debt is tracked elsewhere.
//!
//! # Strength, and the post-quantum floor
//!
//! `KMAC256` is the crate's intended default and what [`kmac256_tag`] produces. Justification:
//!
//! * KMAC256 runs the sponge at rate 136 / **capacity 512**, giving a 256-bit security level. A MAC
//!   forgery is not a search Grover accelerates the way a preimage is, but the estate's floor is
//!   stated as a *security level*, not as a digest length, and 256-bit classical capacity is the
//!   level that survives the generic-quantum-speedup argument with margin.
//! * KMAC128 (rate 168 / capacity 256) is provided because the NIST vectors for it are the strongest
//!   available evidence that the encoding layer here is correct, and refusing to implement it would
//!   have thrown away 4 of the 10 published proofs. It is **not** the recommended choice for new
//!   sites and its doc says so.
//! * The default tag is 64 bytes ([`TAG_BYTES`]). Nothing here is a hybrid: this is a single
//!   sponge-native construction over Keccak, with no classical-plus-PQ belt-and-braces layering.
//!
//! # Why the encodings matter
//!
//! `KMAC(K, X, S)` absorbs a single byte string built from three variable-length inputs. If they were
//! merely concatenated, `K="ab", X="c"` and `K="a", X="bc"` would absorb identically and authenticate
//! each other's messages. SP 800-185 prevents that with three primitives, all implemented here from
//! the specification's definitions:
//!
//! * `left_encode(x)` — `x` as big-endian bytes, prefixed by a single byte giving the count.
//! * `right_encode(x)` — the same bytes with the count as a **suffix**, so it can be parsed backwards
//!   from the end of the message (which is precisely why KMAC puts the output length there).
//! * `encode_string(S)` — `left_encode(len(S) in BITS) || S`. Note **bits, not bytes**; getting that
//!   wrong produces a function that is self-consistent and matches no vector on earth.
//! * `bytepad(X, w)` — `left_encode(w) || X`, zero-filled up to a multiple of `w`.
//!
//! # Provenance
//!
//! Written from SP 800-185's own definitions. No other implementation's source was read — a
//! specification is facts, someone's code is expression. Verified against **all ten** published NIST
//! sample vectors (4 cSHAKE, 6 KMAC), transcribed from the NIST sample documents; see `src/tests.rs`.
//! Separately verified against 33 vectors drawn from NIST's official ACVP KMAC-128/KMAC-256
//! conformance answer key (`usnistgov/ACVP-Server`, `gen-val/json-files/KMAC-{128,256}-1.0`), the
//! byte-aligned subset of that suite a byte-slice API can exercise; see `tests/kat.rs`.
//!
//! `no_std`, `#![forbid(unsafe_code)]`, no third-party dependencies, and it does not contain a second
//! Keccak — it drives the one in [`synthyrion_crypto::keccak`].

#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

use synthyrion_crypto::ct_eq;
use synthyrion_crypto::keccak::{shake128, shake256, Xof};
use synthyrion_crypto::zeroize::zeroize;

/// The default KMAC256 tag length in bytes (512 bits) — see the crate docs on the strength floor.
pub const TAG_BYTES: usize = 64;

/// The largest sponge rate used here (SHAKE-128 / cSHAKE-128, 168 bytes). `bytepad` never has to
/// emit more zero bytes than `w - 1`, so one buffer of this size covers every fill this crate does.
const MAX_RATE: usize = 168;

/// The function-name string `N` that SP 800-185 assigns to KMAC. It is fixed by the standard; it is
/// NOT the customization string, which is the caller's `S`.
const KMAC_NAME: &[u8] = b"KMAC";

// ---------------------------------------------------------------- SP 800-185 §2.3 encodings ----

/// Number of bytes needed to represent `x`, **minimum 1**.
///
/// The minimum is not an implementation nicety: SP 800-185 defines both encodings for `x = 0` with
/// `n = 1`, i.e. a single `0x00` byte, and `left_encode(0) = 01 00` is directly observable in the
/// NIST cSHAKE samples as the encoding of the empty function name.
fn sig_bytes(x: u64) -> usize {
    let mut n = 1usize;
    let mut v = x >> 8;
    while v > 0 {
        n += 1;
        v >>= 8;
    }
    n
}

/// SP 800-185 `left_encode(x)`: the byte count, then `x` big-endian.
///
/// Writes into `buf` and returns the used prefix. 9 bytes is always enough: at most 8 value bytes for
/// a `u64` plus the 1-byte count.
fn left_encode(x: u64, buf: &mut [u8; 9]) -> &[u8] {
    let n = sig_bytes(x);
    buf[0] = n as u8;
    for (i, slot) in buf[1..=n].iter_mut().enumerate() {
        *slot = (x >> (8 * (n - 1 - i))) as u8;
    }
    &buf[..1 + n]
}

/// SP 800-185 `right_encode(x)`: `x` big-endian, then the byte count as a **suffix**.
fn right_encode(x: u64, buf: &mut [u8; 9]) -> &[u8] {
    let n = sig_bytes(x);
    for (i, slot) in buf[..n].iter_mut().enumerate() {
        *slot = (x >> (8 * (n - 1 - i))) as u8;
    }
    buf[n] = n as u8;
    &buf[..n + 1]
}

// ---------------------------------------------------------------------------- the feed ----

/// A sponge plus the byte counter `bytepad` needs.
///
/// SP 800-185 defines `bytepad(X, w)` over a fully materialised byte string. Materialising it would
/// mean allocating a buffer as large as the key (and, for cSHAKE, the customization string), which a
/// `no_std` crate with no allocator cannot do. It is not necessary: `bytepad` only ever *appends*
/// zeros to reach a multiple of `w`, so the same bytes can be absorbed incrementally as long as
/// something counts how many have gone in since the region opened. That is this struct.
struct Feed {
    xof: Xof,
    /// Bytes absorbed since the current `bytepad` region began.
    written: usize,
}

impl Feed {
    fn new(xof: Xof) -> Self {
        Feed { xof, written: 0 }
    }

    fn absorb(&mut self, data: &[u8]) {
        self.xof.absorb(data);
        self.written = self.written.saturating_add(data.len());
    }

    /// Open a `bytepad(..., w)` region, where `w` is the sponge's own rate: emit `left_encode(w)` and
    /// restart the counter.
    fn begin_bytepad(&mut self) {
        self.written = 0;
        let w = self.xof.rate() as u64;
        let mut b = [0u8; 9];
        let enc = left_encode(w, &mut b);
        // `left_encode(w)` is itself inside the padded region, so it is absorbed through `absorb`
        // and counted. Emitting it before resetting `written` would leave the fill short.
        self.xof.absorb(enc);
        self.written = enc.len();
    }

    /// Close the region: zero-fill to the next multiple of `w`.
    fn end_bytepad(&mut self) {
        let w = self.xof.rate();
        let rem = self.written % w;
        if rem != 0 {
            let zeros = [0u8; MAX_RATE];
            self.absorb(&zeros[..w - rem]);
        }
    }

    /// SP 800-185 `encode_string(S)` = `left_encode(len(S) in BITS) || S`.
    fn absorb_encoded_string(&mut self, s: &[u8]) {
        let mut b = [0u8; 9];
        let bits = (s.len() as u64).wrapping_mul(8);
        let enc = left_encode(bits, &mut b);
        self.absorb(enc);
        self.absorb(s);
    }

    /// The cSHAKE header: `bytepad(encode_string(N) || encode_string(S), w)`.
    fn cshake_prefix(&mut self, n: &[u8], s: &[u8]) {
        self.begin_bytepad();
        self.absorb_encoded_string(n);
        self.absorb_encoded_string(s);
        self.end_bytepad();
    }
}

// --------------------------------------------------------------------------------- cSHAKE ----

/// cSHAKE128 (SP 800-185 §3.3) — SHAKE-128 with a function name `n` and customization string `s`.
///
/// When **both** `n` and `s` are empty this is defined to be plain SHAKE-128, and that fallback is
/// required rather than cosmetic: the cSHAKE domain byte differs from SHAKE's, so without it the
/// "no customization" case would silently produce a different stream than the FIPS 202 function it
/// is supposed to equal.
///
/// `n` is reserved by NIST for function names it defines; applications should leave it empty and put
/// their own label in `s`.
pub fn cshake128(data: &[u8], n: &[u8], s: &[u8], out: &mut [u8]) {
    if n.is_empty() && s.is_empty() {
        shake128(data, out);
        return;
    }
    let mut f = Feed::new(Xof::cshake128_raw());
    f.cshake_prefix(n, s);
    f.absorb(data);
    f.xof.squeeze(out);
}

/// cSHAKE256 (SP 800-185 §3.3). See [`cshake128`]; this is the 256-bit-strength variant and the one
/// KMAC256 is built on.
pub fn cshake256(data: &[u8], n: &[u8], s: &[u8], out: &mut [u8]) {
    if n.is_empty() && s.is_empty() {
        shake256(data, out);
        return;
    }
    let mut f = Feed::new(Xof::cshake256_raw());
    f.cshake_prefix(n, s);
    f.absorb(data);
    f.xof.squeeze(out);
}

// ----------------------------------------------------------------------------------- KMAC ----

/// The shared KMAC body (SP 800-185 §4.3).
///
/// `newX = bytepad(encode_string(K), w) || X || right_encode(L)`, absorbed into cSHAKE with
/// `N = "KMAC"` and the caller's `S`. Because `N` is never empty, the cSHAKE-to-SHAKE fallback can
/// never fire for KMAC — the domain byte is always the cSHAKE one.
fn kmac_into(xof: Xof, key: &[u8], data: &[u8], custom: &[u8], l_bits: u64, out: &mut [u8]) {
    let mut f = Feed::new(xof);
    f.cshake_prefix(KMAC_NAME, custom);
    f.begin_bytepad();
    f.absorb_encoded_string(key);
    f.end_bytepad();
    f.absorb(data);
    let mut b = [0u8; 9];
    let enc = right_encode(l_bits, &mut b);
    f.absorb(enc);
    f.xof.squeeze(out);
}

/// KMAC128 (SP 800-185 §4) — 128-bit security level, output length bound into the tag.
///
/// **Prefer [`kmac256`] for new call sites.** This exists because the NIST KMAC128 vectors are 4 of
/// the 10 published proofs that this crate's encoding layer is correct; it is not the estate's floor.
pub fn kmac128(key: &[u8], data: &[u8], custom: &[u8], out: &mut [u8]) {
    let l = (out.len() as u64).wrapping_mul(8);
    kmac_into(Xof::cshake128_raw(), key, data, custom, l, out);
}

/// KMAC256 (SP 800-185 §4) — the estate's sponge-native MAC.
///
/// The requested output length is absorbed into the message as `right_encode(L)`, so asking for 32
/// bytes and asking for 64 bytes give unrelated results and neither is a prefix of the other. When a
/// genuinely prefix-consistent stream is wanted, use [`kmac256_xof`].
///
/// # ⚠ CORRECTED 2026-08-31 — that property belongs to THIS FUNCTION, not to the construction
///
/// This docstring used to continue: *"That is deliberate in the standard: **a tag cannot be
/// truncated into a shorter valid tag.**"* **The sentence is kept here because it is the kind a
/// future caller reads as permission, and it over-claims.** What is true, precisely:
///
/// * Absorbing `right_encode(L)` means two DIFFERENT values of `L` produce unrelated streams. That
///   part is the standard's, and it is why a 32-byte KMAC256 tag is not the prefix of a 64-byte one.
/// * At a FIXED `L`, the output is a sponge SQUEEZE, and a squeeze is prefix-consistent by
///   construction. Taking fewer bytes than `L` therefore hands back exactly the leading bytes of the
///   full result. **Nothing in SP 800-185 prevents that, and this crate's own
///   [`kmac256_bits`] exposes it directly**: `kmac256_bits(k, d, c, 512, &mut [0u8; 32])` IS the
///   first 32 bytes of [`kmac256_tag`].
///
/// So the un-truncatability is a property of the ENTRY POINT — `kmac256` derives `L` from
/// `out.len()` and so can never be asked for a truncation — and not of the algorithm. What the
/// standard does guarantee is the weaker and still useful statement that **the truncation is not a
/// valid KMAC tag of the shorter length**: it will not equal `kmac256` at that width, so a verifier
/// that recomputes at its own width rejects it.
///
/// `tests/grouping.rs::k5_...` drives both halves. No shipped verifier is reachable this way —
/// [`kmac256_verify`] takes `[u8; TAG_BYTES]` and `synthyrion_macalg::Mac::tag` routes through
/// [`kmac256_tag`] — so this was a docstring that over-claimed, not a live break.
pub fn kmac256(key: &[u8], data: &[u8], custom: &[u8], out: &mut [u8]) {
    let l = (out.len() as u64).wrapping_mul(8);
    kmac_into(Xof::cshake256_raw(), key, data, custom, l, out);
}

/// KMAC128 with an explicit output length **in bits**, `l_bits`, rather than [`kmac128`]'s implicit
/// `out.len() * 8`.
///
/// SP 800-185 defines `L` (absorbed via `right_encode(L)`) as a bit count, and NIST's own ACVP KMAC
/// conformance suite exercises non-byte-multiple `L` directly — [`kmac128`] cannot reach those cases
/// because it derives `L` from a byte slice's length and can therefore never ask for one. `out` must
/// hold `l_bits.div_ceil(8)` bytes; when `l_bits` is not a multiple of 8, the low-order
/// `8 - l_bits % 8` bits of the last byte carry sponge output that lies outside the requested `L`
/// bits and is not part of the specified result — ACVP's own published answers report that byte with
/// those bits zeroed, and a caller comparing against them must mask the same way.
pub fn kmac128_bits(key: &[u8], data: &[u8], custom: &[u8], l_bits: u64, out: &mut [u8]) {
    kmac_into(Xof::cshake128_raw(), key, data, custom, l_bits, out);
}

/// KMAC256 with an explicit output length **in bits** — see [`kmac128_bits`].
///
/// ⚠ **This is the entry point that can be asked for a truncation, and it is the reason
/// [`kmac256`]'s "a tag cannot be truncated" sentence had to be corrected.** `out` shorter than
/// `l_bits.div_ceil(8)` yields exactly the leading bytes of the full `L`-bit result, because the
/// squeeze is a stream. That is the ACVP coverage this function exists for and not a defect — but a
/// caller producing a tag for storage or comparison must use [`kmac256`] or [`kmac256_tag`], which
/// derive `L` from the buffer and therefore cannot be asked the question.
pub fn kmac256_bits(key: &[u8], data: &[u8], custom: &[u8], l_bits: u64, out: &mut [u8]) {
    kmac_into(Xof::cshake256_raw(), key, data, custom, l_bits, out);
}

/// KMACXOF128 (SP 800-185 §4.3.1) — KMAC128 with `right_encode(0)`, an arbitrary-length stream.
pub fn kmac128_xof(key: &[u8], data: &[u8], custom: &[u8], out: &mut [u8]) {
    kmac_into(Xof::cshake128_raw(), key, data, custom, 0, out);
}

/// KMACXOF256 (SP 800-185 §4.3.1) — KMAC256 with `right_encode(0)`.
///
/// Unlike [`kmac256`], the output does not depend on the requested length, so this is the right
/// choice for **key derivation**, where a caller may want a different number of bytes from the same
/// inputs without the result changing underneath a store that already bound to it.
pub fn kmac256_xof(key: &[u8], data: &[u8], custom: &[u8], out: &mut [u8]) {
    kmac_into(Xof::cshake256_raw(), key, data, custom, 0, out);
}

/// KMAC256 with the crate's default [`TAG_BYTES`] (64-byte / 512-bit) tag.
pub fn kmac256_tag(key: &[u8], data: &[u8], custom: &[u8]) -> [u8; TAG_BYTES] {
    let mut out = [0u8; TAG_BYTES];
    kmac256(key, data, custom, &mut out);
    out
}

/// Verify a [`kmac256_tag`] tag in **constant time**.
///
/// The tag is a fixed-size array rather than a slice on purpose. A slice-taking verifier has to
/// decide what to do about a wrong-length tag, and every such branch is either an early exit that
/// leaks length or a silent `false` that hides a caller bug. With `[u8; TAG_BYTES]` the question
/// cannot be asked: the comparison is [`synthyrion_crypto::ct_eq`], which folds every byte before deciding
/// and never returns early on the first difference.
///
/// The recomputed tag is zeroized before returning — it is key-dependent material.
pub fn kmac256_verify(key: &[u8], data: &[u8], custom: &[u8], tag: &[u8; TAG_BYTES]) -> bool {
    let mut expect = kmac256_tag(key, data, custom);
    let ok = ct_eq(&expect, tag);
    zeroize(&mut expect);
    ok
}

#[cfg(test)]
mod tests;

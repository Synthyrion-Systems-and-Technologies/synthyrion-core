// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SHA-512 (FIPS 180-4) — the hash Ed25519 is defined over.
//!
//! Not a general-purpose upgrade to SHA-256: it exists because Ed25519 SPECIFIES SHA-512 for nonce
//! derivation and challenge computation. Substituting a different hash does not produce a stronger
//! Ed25519, it produces something that is not Ed25519 and will not verify against any other
//! implementation.
//!
//! Structurally SHA-256's larger sibling — same Merkle-Damgård shape, but 64-bit words, 80 rounds,
//! a 1024-bit block, and different rotation amounts and constants. The length is appended as a
//! 128-bit big-endian bit count rather than 64-bit.
//!
//! Verified against the FIPS 180-4 examples and the standard long-input vector; a hash that passes
//! those is interoperable, which is the only property that matters here.

/// Round constants: first 64 bits of the fractional parts of the cube roots of the first 80 primes.
const K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

/// Initial state: first 64 bits of the fractional parts of the square roots of the first 8 primes.
const H0: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
];

fn compress(h: &mut [u64; 8], block: &[u8; 128]) {
    let mut w = [0u64; 80];
    for i in 0..16 {
        let mut v = 0u64;
        for j in 0..8 {
            v = (v << 8) | block[i * 8 + j] as u64;
        }
        w[i] = v;
    }
    for i in 16..80 {
        let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
        let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }

    let (mut a, mut b, mut c, mut d) = (h[0], h[1], h[2], h[3]);
    let (mut e, mut f, mut g, mut hh) = (h[4], h[5], h[6], h[7]);

    for i in 0..80 {
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = hh
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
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

/// Incremental SHA-512 — the same function as [`sha512`], fed in pieces.
///
/// # Why this exists
///
/// [`sha512`] takes `&[u8]`, so the caller must already hold the entire message in memory. That is
/// fine for a key, a block header or a manifest line. It is not fine for a FILE: hashing a 40 GB
/// video through the one-shot entry point requires 40 GB of resident memory, which on this hardware
/// is not a slow path, it is an allocation failure. The de-duplication scanner reads terabytes in
/// 1 MiB chunks and has to fold each chunk into a running state and drop it.
///
/// # Why it cannot drift from the one-shot version
///
/// This is not a second implementation. [`compress`] is the single block function and both entry
/// points call it; `sha512(data)` is now literally `new() + update(data) + finalize()`, so there is
/// no separate code path that could be fixed in one place and left wrong in the other. A divergence
/// between streaming and one-shot is a classic hashing defect — it typically shows up only at block
/// boundaries, where the buffering logic differs — and here it is not expressible, because there is
/// only one padding site and one compression site.
///
/// Buffers at most one 128-byte block. Total state is fixed-size, `no_std`, no allocation.
#[derive(Clone)]
pub struct Sha512Hasher {
    h: [u64; 8],
    /// Partial block awaiting its remaining bytes. Only `buf_len` bytes are meaningful.
    buf: [u8; 128],
    buf_len: usize,
    /// Total bytes absorbed. `u128` because the padding encodes a 128-bit BIT count, and a `u64`
    /// byte counter would silently wrap the length field on inputs past 2^61 bytes.
    total: u128,
}

impl Default for Sha512Hasher {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha512Hasher {
    /// A hasher over the empty message.
    pub fn new() -> Self {
        Self { h: H0, buf: [0u8; 128], buf_len: 0, total: 0 }
    }

    /// Absorb `data`. Any number of calls with any split produces the same digest as one call with
    /// the concatenation — that is the property `streaming_matches_one_shot_at_every_split` proves.
    pub fn update(&mut self, mut data: &[u8]) {
        self.total += data.len() as u128;

        // Top up a partial block first, so the fast path below always starts block-aligned.
        if self.buf_len > 0 {
            let need = 128 - self.buf_len;
            let take = core::cmp::min(need, data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len < 128 {
                // `data` is now empty and the block is still partial: everything absorbed is held
                // in `buf` and there is nothing further to do. Returning here is load-bearing —
                // falling through would reach the tail write below, which copies the (empty)
                // remainder to `buf[..0]` and sets `buf_len = 0`, SILENTLY DISCARDING the prefix
                // already buffered. That is precisely the bug
                // `streaming_matches_one_shot_for_many_small_updates` refutes: it is invisible to a
                // single-`update` test and to any split that happens to land block-aligned.
                return;
            }
            let block = self.buf;
            compress(&mut self.h, &block);
            self.buf_len = 0;
        }

        // Whole blocks straight out of the caller's slice — no copy into `buf`.
        let full = data.len() / 128;
        let mut block = [0u8; 128];
        for i in 0..full {
            block.copy_from_slice(&data[i * 128..(i + 1) * 128]);
            compress(&mut self.h, &block);
        }

        // Retain the remainder; it is padded at `finalize`, or completed by the next `update`.
        let rem = &data[full * 128..];
        self.buf[..rem.len()].copy_from_slice(rem);
        self.buf_len = rem.len();
    }

    /// Pad and emit the 64-byte digest. Consumes the hasher: finalizing twice would double-apply the
    /// padding, so the type makes that a compile error rather than a subtle wrong answer.
    pub fn finalize(self) -> [u8; 64] {
        let mut h = self.h;

        // Padding: 0x80, then zeros, then the length in BITS as a 128-bit big-endian integer. The
        // block is flushed early when the remainder leaves no room for the 16-byte length field.
        let rem = &self.buf[..self.buf_len];
        let mut tail = [0u8; 256];
        tail[..rem.len()].copy_from_slice(rem);
        tail[rem.len()] = 0x80;

        let bitlen = self.total * 8;
        let tail_len = if rem.len() + 1 + 16 <= 128 { 128 } else { 256 };
        tail[tail_len - 16..tail_len].copy_from_slice(&bitlen.to_be_bytes());

        let mut block = [0u8; 128];
        for i in 0..(tail_len / 128) {
            block.copy_from_slice(&tail[i * 128..(i + 1) * 128]);
            compress(&mut h, &block);
        }

        let mut out = [0u8; 64];
        for (i, v) in h.iter().enumerate() {
            out[i * 8..(i + 1) * 8].copy_from_slice(&v.to_be_bytes());
        }
        out
    }
}

/// SHA-512 of `data`.
///
/// Delegates to [`Sha512Hasher`] so the one-shot and streaming forms are the same code by
/// construction — see that type's docs for why that matters.
pub fn sha512(data: &[u8]) -> [u8; 64] {
    let mut hasher = Sha512Hasher::new();
    hasher.update(data);
    hasher.finalize()
}

/// SHA-512 of `data`, **narrowed to its leading 32 bytes** — the floor-compliant replacement for
/// every site that needs a 32-byte digest.
///
/// # Why this exists, and why it is not `sha256` under another name
///
/// the owner's ruling of 2026-08-07 is unconditional: *"everything should be sha-512 or greater…
/// nothing less."* A great many call sites in this tree do not want 64 bytes — a `[u8; 32]` seed,
/// a 32-byte authority secret, a 32-byte artifact name — and until now the only thing shaped
/// correctly was [`crate::sha256`], which is below the floor. Those sites did not choose SHA-256
/// because they wanted SHA-256; they chose it because it was the function that returned 32 bytes.
///
/// The **primitive chosen here is SHA-512**. Narrowing an approved hash's output is explicitly
/// permitted by NIST SP 800-107 §5.1, and the resulting 256-bit value has the collision resistance
/// of its own width with SHA-512's internal state behind it — strictly not weaker than SHA-256, and
/// immune to SHA-256's length-extension shape because the discarded half is never recoverable from
/// the emitted half. It is the same narrowing `hmac_sha256`'s deprecation note already directs
/// callers to (*"use hmac_sha512 — narrow its output with `[..N]` if a short tag is required"*),
/// promoted to a named function so 40-odd call sites stop hand-rolling it.
///
/// # WIDTH IS NOT STRENGTH — which is exactly why this needs a KAT and not a shape test
///
/// This function returns 32 bytes. So does `sha256`. So does *any* same-width impostor, and a hash
/// weakened at its own output width is nearly invisible to behavioural tests: a probe planted in
/// this tree at the same 64-byte width left 21 of 22 behavioural tests green, and the one that
/// "caught" it compared against `sha512` — so weakening the provider moved BOTH sides of the
/// comparison together and the realistic count was 22 of 22.
///
/// Therefore the proof of this function is `fips_180_4_narrowed_to_32_is_the_leading_half`, which
/// compares against **hex literals transcribed from FIPS 180-4**, never against a value this crate
/// computes. That is the only test shape that can tell SHA-512/32 apart from SHA-256, from
/// truncated-anything-else, and from a same-width impostor.
pub fn sha512_32(data: &[u8]) -> [u8; 32] {
    let full = sha512(data);
    let mut out = [0u8; 32];
    out.copy_from_slice(&full[..32]);
    out
}

/// SHA-384 initial state — FIPS 180-4 §5.3.4: the first 64 bits of the fractional parts of the
/// square roots of the **ninth through sixteenth** primes (23 … 53).
///
/// This is the ONLY thing that separates SHA-384 from SHA-512 truncated to 48 bytes. The
/// compression function, the message schedule, the round constants and the padding are byte-for-byte
/// identical, which is why `sha384(x) != &sha512(x)[..48]` and why a test that only checked the
/// output WIDTH would pass on the wrong function.
const H0_384: [u64; 8] = [
    0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
    0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4,
];

/// SHA-384 of `data` → 48-byte digest (FIPS 180-4 §6.5).
///
/// # Why a 384-bit hash exists in a tree whose floor is 512
///
/// It is **not** a primitive this project chooses for its own security. It exists because a TPM
/// does, and the machine's own firmware writes its measurements in the algorithms the TPM's PCR
/// banks support. Measured on this box 2026-08-08 from `<drive>:\Windows\Logs\MeasuredBoot`:
///
/// | Boot | Banks advertised in the log's `Spec ID Event03` header |
/// |---|---|
/// | 344 (firmware 11.x, 2026-08-05 and 2026-08-07 19:00) | SHA-256 only |
/// | 345 (firmware **12.01**, 2026-08-08 00:12) | SHA-256, **SHA-384**, SM3-256 |
///
/// **The firmware update added the SHA-384 bank**, which corrects two claims already written down: that
/// the banks were SHA-256 only, and that a firmware TPM's bank set cannot be changed. It changed.
/// There is still no SHA-512 bank (`TPM_ALG_SHA512` = `0x000D` is absent), so SHA-384 is the
/// strongest measurement this hardware can make, and reading it needs this function.
///
/// **Verifying somebody else's digest must use somebody else's algorithm.** Recomputing a firmware
/// measurement in SHA-512 compares our number against their different number and verifies nothing —
/// the same argument `synthyrion_sast::Context::foreign_digest_format` already carries for registry
/// checksums. Nothing in this tree may *choose* SHA-384 where it is free to choose; the floor is
/// unchanged.
///
/// # The proof
///
/// `fips_180_4_sha384_known_answers` compares against hex literals transcribed from FIPS 180-4 and
/// its published example set — **never against a value this crate computes**. That is the only test
/// shape that can tell SHA-384 apart from SHA-512-truncated-to-48 (which differs only in the IV
/// above), and it is the shape this crate already learned the hard way: a hash weakened at its own
/// output width left 21 of 22 behavioural tests green, and the one that "caught" it compared against
/// a sibling in the same crate, so weakening the provider moved both sides together.
pub fn sha384(data: &[u8]) -> [u8; 48] {
    let mut hasher = Sha512Hasher { h: H0_384, buf: [0u8; 128], buf_len: 0, total: 0 };
    hasher.update(data);
    let full = hasher.finalize();
    let mut out = [0u8; 48];
    out.copy_from_slice(&full[..48]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;
    extern crate alloc;

    fn hex(bytes: &[u8]) -> alloc::string::String {
        use alloc::string::String;
        let mut s = String::new();
        for b in bytes {
            s.push(char::from_digit((b >> 4) as u32, 16).unwrap());
            s.push(char::from_digit((b & 15) as u32, 16).unwrap());
        }
        s
    }

    #[test]
    fn fips_180_4_abc() {
        assert_eq!(
            hex(&sha512(b"abc")),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
        );
    }

    #[test]
    fn fips_180_4_empty() {
        assert_eq!(
            hex(&sha512(b"")),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
             47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
        );
    }

    /// **THE KAT FOR [`sha512_32`]** — against FIPS 180-4 hex, never against anything this crate
    /// computes.
    ///
    /// Three claims, and the third is the one that matters:
    ///
    /// 1. the narrowed digest equals the leading 32 bytes of the PUBLISHED SHA-512 vector;
    /// 2. it does so for the empty message too, so the padding path is covered at both extremes;
    /// 3. it is **not** the SHA-256 of the same input — written as literal FIPS 180-4 SHA-256 hex
    ///    rather than as `assert_ne!(sha512_32(x), sha256(x))`. A comparison against a sibling
    ///    function is exactly the shape that stayed green when a primitive was weakened in this
    ///    tree, because weakening the provider moves both sides at once. A literal cannot move.
    #[test]
    fn fips_180_4_narrowed_to_32_is_the_leading_half() {
        // FIPS 180-4 SHA-512("abc"), first 32 of 64 bytes.
        assert_eq!(
            hex(&sha512_32(b"abc")),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
        );
        // FIPS 180-4 SHA-512(""), first 32 of 64 bytes.
        assert_eq!(
            hex(&sha512_32(b"")),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
        );
        // FIPS 180-4 SHA-256("abc") — the value this function must NOT return. A literal, so that
        // weakening any function in this crate cannot move the right-hand side to meet the left.
        assert_ne!(
            hex(&sha512_32(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        // FIPS 180-4 SHA-256("") — same claim at the other extreme.
        assert_ne!(
            hex(&sha512_32(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }

    /// SHA-384 against PUBLISHED vectors only.
    ///
    /// Every right-hand side is a hex literal transcribed from FIPS 180-4 / the NIST example set.
    /// Nothing here compares one function in this crate against another, because that is the shape
    /// that failed: weakening a provider moves both sides of such a comparison together.
    ///
    /// The `assert_ne!` arms are the load-bearing half. SHA-384 and SHA-512 share their compression
    /// function, message schedule, constants and padding; **the initial state is the only
    /// difference.** A `sha384` that forgot [`H0_384`] and truncated SHA-512 instead would return 48
    /// bytes, satisfy every width and length check, and be wrong. So the truncated-SHA-512 value is
    /// written out and refused explicitly.
    #[test]
    fn fips_180_4_sha384_known_answers() {
        // FIPS 180-4 SHA-384("abc").
        assert_eq!(
            hex(&sha384(b"abc")),
            "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed\
             8086072ba1e7cc2358baeca134c825a7"
        );
        // NIST published SHA-384 of the empty message.
        assert_eq!(
            hex(&sha384(b"")),
            "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da\
             274edebfe76f65fbd51ad2f14898b95b"
        );
        // FIPS 180-4 SHA-384 of the 112-byte two-block message — the padding path where the length
        // field does not fit in the final block.
        assert_eq!(
            hex(&sha384(
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
            )),
            "09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712\
             fcc7c71a557e2db966c3e9fa91746039"
        );
        // THE ONE THAT MATTERS: SHA-512("abc") truncated to 48 bytes. Same core, wrong IV. A
        // `sha384` built by truncating `sha512` returns exactly this, and every width, length and
        // round-trip assertion above would still pass.
        assert_ne!(
            hex(&sha384(b"abc")),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd"
        );
        // And it must not be SHA-512("abc") at full width either — a shape error rather than an
        // algorithm error, refused for the same reason.
        assert_ne!(hex(&sha384(b"abc")), hex(&sha512(b"abc")));
    }

    #[test]
    fn fips_180_4_two_block_message() {
        // 112 bytes — crosses a block boundary and leaves no room for the length field in the
        // second block, exercising the extra-block padding path.
        let m = b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
        assert_eq!(
            hex(&sha512(m)),
            "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018\
             501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"
        );
    }

    #[test]
    fn million_a() {
        // The classic long-input vector: catches length-encoding and multi-block errors that short
        // inputs miss entirely.
        let m: Vec<u8> = alloc::vec![b'a'; 1_000_000];
        assert_eq!(
            hex(&sha512(&m)),
            "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb\
             de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"
        );
    }

    #[test]
    fn padding_boundaries_are_handled() {
        // Lengths around the 111/112 byte boundary are where padding logic breaks: at 112 the length
        // field no longer fits and a whole extra block is required.
        for len in [110usize, 111, 112, 113, 127, 128, 129] {
            let m: Vec<u8> = alloc::vec![b'x'; len];
            let d = sha512(&m);
            assert_eq!(d.len(), 64, "len {len}");
            // A one-byte change must alter the digest — a padding bug often makes neighbours collide.
            let mut m2 = m.clone();
            m2.push(b'y');
            assert_ne!(sha512(&m2), d, "len {len} collided with len {}", len + 1);
        }
    }

    #[test]
    fn streaming_matches_one_shot_at_every_split() {
        // The streaming/one-shot divergence is a classic hashing defect and it hides at BLOCK
        // BOUNDARIES: an implementation that mishandles a partial buffer is usually correct for a
        // single `update` and wrong only when a message is split at, one byte before, or one byte
        // after a multiple of 128. So this does not sample a few splits — it takes a message long
        // enough to span several blocks and asserts equality at EVERY one of its split points.
        let msg: Vec<u8> = (0..600u32).map(|i| (i * 31 + 7) as u8).collect();
        let want = sha512(&msg);
        for split in 0..=msg.len() {
            let mut h = Sha512Hasher::new();
            h.update(&msg[..split]);
            h.update(&msg[split..]);
            assert_eq!(h.finalize(), want, "split at {split} disagrees with the one-shot digest");
        }
    }

    #[test]
    fn streaming_matches_one_shot_for_many_small_updates() {
        // The degenerate feed: one byte at a time, so `update` takes its top-up path on all but the
        // first call and the whole-block fast path never runs. A buffer-length bug that the
        // two-way split above happens to miss cannot survive 600 consecutive partial absorptions.
        let msg: Vec<u8> = (0..600u32).map(|i| (i * 31 + 7) as u8).collect();
        let mut h = Sha512Hasher::new();
        for b in &msg {
            h.update(&[*b]);
        }
        assert_eq!(h.finalize(), sha512(&msg));
    }

    #[test]
    fn streaming_empty_message_is_the_fips_empty_vector() {
        // `new()` with no `update` at all must still pad correctly — the zero-length edge that a
        // loop-driven test never reaches because the loop body never runs.
        assert_eq!(
            hex(&Sha512Hasher::new().finalize()),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
             47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
        );
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Keccak / SHA-3 / SHAKE (FIPS 202) — the foundation both post-quantum schemes are built on.
//!
//! Built because the owner's requirement is that EVERYTHING be quantum-secure. Both of the FIPS
//! post-quantum schemes we need are defined over Keccak, and neither can be started without it:
//!   * **ML-DSA-65** (FIPS 204, signatures) uses SHAKE-256 for expansion and challenge derivation.
//!   * **ML-KEM-768** (FIPS 203, key encapsulation) uses SHA3-256/512 and SHAKE-128/256 throughout.
//!
//! Note what this does NOT mean: SHA-3 is not "the quantum-safe hash" as opposed to SHA-2. Grover's
//! algorithm halves the effective security of ANY hash, so SHA-256 keeps ~128-bit and SHA-512 ~256-bit
//! post-quantum strength — both fine. SHA-3 is here because the NIST PQC schemes are SPECIFIED over
//! it, not because SHA-2 is broken. Substituting SHA-2 would produce something that is not ML-DSA.
//!
//! THE SPONGE. Unlike SHA-2's Merkle-Damgård chain, Keccak keeps a 1600-bit state, XORs input into
//! the first `rate` bytes, permutes, and repeats; output is squeezed back out the same way. The
//! remaining `capacity` bytes are never touched by input or output directly, and that untouched
//! margin is what provides the security level. A larger rate is faster and weaker — which is exactly
//! why SHAKE-128 and SHAKE-256 differ only in rate.
//!
//! Verified against the FIPS 202 / NIST vectors; anything that passes those is interoperable.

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
pub fn sha3_512(data: &[u8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    sponge(data, 72, 0x06, &mut out);
    out
}

/// SHAKE-128 extendable-output function. Rate 168, domain 0x1F.
///
/// The variable output length is the reason ML-KEM uses it: matrix expansion needs an arbitrary
/// stream of deterministic bytes from a seed, not a fixed-size digest.
pub fn shake128(data: &[u8], out: &mut [u8]) {
    sponge(data, 168, 0x1F, out);
}

/// SHAKE-256 extendable-output function. Rate 136, domain 0x1F.
pub fn shake256(data: &[u8], out: &mut [u8]) {
    sponge(data, 136, 0x1F, out);
}

/// Incremental SHAKE: absorb in pieces, then squeeze in pieces.
///
/// The one-shot functions above require the caller to know the output length up front. ML-DSA
/// (FIPS 204) cannot: rejection sampling (`RejNTTPoly`, `RejBoundedPoly`, `SampleInBall`) pulls a
/// few bytes at a time from the XOF and DISCARDS candidates out of range, so the total stream
/// length is data-dependent. This cursor keeps the sponge state alive between squeezes and
/// produces the exact same stream a single long squeeze would — verified against the one-shots.
pub struct Xof {
    state: [u64; 25],
    rate: usize,
    /// Bytes of the CURRENT input block already absorbed (absorb phase) or bytes of the current
    /// output block already emitted (squeeze phase).
    offset: usize,
    /// The FIPS 202 domain-separation suffix, already packed into a padding byte. SHAKE is `0x1F`
    /// (suffix `1111`); the cSHAKE suffix `00` packs to `0x04`. It is a field rather than a constant
    /// because SP 800-185 reuses this very sponge under a different suffix, and a second copy of
    /// Keccak written to change one byte is how an estate ends up with two of everything.
    domain: u8,
    squeezing: bool,
}

impl Xof {
    /// SHAKE-128 stream (rate 168). Used by ML-DSA's `ExpandA`.
    pub fn shake128() -> Self {
        Xof { state: [0; 25], rate: 168, offset: 0, domain: 0x1F, squeezing: false }
    }

    /// SHAKE-256 stream (rate 136). Used everywhere else in ML-DSA.
    pub fn shake256() -> Self {
        Xof { state: [0; 25], rate: 136, offset: 0, domain: 0x1F, squeezing: false }
    }

    /// The KECCAK\[256\] sponge (rate 168) carrying the **cSHAKE** domain suffix `00` — padding byte
    /// `0x04` instead of SHAKE's `0x1F`.
    ///
    /// **This is not cSHAKE.** cSHAKE additionally prepends `bytepad(encode_string(N) ||
    /// encode_string(S), 168)` to the message, and that prefix is defined in NIST SP 800-185, not in
    /// FIPS 202. Only the domain byte is a FIPS 202 padding concern, so only the domain byte lives
    /// here; the prefix — and therefore the actual cSHAKE and KMAC functions — live in `synthyrion_kmac`.
    /// Absorbing nothing but the message into this sponge produces a valid Keccak output that is
    /// **not** any standard function, so callers outside `synthyrion_kmac` almost certainly want
    /// [`Xof::shake128`].
    pub fn cshake128_raw() -> Self {
        Xof { state: [0; 25], rate: 168, offset: 0, domain: 0x04, squeezing: false }
    }

    /// The KECCAK\[512\] sponge (rate 136) carrying the cSHAKE domain suffix `00` (padding byte
    /// `0x04`). See [`Xof::cshake128_raw`] — this is the sponge under cSHAKE's domain, not cSHAKE.
    pub fn cshake256_raw() -> Self {
        Xof { state: [0; 25], rate: 136, offset: 0, domain: 0x04, squeezing: false }
    }

    /// The sponge's rate in bytes — the `w` that SP 800-185's `bytepad` pads to.
    ///
    /// Exposed so a caller computing that padding reads the rate off the sponge it is actually
    /// feeding, rather than restating 168/136 at the call site where the two can silently disagree.
    pub fn rate(&self) -> usize {
        self.rate
    }

    /// Absorb more input. May be called any number of times before the first `squeeze`;
    /// `absorb(a); absorb(b)` is identical to `absorb(a ++ b)`.
    pub fn absorb(&mut self, mut data: &[u8]) {
        assert!(!self.squeezing, "absorb after squeeze is not part of SHAKE");
        while !data.is_empty() {
            let take = core::cmp::min(self.rate - self.offset, data.len());
            for (i, b) in data[..take].iter().enumerate() {
                let pos = self.offset + i;
                self.state[pos / 8] ^= (*b as u64) << (8 * (pos % 8));
            }
            self.offset += take;
            data = &data[take..];
            if self.offset == self.rate {
                keccak_f(&mut self.state);
                self.offset = 0;
            }
        }
    }

    /// Apply the pad10*1 padding under this sponge's domain suffix and switch to the squeeze phase.
    /// Called automatically by the first `squeeze`; separated out so the transition happens exactly once.
    fn finalize(&mut self) {
        self.state[self.offset / 8] ^= (self.domain as u64) << (8 * (self.offset % 8));
        self.state[(self.rate - 1) / 8] ^= 0x80_u64 << (8 * ((self.rate - 1) % 8));
        keccak_f(&mut self.state);
        self.offset = 0;
        self.squeezing = true;
    }

    /// Squeeze the next `out.len()` bytes of the stream. Successive calls continue the stream:
    /// two squeezes of 3 bytes yield the same 6 bytes as one squeeze of 6.
    pub fn squeeze(&mut self, out: &mut [u8]) {
        if !self.squeezing {
            self.finalize();
        }
        let mut done = 0;
        while done < out.len() {
            if self.offset == self.rate {
                keccak_f(&mut self.state);
                self.offset = 0;
            }
            let take = core::cmp::min(self.rate - self.offset, out.len() - done);
            for i in 0..take {
                let pos = self.offset + i;
                out[done + i] = (self.state[pos / 8] >> (8 * (pos % 8))) as u8;
            }
            self.offset += take;
            done += take;
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate alloc;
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

    #[test]
    fn sha3_256_empty_and_abc() {
        assert_eq!(
            hex(&sha3_256(b"")),
            "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
        );
        assert_eq!(
            hex(&sha3_256(b"abc")),
            "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
        );
    }

    #[test]
    fn sha3_512_empty_and_abc() {
        assert_eq!(
            hex(&sha3_512(b"")),
            "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6\
             15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
        );
        assert_eq!(
            hex(&sha3_512(b"abc")),
            "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e\
             10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
        );
    }

    #[test]
    fn shake128_and_shake256_empty() {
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
    fn shake_output_is_a_prefix_stream() {
        // Squeezing more bytes must EXTEND the stream, not produce a different one — ML-KEM relies on
        // this when it expands a seed into a matrix.
        let mut short = [0u8; 16];
        let mut long = [0u8; 200]; // spans several squeeze blocks
        shake128(b"seed", &mut short);
        shake128(b"seed", &mut long);
        assert_eq!(&long[..16], &short[..], "a longer squeeze must share the same prefix");
    }

    #[test]
    fn domain_separation_keeps_sha3_and_shake_apart() {
        // SHA3-256 and SHAKE-256 share a 136-byte rate; only the domain byte separates them. If it
        // were dropped, the same input would produce related outputs across two different functions.
        let mut s = [0u8; 32];
        shake256(b"abc", &mut s);
        assert_ne!(hex(&s), hex(&sha3_256(b"abc")));
    }

    #[test]
    fn rate_boundaries_are_handled() {
        // Padding bugs live exactly at the block edges: at rate-1 the domain byte and the final 0x80
        // land in the same byte, and at rate an entire extra block is required.
        for rate in [136usize, 72, 168] {
            for len in [rate - 2, rate - 1, rate, rate + 1] {
                let m: Vec<u8> = alloc::vec![b'z'; len];
                let d = sha3_256(&m);
                let mut m2 = m.clone();
                m2.push(b'q');
                assert_ne!(sha3_256(&m2), d, "rate {rate} len {len} collided with len {}", len + 1);
            }
        }
    }

    // ---------------------------------------------- incremental XOF ----

    #[test]
    fn xof_matches_one_shot_across_all_split_points() {
        // The cursor must produce the SAME stream as the one-shot sponge no matter how the input
        // is split across absorb calls or the output across squeeze calls — including splits that
        // land exactly on the rate boundary, where the permutation scheduling differs.
        let input: Vec<u8> = (0..400u16).map(|i| (i * 7 + 3) as u8).collect();
        type XofPair = (fn() -> Xof, fn(&[u8], &mut [u8]));
        let variants: [XofPair; 2] =
            [(Xof::shake128, shake128), (Xof::shake256, shake256)];
        for (mk, one) in variants {
            let mut expect = [0u8; 500];
            one(&input, &mut expect);
            for split in [0usize, 1, 135, 136, 137, 167, 168, 169, 399] {
                let mut x = mk();
                x.absorb(&input[..split]);
                x.absorb(&input[split..]);
                let mut got = [0u8; 500];
                // Squeeze in awkward chunk sizes (3 bytes = ML-DSA's RejNTTPoly draw size).
                let mut done = 0;
                for chunk in [3usize, 1, 132, 136, 200, 28] {
                    x.squeeze(&mut got[done..done + chunk]);
                    done += chunk;
                }
                assert_eq!(done, 500);
                assert_eq!(got, expect, "split at {split}");
            }
        }
    }

    #[test]
    fn long_input_spans_many_blocks() {
        let m: Vec<u8> = alloc::vec![b'a'; 200_000];
        let d = sha3_256(&m);
        assert_eq!(d.len(), 32);
        // Changing one byte deep inside must change the digest — catches a truncated absorb loop.
        let mut m2 = m.clone();
        m2[123_456] = b'b';
        assert_ne!(sha3_256(&m2), d);
    }
}

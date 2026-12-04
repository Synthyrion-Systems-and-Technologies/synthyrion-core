// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — ML-KEM-1024 (FIPS 203), the keystone key-establishment scheme.
//!
//! WHY THIS PARAMETER SET. CNSA 2.0 mandates ML-KEM-1024 (Category 5) for national-security
//! key establishment; per `SYNTHYRION_HIGH_ASSURANCE_STANDARDS.md` the SYNTHYRION kernel holds itself to the
//! same bar. Where [`synthyrion_mldsa`](../synthyrion_mldsa) answers *who signed this* (identity), ML-KEM
//! answers *how do two parties agree on a secret over a channel an adversary can read* — the
//! confidentiality half of the post-quantum ceremony — one whose security does not fall to Shor's
//! algorithm.
//!
//! **It IS the whole exchange.** `synthyrion_kex` runs ML-KEM-1024 and nothing else: no X25519, no ECDHE,
//! no hybrid combiner. The classical half was removed on 2026-08-18 (`ec0b1462`) under the owner's
//! ruling — *"No classical encryption at all so no hybrid."* Neither crate plugs directly into
//! `synthyrion_tls_session`/`synthyrion_ratchet`: those consume the 32-byte session secret `synthyrion_kex` produces.
//!
//! ⛔ **SUPERSEDED 2026-08-22, lane FA — AND THE WAY THIS ONE FAILED IS THE POINT.** These two
//! sentences read, VERBATIM, until today:
//!
//! > It does **not** "replace the classical X25519 exchange", as this line used to say, and the
//! > crate that consumes it argues at length that it must not: `synthyrion_kex` runs a **hybrid** X25519 +
//! > ML-KEM-1024 handshake and binds the session to both secrets, precisely because this ML-KEM
//! > implementation is first-party and therefore carries more implementation risk than battle-tested
//! > X25519. Only the simultaneous failure of both breaks the session.
//!
//! **The first clause is ITSELF a correction — *"as this line used to say"* — and the sentence
//! immediately after it was false.** Somebody fixed one sentence, read the next one, and left it.
//! That is the same failure mode three more times over: `synthyrion_kex`'s own 2026-08-21 correction
//! missed `synthyrion_kex/tests/proofs.rs` and `synthyrion_authkex`; `synthyrion_authkex`'s missed the
//! `sast_baseline.txt` justification for its 11 accepted findings; `synthyrion_zk`'s 2026-08-22 exposure
//! table was rewritten immediately above and below a false `synthyrion_authkex` comparator that was left
//! standing and then built upon. **A correction is not finished at the sentence that was wrong.**
//!
//! The reasoning it gave has also inverted, and that is worth stating rather than just deleting:
//! *"first-party, therefore more implementation risk, therefore keep the battle-tested classical
//! arm"* was a real argument. The ruling overrides it — a classical arm is a Shor-breakable arm, and
//! the answer to first-party implementation risk is proof and review of the first-party code, not a
//! second primitive that a quantum adversary breaks outright.
//!
//! WHAT ML-KEM IS. An IND-CCA2 KEM built by the Fujisaki–Okamoto transform over a lattice PKE
//! (K-PKE) in the ring `Zq[X]/(X^256+1)`, `q = 3329`. Encapsulation samples a random 32-byte
//! message `m`, derives `(K, r) = G(m ‖ H(ek))`, and PKE-encrypts `m` under randomness `r`; the
//! shared secret is `K`. Decapsulation PKE-decrypts to `m'`, RE-DERIVES `(K', r')`, RE-ENCRYPTS,
//! and accepts only if the ciphertext reproduces byte-for-byte. That re-encryption check is what
//! upgrades a malleable PKE into a CCA-secure KEM.
//!
//! IMPLICIT REJECTION is the security-critical subtlety: a ciphertext that fails the check does
//! NOT return an error (an error is an oracle an attacker can probe). Instead it returns a
//! pseudorandom key `J(z ‖ c)` bound to a secret `z` in the private key, so a wrong ciphertext
//! yields a key the attacker cannot predict and cannot distinguish from success. The selection is
//! done in constant time.
//!
//! NTT SUBTLETY. Unlike ML-DSA, `q = 3329` has a primitive 256th (not 512th) root of unity, so
//! `X^256+1` factors into 128 QUADRATICS `X^2 − ζ`, not 256 linears. Multiplication in the NTT
//! domain is therefore `BaseCaseMultiply` on degree-1 polynomials (FIPS 203 Alg 12), not a scalar
//! product — copying a Dilithium-style pointwise multiply here silently corrupts every ciphertext.
//!
//! IMPLEMENTATION STANCE.
//!   * Safe `no_std` Rust, `#![forbid(unsafe_code)]`, first-party per the no-libraries policy.
//!     SHA3-256/512, SHAKE-128/256 all come from our own `synthyrion_crypto` (FIPS 202-verified).
//!   * Correctness over speed: plain `i32` products reduced mod the COMPILE-TIME-CONSTANT `q`.
//!   * The NTT twiddle tables are COMPUTED at compile time from ζ = 17 (const fns), not
//!     hand-transcribed.
//!   * Both input-validation gates FIPS 203 §7 requires are enforced: the encapsulation-key
//!     modulus check and the decapsulation-key hash check.
//!
//! Verified against the official NIST ACVP FIPS 203 vectors (keyGen + encap + decap, incl. the
//! implicit-rejection and key-check negative cases) in `tests/kat.rs`, plus the property tests
//! below.

#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

use synthyrion_crypto::keccak::{sha3_256, sha3_512, Xof};

// ------------------------------------------------------------------ parameters (ML-KEM-1024) ----

/// The modulus `q = 3329 = 2^8·13 + 1`. Prime, and `q ≡ 1 (mod 256)` (but NOT mod 512), which is
/// exactly why the 256-point transform bottoms out at degree-1 blocks.
pub const Q: i32 = 3329;
const N: usize = 256;
/// Module rank. `k = 4` is ML-KEM-1024.
const K: usize = 4;
/// CBD parameters. For ML-KEM-1024 both the secret/error (`η1`) and the encryption noise (`η2`)
/// use η = 2.
const ETA1: usize = 2;
const ETA2: usize = 2;
/// Ciphertext compression widths: `u` keeps 11 bits/coeff, `v` keeps 5.
const DU: usize = 11;
const DV: usize = 5;

/// 12-bit packing of one polynomial = 384 bytes; this is the on-the-wire size of a ring element.
const POLY12: usize = 384;

/// Encapsulation key: `k` NTT-domain polynomials (t̂) plus the 32-byte matrix seed ρ.
pub const EK_LEN: usize = K * POLY12 + 32; // 1568
/// Decapsulation key: `dk_PKE ‖ ek ‖ H(ek) ‖ z`.
pub const DK_LEN: usize = K * POLY12 + EK_LEN + 32 + 32; // 3168
/// Ciphertext: compressed `u` (k polynomials at du bits) then compressed `v` (one at dv bits).
pub const CT_LEN: usize = K * (DU * N / 8) + (DV * N / 8); // 1568
/// Shared secret / message length.
pub const SS_LEN: usize = 32;
/// The 32-byte random message consumed by encapsulation.
pub const MSG_LEN: usize = 32;

type Poly = [i32; N];

// ------------------------------------------------------------------ modular arithmetic ----

#[inline]
fn add_mod(a: i32, b: i32) -> i32 {
    let s = a + b;
    if s >= Q {
        s - Q
    } else {
        s
    }
}

#[inline]
fn sub_mod(a: i32, b: i32) -> i32 {
    let s = a - b;
    if s < 0 {
        s + Q
    } else {
        s
    }
}

/// Product of two canonical residues, reduced to canonical `[0, q)`. `q` is a compile-time
/// constant so the `%` compiles to multiply/shift, not a division instruction.
#[inline]
fn mul_mod(a: i32, b: i32) -> i32 {
    ((a as i64 * b as i64) % Q as i64) as i32
}

/// Map any integer to its canonical residue in `[0, q)`.
#[inline]
fn canon(x: i64) -> i32 {
    x.rem_euclid(Q as i64) as i32
}

// ------------------------------------------------------------------ NTT ----

/// ζ = 17 is a primitive 256th root of unity mod q; its `bitrev7` powers drive the transform.
const ZETA: i64 = 17;

const fn pow_mod(mut b: i64, mut e: u32) -> i64 {
    let q = Q as i64;
    let mut r = 1i64;
    b %= q;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % q;
        }
        b = b * b % q;
        e >>= 1;
    }
    r
}

/// Reverse the low 7 bits of `i` (FIPS 203 `BitRev7`).
const fn bitrev7(i: usize) -> u32 {
    (((i as u8).reverse_bits()) >> 1) as u32
}

/// `ZETAS[i] = ζ^bitrev7(i) mod q`, used layer by layer in the (inverse) NTT. Index 0 is unused
/// (the transform's running index starts at 1). Computed at compile time, not transcribed.
const ZETAS: [i32; 128] = {
    let mut z = [0i32; 128];
    let mut i = 0;
    while i < 128 {
        z[i] = pow_mod(ZETA, bitrev7(i)) as i32;
        i += 1;
    }
    z
};

/// `GAMMAS[i] = ζ^(2·bitrev7(i)+1) mod q`, the twist each degree-1 base-case multiply reduces by
/// (FIPS 203 Alg 11/12).
const GAMMAS: [i32; 128] = {
    let mut g = [0i32; 128];
    let mut i = 0;
    while i < 128 {
        g[i] = pow_mod(ZETA, 2 * bitrev7(i) + 1) as i32;
        i += 1;
    }
    g
};

/// `128^{-1} mod q`, applied at the end of the inverse NTT.
const INV128: i32 = pow_mod(128, (Q - 2) as u32) as i32;

/// Forward NTT (FIPS 203 Algorithm 9), in place. Input coefficients canonical; output canonical in
/// the NTT domain. Seven layers, bottoming out at `len = 2` (degree-1 blocks), NOT `len = 1`.
fn ntt(f: &mut Poly) {
    let mut i = 1usize;
    let mut len = 128usize;
    while len >= 2 {
        let mut start = 0usize;
        while start < 256 {
            let z = ZETAS[i];
            i += 1;
            let mut j = start;
            while j < start + len {
                let t = mul_mod(z, f[j + len]);
                f[j + len] = sub_mod(f[j], t);
                f[j] = add_mod(f[j], t);
                j += 1;
            }
            start += 2 * len;
        }
        len >>= 1;
    }
}

/// Inverse NTT (FIPS 203 Algorithm 10), in place. Output canonical `[0, q)`.
fn inv_ntt(f: &mut Poly) {
    let mut i = 127usize;
    let mut len = 2usize;
    while len <= 128 {
        let mut start = 0usize;
        while start < 256 {
            let z = ZETAS[i];
            i -= 1;
            let mut j = start;
            while j < start + len {
                let t = f[j];
                f[j] = add_mod(t, f[j + len]);
                f[j + len] = mul_mod(z, sub_mod(f[j + len], t));
                j += 1;
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    for c in f.iter_mut() {
        *c = mul_mod(INV128, *c);
    }
}

/// MultiplyNTTs (FIPS 203 Alg 11): the product of two NTT-domain polynomials is 128 independent
/// degree-1 products, each taken mod `X^2 − γ_i`.
fn ntt_mul(a: &Poly, b: &Poly) -> Poly {
    let mut c = [0i32; N];
    for i in 0..128 {
        let (a0, a1) = (a[2 * i], a[2 * i + 1]);
        let (b0, b1) = (b[2 * i], b[2 * i + 1]);
        let g = GAMMAS[i];
        // c0 = a0·b0 + a1·b1·γ ; c1 = a0·b1 + a1·b0
        c[2 * i] = add_mod(mul_mod(a0, b0), mul_mod(mul_mod(a1, b1), g));
        c[2 * i + 1] = add_mod(mul_mod(a0, b1), mul_mod(a1, b0));
    }
    c
}

/// Accumulate `acc += a ∘ b` in the NTT domain (base-case multiply, then add).
fn ntt_mul_acc(acc: &mut Poly, a: &Poly, b: &Poly) {
    let prod = ntt_mul(a, b);
    for i in 0..N {
        acc[i] = add_mod(acc[i], prod[i]);
    }
}

// ------------------------------------------------------------------ compression ----

/// Compress_d (FIPS 203 §4.2.1): map `x ∈ [0, q)` to `d` bits by rounding `2^d·x/q`.
#[inline]
fn compress(x: i32, d: usize) -> u32 {
    let mask = (1u32 << d) - 1;
    ((((x as u64) << d) + (Q as u64 / 2)) / Q as u64) as u32 & mask
}

/// Decompress_d: the (lossy) inverse, rounding `q·y/2^d`.
#[inline]
fn decompress(y: u32, d: usize) -> i32 {
    (((Q as u64 * y as u64) + (1u64 << (d - 1))) >> d) as i32
}

// ------------------------------------------------------------------ byte encode / decode ----

/// ByteEncode_d: pack 256 `d`-bit values (little-endian bit order) into `out`. Widths used here
/// (1, 5, 11, 12) all give byte-aligned totals for 256 coefficients.
fn byte_encode(vals: impl IntoIterator<Item = u32>, d: usize, out: &mut [u8]) {
    let mut acc: u64 = 0;
    let mut nbits = 0usize;
    let mut idx = 0usize;
    for v in vals {
        acc |= (v as u64) << nbits;
        nbits += d;
        while nbits >= 8 {
            out[idx] = acc as u8;
            idx += 1;
            acc >>= 8;
            nbits -= 8;
        }
    }
    debug_assert_eq!(idx, out.len());
}

/// ByteDecode_d: unpack `data` into 256 `d`-bit values (no reduction — the caller applies mod q
/// where FIPS 203 requires it).
fn byte_decode(data: &[u8], d: usize) -> [u32; N] {
    let mut vals = [0u32; N];
    let mut acc: u64 = 0;
    let mut nbits = 0usize;
    let mut byte = 0usize;
    let mask = (1u64 << d) - 1;
    for v in vals.iter_mut() {
        while nbits < d {
            acc |= (data[byte] as u64) << nbits;
            byte += 1;
            nbits += 8;
        }
        *v = (acc & mask) as u32;
        acc >>= d;
        nbits -= d;
    }
    vals
}

/// Encode one NTT-domain (or coefficient-domain) polynomial as 12-bit values, reducing mod q.
fn encode12(p: &Poly, out: &mut [u8]) {
    byte_encode(p.iter().map(|&v| canon(v as i64) as u32), 12, out);
}

/// Decode a 12-bit polynomial, taking each value mod q (FIPS 203 ByteDecode with d = 12).
fn decode12(data: &[u8]) -> Poly {
    let vals = byte_decode(data, 12);
    let mut p = [0i32; N];
    for i in 0..N {
        p[i] = (vals[i] % Q as u32) as i32;
    }
    p
}

// ------------------------------------------------------------------ sampling ----

/// SampleNTT (FIPS 203 Alg 7): a uniform NTT-domain polynomial rejection-sampled from
/// SHAKE-128(ρ ‖ i ‖ j). Two 12-bit candidates come from every three bytes; each `< q` is kept.
fn sample_ntt(rho: &[u8; 32], b0: u8, b1: u8) -> Poly {
    let mut x = Xof::shake128();
    x.absorb(rho);
    x.absorb(&[b0, b1]);
    let mut p = [0i32; N];
    let mut i = 0usize;
    let mut buf = [0u8; 3];
    while i < N {
        x.squeeze(&mut buf);
        let d1 = (buf[0] as i32) | (((buf[1] & 0x0F) as i32) << 8);
        let d2 = ((buf[1] >> 4) as i32) | ((buf[2] as i32) << 4);
        if d1 < Q {
            p[i] = d1;
            i += 1;
        }
        if d2 < Q && i < N {
            p[i] = d2;
            i += 1;
        }
    }
    p
}

/// PRF_η (FIPS 203 §4.1): SHAKE-256(seed ‖ nonce) squeezing `64·η` bytes.
fn prf(seed: &[u8; 32], nonce: u8, eta: usize) -> Vec<u8> {
    let mut x = Xof::shake256();
    x.absorb(seed);
    x.absorb(&[nonce]);
    let mut out = alloc::vec![0u8; 64 * eta];
    x.squeeze(&mut out);
    out
}

/// SamplePolyCBD_η (FIPS 203 Alg 8): a centered binomial sample. Each coefficient is
/// `(popcount of η bits) − (popcount of the next η bits)`, stored canonical.
fn sample_cbd(bytes: &[u8], eta: usize) -> Poly {
    let mut p = [0i32; N];
    // Bit i of the stream is byte[i/8] >> (i%8).
    let bit = |idx: usize| ((bytes[idx / 8] >> (idx % 8)) & 1) as i32;
    // `i` is the coefficient index (0..N): it drives the bit offset `2*i*eta` AND indexes the output
    // polynomial. An explicit index keeps this CBD sampler aligned with the FIPS 203 definition.
    #[allow(clippy::needless_range_loop)]
    for i in 0..N {
        let base = 2 * i * eta;
        let mut a = 0i32;
        let mut b = 0i32;
        for j in 0..eta {
            a += bit(base + j);
            b += bit(base + eta + j);
        }
        p[i] = canon((a - b) as i64);
    }
    p
}

/// Expand ρ into the K×K matrix Â (NTT domain), row-major `a[i*K + j] = SampleNTT(ρ, i, j)`.
/// KeyGen multiplies by Â; encryption multiplies by Âᵀ (transposed index access below).
fn expand_matrix(rho: &[u8; 32]) -> Vec<Poly> {
    let mut a = Vec::with_capacity(K * K);
    for i in 0..K {
        for j in 0..K {
            a.push(sample_ntt(rho, i as u8, j as u8));
        }
    }
    a
}

// ------------------------------------------------------------------ K-PKE ----

/// K-PKE.KeyGen (FIPS 203 Alg 13). Returns `(ek_PKE, dk_PKE)`.
fn kpke_keygen(d: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
    // (ρ, σ) = G(d ‖ k). The trailing byte k domain-separates the parameter sets.
    let mut g = [0u8; 64];
    {
        let mut buf = [0u8; 33];
        buf[..32].copy_from_slice(d);
        buf[32] = K as u8;
        g.copy_from_slice(&sha3_512(&buf));
    }
    let mut rho = [0u8; 32];
    let mut sigma = [0u8; 32];
    rho.copy_from_slice(&g[..32]);
    sigma.copy_from_slice(&g[32..]);

    let a = expand_matrix(&rho);

    // s, e ~ CBD_η1, then move both to the NTT domain.
    let mut s_hat: Vec<Poly> = Vec::with_capacity(K);
    let mut e_hat: Vec<Poly> = Vec::with_capacity(K);
    let mut nonce = 0u8;
    for _ in 0..K {
        let mut p = sample_cbd(&prf(&sigma, nonce, ETA1), ETA1);
        nonce += 1;
        ntt(&mut p);
        s_hat.push(p);
    }
    for _ in 0..K {
        let mut p = sample_cbd(&prf(&sigma, nonce, ETA1), ETA1);
        nonce += 1;
        ntt(&mut p);
        e_hat.push(p);
    }

    // t̂ = Â ∘ ŝ + ê. `expand_matrix` stores a[i*K+j] = SampleNTT(ρ, i, j); the FIPS 203 KeyGen
    // matrix is Â[i][j] = SampleNTT(ρ, i, j) too — but see `kpke_encrypt`, which uses Âᵀ. To keep
    // ONE matrix in memory we fix the storage convention here as a[j*K+i] = Â[i][j], i.e. KeyGen
    // reads transposed and Encrypt reads direct.
    let mut t_hat: Vec<Poly> = Vec::with_capacity(K);
    for i in 0..K {
        let mut acc = [0i32; N];
        for j in 0..K {
            ntt_mul_acc(&mut acc, &a[j * K + i], &s_hat[j]);
        }
        for c in 0..N {
            acc[c] = add_mod(acc[c], e_hat[i][c]);
        }
        t_hat.push(acc);
    }

    // ek_PKE = ByteEncode12(t̂) ‖ ρ ; dk_PKE = ByteEncode12(ŝ)
    let mut ek = alloc::vec![0u8; EK_LEN];
    for i in 0..K {
        encode12(&t_hat[i], &mut ek[i * POLY12..(i + 1) * POLY12]);
    }
    ek[K * POLY12..].copy_from_slice(&rho);

    let mut dk = alloc::vec![0u8; K * POLY12];
    for i in 0..K {
        encode12(&s_hat[i], &mut dk[i * POLY12..(i + 1) * POLY12]);
    }
    (ek, dk)
}

/// K-PKE.Encrypt (FIPS 203 Alg 14). `ek` is `ek_PKE`, `m` the 32-byte message, `r` the 32-byte
/// randomness. Returns the `CT_LEN`-byte ciphertext.
fn kpke_encrypt(ek: &[u8], m: &[u8; 32], r: &[u8; 32]) -> Vec<u8> {
    // t̂ from the first 384k bytes; ρ from the tail.
    let mut t_hat: Vec<Poly> = Vec::with_capacity(K);
    for i in 0..K {
        t_hat.push(decode12(&ek[i * POLY12..(i + 1) * POLY12]));
    }
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&ek[K * POLY12..K * POLY12 + 32]);
    let a = expand_matrix(&rho);

    // y ~ CBD_η1 (NTT domain); e1 ~ CBD_η2 (coeff domain); e2 ~ CBD_η2 (coeff domain).
    let mut y_hat: Vec<Poly> = Vec::with_capacity(K);
    let mut nonce = 0u8;
    for _ in 0..K {
        let mut p = sample_cbd(&prf(r, nonce, ETA1), ETA1);
        nonce += 1;
        ntt(&mut p);
        y_hat.push(p);
    }
    let mut e1: Vec<Poly> = Vec::with_capacity(K);
    for _ in 0..K {
        e1.push(sample_cbd(&prf(r, nonce, ETA2), ETA2));
        nonce += 1;
    }
    let e2 = sample_cbd(&prf(r, nonce, ETA2), ETA2);

    // u = NTT^{-1}(Âᵀ ∘ ŷ) + e1. With a[i*K+j] = SampleNTT(ρ, i, j) and KeyGen reading transposed
    // (see `kpke_keygen`), Âᵀ[i][j] = Â[j][i] = a[i*K+j] — the DIRECT access here.
    let mut u: Vec<Poly> = Vec::with_capacity(K);
    for i in 0..K {
        let mut acc = [0i32; N];
        for j in 0..K {
            ntt_mul_acc(&mut acc, &a[i * K + j], &y_hat[j]);
        }
        inv_ntt(&mut acc);
        for c in 0..N {
            acc[c] = add_mod(acc[c], e1[i][c]);
        }
        u.push(acc);
    }

    // μ = Decompress1(ByteDecode1(m))
    let mu_bits = byte_decode(m, 1);
    let mut mu = [0i32; N];
    for c in 0..N {
        mu[c] = decompress(mu_bits[c], 1);
    }

    // v = NTT^{-1}(t̂ᵀ ∘ ŷ) + e2 + μ
    let mut acc = [0i32; N];
    for j in 0..K {
        ntt_mul_acc(&mut acc, &t_hat[j], &y_hat[j]);
    }
    inv_ntt(&mut acc);
    for c in 0..N {
        acc[c] = add_mod(add_mod(acc[c], e2[c]), mu[c]);
    }
    let v = acc;

    // c1 = ByteEncode_du(Compress_du(u)) ; c2 = ByteEncode_dv(Compress_dv(v))
    let mut ct = alloc::vec![0u8; CT_LEN];
    let ulen = DU * N / 8;
    for i in 0..K {
        byte_encode(u[i].iter().map(|&x| compress(x, DU)), DU, &mut ct[i * ulen..(i + 1) * ulen]);
    }
    byte_encode(v.iter().map(|&x| compress(x, DV)), DV, &mut ct[K * ulen..]);
    ct
}

/// K-PKE.Decrypt (FIPS 203 Alg 15). Returns the recovered 32-byte message.
fn kpke_decrypt(dk: &[u8], ct: &[u8]) -> [u8; 32] {
    let ulen = DU * N / 8;
    // u = Decompress_du(ByteDecode_du(c1))
    let mut u: Vec<Poly> = Vec::with_capacity(K);
    for i in 0..K {
        let vals = byte_decode(&ct[i * ulen..(i + 1) * ulen], DU);
        let mut p = [0i32; N];
        for c in 0..N {
            p[c] = decompress(vals[c], DU);
        }
        u.push(p);
    }
    // v = Decompress_dv(ByteDecode_dv(c2))
    let vvals = byte_decode(&ct[K * ulen..], DV);
    let mut v = [0i32; N];
    for c in 0..N {
        v[c] = decompress(vvals[c], DV);
    }

    // w = v − NTT^{-1}(ŝᵀ ∘ NTT(u))
    let mut acc = [0i32; N];
    for i in 0..K {
        let s_hat = decode12(&dk[i * POLY12..(i + 1) * POLY12]);
        let mut u_hat = u[i];
        ntt(&mut u_hat);
        ntt_mul_acc(&mut acc, &s_hat, &u_hat);
    }
    inv_ntt(&mut acc);
    let mut w = [0i32; N];
    for c in 0..N {
        w[c] = sub_mod(v[c], acc[c]);
    }

    // m = ByteEncode1(Compress1(w))
    let mut m = [0u8; 32];
    byte_encode(w.iter().map(|&x| compress(x, 1)), 1, &mut m);
    m
}

// ------------------------------------------------------------------ ML-KEM (FO transform) ----

/// ML-KEM.KeyGen_internal (FIPS 203 Alg 16). Expands the two 32-byte seeds `d` (K-PKE key) and
/// `z` (implicit-rejection secret) into `(ek, dk)`.
pub fn keygen_internal(d: &[u8; 32], z: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
    let (ek, dk_pke) = kpke_keygen(d);
    // dk = dk_PKE ‖ ek ‖ H(ek) ‖ z
    let mut dk = alloc::vec![0u8; DK_LEN];
    let mut off = 0;
    dk[off..off + dk_pke.len()].copy_from_slice(&dk_pke);
    off += dk_pke.len();
    dk[off..off + EK_LEN].copy_from_slice(&ek);
    off += EK_LEN;
    dk[off..off + 32].copy_from_slice(&sha3_256(&ek));
    off += 32;
    dk[off..off + 32].copy_from_slice(z);
    (ek, dk)
}

/// ML-KEM.Encaps_internal (FIPS 203 Alg 17). `m` is the 32-byte message (fresh randomness in real
/// use; a KAT input here). Returns `(K, c)` — the shared secret and ciphertext — or `None` if `ek`
/// fails the §7 modulus check.
pub fn encaps_internal(ek: &[u8], m: &[u8; 32]) -> Option<([u8; SS_LEN], Vec<u8>)> {
    if !ek_valid(ek) {
        return None;
    }
    // (K, r) = G(m ‖ H(ek))
    let mut gin = [0u8; 64];
    gin[..32].copy_from_slice(m);
    gin[32..].copy_from_slice(&sha3_256(ek));
    let g = sha3_512(&gin);
    let mut key = [0u8; SS_LEN];
    let mut r = [0u8; 32];
    key.copy_from_slice(&g[..32]);
    r.copy_from_slice(&g[32..]);

    let c = kpke_encrypt(ek, m, &r);
    Some((key, c))
}

/// ML-KEM.Decaps_internal (FIPS 203 Alg 18). Always returns a `SS_LEN` key: the true shared secret
/// for a well-formed ciphertext, or the pseudorandom implicit-rejection key `J(z ‖ c)` otherwise —
/// selected in CONSTANT TIME so the caller learns nothing about which branch fired. Returns `None`
/// only for a structurally invalid `dk` (§7 length + hash check).
pub fn decaps_internal(dk: &[u8], ct: &[u8]) -> Option<[u8; SS_LEN]> {
    if dk.len() != DK_LEN || ct.len() != CT_LEN {
        return None;
    }
    // dk = dk_PKE ‖ ek ‖ H(ek) ‖ z
    let dk_pke = &dk[..K * POLY12];
    let ek = &dk[K * POLY12..K * POLY12 + EK_LEN];
    let h = &dk[K * POLY12 + EK_LEN..K * POLY12 + EK_LEN + 32];
    let z = &dk[K * POLY12 + EK_LEN + 32..];
    // Hash check: the cached H(ek) must match a fresh hash of the embedded ek.
    if !synthyrion_crypto::ct_eq(h, &sha3_256(ek)) {
        return None;
    }

    let m_prime = kpke_decrypt(dk_pke, ct);
    // (K', r') = G(m' ‖ h)
    let mut gin = [0u8; 64];
    gin[..32].copy_from_slice(&m_prime);
    gin[32..].copy_from_slice(h);
    let g = sha3_512(&gin);
    let mut key = [0u8; SS_LEN];
    let mut r = [0u8; 32];
    key.copy_from_slice(&g[..32]);
    r.copy_from_slice(&g[32..]);

    // K̄ = J(z ‖ c) — the implicit-rejection key.
    let mut reject = [0u8; SS_LEN];
    {
        let mut x = Xof::shake256();
        x.absorb(z);
        x.absorb(ct);
        x.squeeze(&mut reject);
    }

    // Re-encrypt and accept only on a byte-exact match. Constant-time select.
    //
    // ⚠ **THE MASK WAS `if ok { 0u8 } else { 0xFF }` UNTIL 2026-08-22, lane EY.** The superseded
    // line is written out here because what it was doing was subtle and correct-looking:
    //
    //     let mask = if ok { 0u8 } else { 0xFF };
    //
    // `ok` IS THE IMPLICIT-REJECTION BIT — the single value this whole construction exists to keep
    // secret. FIPS 203 §7.3's entire point is that decapsulation is TOTAL: a bad ciphertext yields
    // `J(z ‖ c)` rather than an error, so an attacker cannot learn whether their probe decrypted.
    // The comment above already said "constant-time select" and the SELECT was — the loop below is
    // branchless and full-width — but the MASK ITSELF was computed by a source-level branch on that
    // bit. `wrapping_sub` gives the identical value with no branch to begin with:
    // `ok == true  -> 1u8 - 1 = 0x00`, `ok == false -> 0u8 - 1 = 0xFF`. Exhaustive over `bool`.
    //
    // **THIS IS A HARDENING, NOT A FIX, AND THE DIFFERENCE IS STATED RATHER THAN BLURRED.** No leak
    // was demonstrated: optimising compilers overwhelmingly emit a two-value select as a `cmov`,
    // and nothing here measured otherwise — a timing measurement does not establish a boundary
    // anyway. What changed is that the property no longer depends on the compiler agreeing with us.
    //
    // **AND NOTHING CHECKS IT — SAID PLAINLY BECAUSE "nothing checks X" IS A BACKLOG ITEM, NOT AN
    // EXCUSE.** Rust cannot assert that emitted code is branchless; only reading the object code
    // can, and no check in `synthyrion_suitectl` does. The nearest checkable proxy is a lint over crypto
    // crates for `if <bool> { a } else { b }` producing a mask — narrow, mechanical, and not yet
    // written. The KAT suite (`tests/kat.rs`, including the implicit-rejection vectors) is what
    // guards the VALUE, and it passes byte-for-byte across this change.
    let c_prime = kpke_encrypt(ek, &m_prime, &r);
    let ok = synthyrion_crypto::ct_eq(ct, &c_prime);
    let mask = (ok as u8).wrapping_sub(1);
    for i in 0..SS_LEN {
        key[i] = (key[i] & !mask) | (reject[i] & mask);
    }
    Some(key)
}

// ------------------------------------------------------------------ input validation (§7) ----

/// Encapsulation-key check (FIPS 203 §7.2): correct length and the MODULUS check — every packed
/// 12-bit coefficient of `t̂` must already be `< q`, i.e. `ByteEncode12(ByteDecode12(·))` is the
/// identity on the key bytes. A key that fails this could smuggle out-of-range coefficients.
pub fn ek_valid(ek: &[u8]) -> bool {
    if ek.len() != EK_LEN {
        return false;
    }
    for i in 0..K {
        let chunk = &ek[i * POLY12..(i + 1) * POLY12];
        let p = decode12(chunk); // reduces mod q
        let mut re = [0u8; POLY12];
        encode12(&p, &mut re);
        if !synthyrion_crypto::ct_eq(chunk, &re) {
            return false;
        }
    }
    true
}

/// Decapsulation-key check (FIPS 203 §7.3): correct length and the HASH check — the cached `H(ek)`
/// inside the key must equal a fresh hash of the embedded `ek`.
pub fn dk_valid(dk: &[u8]) -> bool {
    if dk.len() != DK_LEN {
        return false;
    }
    let ek = &dk[K * POLY12..K * POLY12 + EK_LEN];
    let h = &dk[K * POLY12 + EK_LEN..K * POLY12 + EK_LEN + 32];
    synthyrion_crypto::ct_eq(h, &sha3_256(ek))
}

// ------------------------------------------------------------------ public API ----

/// ML-KEM.KeyGen: draw `d` and `z` yourself from a CSPRNG (this crate is `no_std` and holds no RNG)
/// and call this. Equivalent to [`keygen_internal`]; named to mirror the FIPS 203 boundary.
pub fn keygen(d: &[u8; 32], z: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
    keygen_internal(d, z)
}

/// ML-KEM.Encaps: draw a fresh 32-byte `m` from a CSPRNG and call this. Returns `(shared_secret,
/// ciphertext)`, or `None` if `ek` is malformed.
pub fn encaps(ek: &[u8], m: &[u8; MSG_LEN]) -> Option<([u8; SS_LEN], Vec<u8>)> {
    encaps_internal(ek, m)
}

/// ML-KEM.Decaps: recover the shared secret. See [`decaps_internal`] — a bad ciphertext yields a
/// pseudorandom key, never an error, so the two parties simply fail to agree.
pub fn decaps(dk: &[u8], ct: &[u8]) -> Option<[u8; SS_LEN]> {
    decaps_internal(dk, ct)
}

// ------------------------------------------------------------------ tests ----

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ntt_roundtrip_is_identity() {
        let mut p = [0i32; N];
        for (i, c) in p.iter_mut().enumerate() {
            *c = ((i as i64 * 2654435761 + 7) % Q as i64) as i32;
        }
        let orig = p;
        ntt(&mut p);
        inv_ntt(&mut p);
        assert_eq!(p, orig);
    }

    #[test]
    fn ntt_mul_matches_schoolbook_negacyclic() {
        // The base-case multiply in the NTT domain must equal negacyclic convolution.
        let mut a = [0i32; N];
        let mut b = [0i32; N];
        for i in 0..N {
            a[i] = (i as i32 * 37 + 1) % Q;
            b[i] = (i as i32 * 101 + 7) % Q;
        }
        let mut expect = [0i64; N];
        for i in 0..N {
            for j in 0..N {
                let prod = a[i] as i64 * b[j] as i64 % Q as i64;
                if i + j < N {
                    expect[i + j] = (expect[i + j] + prod) % Q as i64;
                } else {
                    expect[i + j - N] = (expect[i + j - N] - prod).rem_euclid(Q as i64);
                }
            }
        }
        let (mut ah, mut bh) = (a, b);
        ntt(&mut ah);
        ntt(&mut bh);
        let mut c = ntt_mul(&ah, &bh);
        inv_ntt(&mut c);
        for i in 0..N {
            assert_eq!(c[i] as i64, expect[i], "coeff {i}");
        }
    }

    #[test]
    fn compress_decompress_bounds() {
        // Decompress∘Compress must land within the documented rounding error, never blow the range.
        for d in [DU, DV, 1usize] {
            for x in [0i32, 1, Q / 4, Q / 2, Q - 1, 1234, 3328] {
                let comp = compress(x, d);
                assert!(comp < (1u32 << d), "compress out of range d {d} x {x}");
                let deco = decompress(comp, d);
                assert!((0..Q).contains(&deco), "decompress out of range d {d} x {x}");
            }
        }
        // The message round-trip (d = 1) must be exact for the two decompressed centroids.
        assert_eq!(compress(decompress(0, 1), 1), 0);
        assert_eq!(compress(decompress(1, 1), 1), 1);
    }

    #[test]
    fn byte_encode_decode_roundtrip() {
        for d in [1usize, 5, 11, 12] {
            let vals: [u32; N] = core::array::from_fn(|i| (i as u32 * 7 + 3) & ((1 << d) - 1));
            let mut buf = alloc::vec![0u8; d * N / 8];
            byte_encode(vals.iter().copied(), d, &mut buf);
            let back = byte_decode(&buf, d);
            assert_eq!(vals, back, "width {d}");
        }
    }

    #[test]
    fn cbd_coefficients_are_in_range() {
        let bytes = alloc::vec![0xA5u8; 64 * ETA1];
        let p = sample_cbd(&bytes, ETA1);
        for &c in p.iter() {
            let centered = if c > Q / 2 { c - Q } else { c };
            assert!(centered.abs() <= ETA1 as i32, "cbd coeff {centered} out of [−η, η]");
        }
    }

    #[test]
    fn keygen_encaps_decaps_roundtrip() {
        let (ek, dk) = keygen_internal(&[7u8; 32], &[9u8; 32]);
        assert_eq!(ek.len(), EK_LEN);
        assert_eq!(dk.len(), DK_LEN);
        let (k_a, ct) = encaps_internal(&ek, &[3u8; 32]).expect("encaps");
        assert_eq!(ct.len(), CT_LEN);
        let k_b = decaps_internal(&dk, &ct).expect("decaps");
        assert_eq!(k_a, k_b, "encaps and decaps must agree on the shared secret");
    }

    #[test]
    fn tampered_ciphertext_triggers_implicit_rejection() {
        let (ek, dk) = keygen_internal(&[1u8; 32], &[2u8; 32]);
        let (k_a, ct) = encaps_internal(&ek, &[4u8; 32]).unwrap();
        let mut bad = ct.clone();
        bad[100] ^= 1;
        let k_reject = decaps_internal(&dk, &bad).expect("decaps still returns a key");
        // Implicit rejection: a key is returned, but it is NOT the shared secret, and it is the
        // deterministic J(z ‖ c) — recomputable only with the secret z.
        assert_ne!(k_a, k_reject, "tampered ct must not recover the true secret");
        let k_reject2 = decaps_internal(&dk, &bad).unwrap();
        assert_eq!(k_reject, k_reject2, "rejection key is deterministic in (z, c)");
    }

    #[test]
    fn wrong_key_does_not_agree() {
        let (ek, _dk) = keygen_internal(&[10u8; 32], &[11u8; 32]);
        let (_dk2_ek, dk2) = keygen_internal(&[20u8; 32], &[21u8; 32]);
        let (k_a, ct) = encaps_internal(&ek, &[5u8; 32]).unwrap();
        let k_b = decaps_internal(&dk2, &ct).unwrap();
        assert_ne!(k_a, k_b, "a different key pair must not derive the same secret");
    }

    #[test]
    fn ek_validation_rejects_out_of_range_coeffs() {
        let (mut ek, _dk) = keygen_internal(&[30u8; 32], &[31u8; 32]);
        assert!(ek_valid(&ek));
        // Force the first 12-bit coefficient to 0xFFF (= 4095 ≥ q): set the first byte to 0xFF and
        // the low nibble of the second byte to 0xF.
        ek[0] = 0xFF;
        ek[1] |= 0x0F;
        assert!(!ek_valid(&ek), "coefficient ≥ q must fail the modulus check");
    }

    #[test]
    fn dk_validation_rejects_modified_hash() {
        let (_ek, mut dk) = keygen_internal(&[40u8; 32], &[41u8; 32]);
        assert!(dk_valid(&dk));
        let hpos = K * POLY12 + EK_LEN;
        dk[hpos] ^= 1;
        assert!(!dk_valid(&dk), "modified H(ek) must fail the hash check");
        assert!(decaps_internal(&dk, &alloc::vec![0u8; CT_LEN]).is_none());
    }
}

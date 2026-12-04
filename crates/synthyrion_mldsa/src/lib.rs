// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — ML-DSA-87 (FIPS 204), the keystone signature scheme.
//!
//! WHY THIS PARAMETER SET. CNSA 2.0 mandates ML-DSA-87 (Category 5) for national-security
//! systems; per `SYNTHYRION_HIGH_ASSURANCE_STANDARDS.md` the SYNTHYRION kernel holds itself to the same bar.
//! This one primitive unblocks kernel module authentication, real user credentials, and the real
//! verifier behind `synthyrion_authn::SignatureVerifier` — everything that until now used documented
//! stand-ins.
//!
//! WHAT ML-DSA IS. A lattice signature over the ring `Zq[X]/(X^256+1)`, `q = 8380417`. The
//! private key is a pair of SMALL-coefficient vectors `(s1, s2)`; the public key is a seed for a
//! random matrix `A` plus (the top bits of) `t = A·s1 + s2`. A signature proves knowledge of the
//! small vectors via Fiat-Shamir: commit to `w = A·y`, derive challenge `c` from a hash, reveal
//! `z = y + c·s1`. REJECTION SAMPLING is the heart of security: any `z` that would leak the
//! distribution of `s1` is thrown away and the loop retried, so published signatures are
//! statistically independent of the secret.
//!
//! IMPLEMENTATION STANCE.
//!   * Safe `no_std` Rust, `#![forbid(unsafe_code)]`, first-party per the no-libraries policy.
//!     Keccak comes from our own `synthyrion_crypto` (FIPS 202-verified).
//!   * Correctness over speed: plain `i64` products reduced mod a COMPILE-TIME-CONSTANT `q`.
//!     The compiler strength-reduces `% 8380417` to multiply/shift — no variable-time `div`
//!     instruction touches secret data.
//!   * The NTT twiddle table is COMPUTED at compile time from ζ = 1753 (a const fn), not
//!     hand-transcribed — a 256-entry table typed by hand is 256 chances for a silent typo.
//!   * Every byte-level format check FIPS 204 requires is enforced, including the hint-encoding
//!     canonicity rules (Algorithm 21) that stop signature malleability.
//!
//! Verified against the official NIST ACVP FIPS 204 vectors (keyGen + sigGen + sigVer) in
//! `tests/kat.rs`, plus roundtrip/tamper/property tests below.

#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

use synthyrion_crypto::keccak::Xof;

// ------------------------------------------------------------------ parameters (ML-DSA-87) ----

/// The modulus `q = 2^23 − 2^13 + 1`. Prime, and `q ≡ 1 (mod 512)`, which is what makes the
/// 256-point negacyclic NTT possible.
pub const Q: i32 = 8_380_417;
const N: usize = 256;
/// Bits dropped from `t` by Power2Round; `t0` (the low part) stays in the SECRET key.
const D: u32 = 13;
/// Hamming weight of the challenge polynomial `c` (±1 coefficients).
const TAU: usize = 60;
/// Collision strength of the commitment hash `c̃` in bits; `c̃` is λ/4 = 64 bytes.
const LAMBDA: usize = 256;
const GAMMA1: i32 = 1 << 19;
const GAMMA2: i32 = (Q - 1) / 32; // 261_888
/// Matrix dimensions: A is K×L.
const K: usize = 8;
const L: usize = 7;
/// Secret-coefficient bound: s1, s2 coefficients lie in [−η, η].
const ETA: i32 = 2;
const BETA: i32 = (TAU as i32) * ETA; // 120
/// Maximum total number of 1-bits across all K hint polynomials.
const OMEGA: usize = 75;
const CTILDE: usize = LAMBDA / 4; // 64 bytes

pub const PK_LEN: usize = 32 + K * 320; // 2592
pub const SK_LEN: usize = 32 + 32 + 64 + (K + L) * 96 + K * 416; // 4896
pub const SIG_LEN: usize = CTILDE + L * 640 + OMEGA + K; // 4627

// ------------------------------------------------------------------ loop caps (VAULT-CAP-1) ----
//
// FIPS 204 has four loops that iterate an indeterminate number of times. Appendix C ("Loop Bounds") says implementations SHOULD NOT bound them, but may; and that a bound
// "shall not [be] lower than those presented in Table 3", which "yield a probability of approximately 2^-256 (or less) of being reached in a correct implementation". When a bound IS
// reached "the algorithm shall destroy all intermediate results. If a return value or exception is produced, it shall be the same for any execution in which the maximum number
// of iterations or output bytes is exceeded" (Alg 7 footnote 10: "return a constant that represents an error and no other output"). Here that constant is `None`, for every cap.
//
// WHY BOUND AT ALL: `operate()` (the `VaultOp` syscall) runs this signer in kernel context, so an unbounded loop there is an unbounded kernel entry. The bounds are the standard's own
// minima, no lower (a bound below Table 3 is a compliance bug: the old `512` for Sign_internal was one) and no higher than needed.
/// ML-DSA.Sign_internal: rejection-sampling attempts (Table 3: 814; the loop's expected count is 3.85 for category 5, so 814 is about 2^-352 for ML-DSA-87 itself).
pub const SIGN_MAX_ITERS: usize = 814;
/// RejNTTPoly: `G.Squeeze` calls of three bytes each (Table 3: 298 iterations, 894 XOF bytes).
pub const REJ_NTT_MAX_ITERS: usize = 298;
/// RejBoundedPoly: one-byte `H.Squeeze` calls (Table 3: 481 iterations, 481 XOF bytes).
pub const REJ_BOUNDED_MAX_ITERS: usize = 481;
/// SampleInBall: iterations of the `while` loop of ONE `for` step (Table 3: 121).
pub const SAMPLE_IN_BALL_MAX_ITERS: usize = 121;

/// The four caps as one value, so the cap-hit tests can inject low ones; production is always [`Caps::FIPS`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caps {
    pub sign: usize,
    pub rej_ntt: usize,
    pub rej_bounded: usize,
    pub ball: usize,
}

impl Caps {
    /// The FIPS 204 Appendix C Table 3 minima: the only value any production path uses.
    pub const FIPS: Caps = Caps { sign: SIGN_MAX_ITERS, rej_ntt: REJ_NTT_MAX_ITERS, rej_bounded: REJ_BOUNDED_MAX_ITERS, ball: SAMPLE_IN_BALL_MAX_ITERS };
}

type Poly = [i32; N];

// ------------------------------------------------------------------ modular arithmetic ----

#[inline]
fn add_mod(a: i32, b: i32) -> i32 {
    let s = a + b;
    if s >= Q { s - Q } else { s }
}

#[inline]
/// FIPS 204 rejection comparison: a norm REACHES a bound — `>=`, never `>`.
///
/// Every rejection in Algorithms 7 and 8 is inclusive: `||z||∞ >= γ1 − β`, `||r0||∞ >= γ2 − β`,
/// `||c·t0||∞ >= γ2` (sign), and the verifier's own `|z| >= γ1 − β`. The boundary value itself is
/// already outside the safe set — a signature whose low part sits EXACTLY at γ2 − β leaks exactly
/// as much about c·s2 as one past it, so accepting the boundary breaks the zero-knowledge argument
/// while every test still passes: the event is decided by SHAKE output inside the rejection loop,
/// no fixture can pin it through the public API, and the 2026-08-06 mutation sweep proved it —
/// `>=`->`>` at the r0 bound SURVIVED the whole suite. This predicate exists so that boundary is a
/// named, directly-tested decision instead of four inline operators nothing can reach.
fn norm_reaches(norm: i32, bound: i32) -> bool {
    norm >= bound
}

fn sub_mod(a: i32, b: i32) -> i32 {
    let s = a - b;
    if s < 0 { s + Q } else { s }
}

/// Product of two canonical residues, reduced to canonical. `q` is a compile-time constant so
/// this compiles to multiply/shift, not a division.
#[inline]
fn mul_mod(a: i32, b: i32) -> i32 {
    ((a as i64 * b as i64) % Q as i64) as i32
}

/// Map any integer to its canonical residue in `[0, q)`.
#[inline]
fn canon(x: i64) -> i32 {
    x.rem_euclid(Q as i64) as i32
}

/// Centered representative `mod± q`: the unique value in `(−q/2, q/2]` congruent to `x`.
/// Infinity norms in FIPS 204 are defined over THIS representative.
#[inline]
fn center(x: i32) -> i32 {
    if x > (Q - 1) / 2 { x - Q } else { x }
}

// ------------------------------------------------------------------ NTT ----

/// ζ = 1753 is a primitive 512th root of unity mod q; its odd powers are the roots of
/// `X^256 + 1`, which is what lets the negacyclic convolution split into 256 pointwise products.
const ZETA: i64 = 1753;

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

/// `ZETAS[i] = ζ^bitrev8(i) mod q` — computed at compile time, not transcribed.
const ZETAS: [i32; 256] = {
    let mut z = [0i32; 256];
    let mut i = 0;
    while i < 256 {
        z[i] = pow_mod(ZETA, (i as u8).reverse_bits() as u32) as i32;
        i += 1;
    }
    z
};

/// `256^{-1} mod q`, applied at the end of the inverse NTT.
const INV256: i32 = pow_mod(256, (Q - 2) as u32) as i32;

/// Forward NTT (FIPS 204 Algorithm 41), in place. Input coefficients may be any i32; output is
/// canonical `[0, q)` in the NTT domain.
fn ntt(w: &mut Poly) {
    for c in w.iter_mut() {
        *c = canon(*c as i64);
    }
    let mut m = 0usize;
    let mut len = 128usize;
    while len >= 1 {
        let mut start = 0usize;
        while start < 256 {
            m += 1;
            let z = ZETAS[m];
            let mut j = start;
            while j < start + len {
                let t = mul_mod(z, w[j + len]);
                w[j + len] = sub_mod(w[j], t);
                w[j] = add_mod(w[j], t);
                j += 1;
            }
            start += 2 * len;
        }
        len >>= 1;
    }
}

/// Inverse NTT (FIPS 204 Algorithm 42), in place. Output canonical `[0, q)`.
fn inv_ntt(w: &mut Poly) {
    let mut m = 256usize;
    let mut len = 1usize;
    while len < 256 {
        let mut start = 0usize;
        while start < 256 {
            m -= 1;
            let z = Q - ZETAS[m]; // −ζ^bitrev8(m)
            let mut j = start;
            while j < start + len {
                let t = w[j];
                w[j] = add_mod(t, w[j + len]);
                w[j + len] = mul_mod(z, sub_mod(t, w[j + len]));
                j += 1;
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    for c in w.iter_mut() {
        *c = mul_mod(INV256, *c);
    }
}

/// Pointwise multiply-accumulate in the NTT domain: `acc += a ∘ b`.
fn pointwise_acc(acc: &mut Poly, a: &Poly, b: &Poly) {
    for i in 0..N {
        acc[i] = add_mod(acc[i], mul_mod(a[i], b[i]));
    }
}

// ------------------------------------------------------------------ rounding ----

/// Power2Round (Alg 35): split canonical `r` into `r1·2^d + r0` with `r0` centered in
/// `(−2^{d−1}, 2^{d−1}]`. `r1` goes in the public key, `r0` stays secret.
#[inline]
fn power2round(r: i32) -> (i32, i32) {
    let mask = (1i32 << D) - 1;
    let mut r0 = r & mask;
    if r0 > (1 << (D - 1)) {
        r0 -= 1 << D;
    }
    ((r - r0) >> D, r0)
}

/// Decompose (Alg 36) with α = 2γ2: `r = r1·α + r0`, `r0` centered, with the single wrap case
/// at `r − r0 = q − 1` folded to `r1 = 0` so that `r1 ∈ [0, 15]`.
#[inline]
fn decompose(r: i32) -> (i32, i32) {
    let alpha = 2 * GAMMA2;
    let mut r0 = r % alpha;
    if r0 > alpha / 2 {
        r0 -= alpha;
    }
    if r - r0 == Q - 1 {
        (0, r0 - 1)
    } else {
        ((r - r0) / alpha, r0)
    }
}

/// UseHint (Alg 40): the hint says "the carry you can't see from t1 alone flipped my high part";
/// the direction of the fix is the sign of the low part.
#[inline]
fn use_hint(hint: bool, r: i32) -> i32 {
    let (r1, r0) = decompose(r);
    if !hint {
        r1
    } else if r0 > 0 {
        (r1 + 1) & 15 // m = (q−1)/(2γ2) = 16
    } else {
        (r1 + 15) & 15
    }
}

// ------------------------------------------------------------------ bit packing ----

/// Pack 256 `bits`-wide values (little-endian bit order) into `out`. All widths used here
/// (3, 4, 10, 13, 20) give byte-aligned totals for 256 coefficients.
fn pack_bits(vals: impl IntoIterator<Item = u32>, bits: usize, out: &mut [u8]) {
    let mut acc: u64 = 0;
    let mut nbits = 0usize;
    let mut idx = 0usize;
    for v in vals {
        acc |= (v as u64) << nbits;
        nbits += bits;
        while nbits >= 8 {
            out[idx] = acc as u8;
            idx += 1;
            acc >>= 8;
            nbits -= 8;
        }
    }
    debug_assert_eq!(idx, out.len());
}

/// Unpack `data` into 256 `bits`-wide values.
fn unpack_bits(data: &[u8], bits: usize) -> [u32; N] {
    let mut vals = [0u32; N];
    let mut acc: u64 = 0;
    let mut nbits = 0usize;
    let mut byte = 0usize;
    let mask = (1u64 << bits) - 1;
    for v in vals.iter_mut() {
        while nbits < bits {
            acc |= (data[byte] as u64) << nbits;
            byte += 1;
            nbits += 8;
        }
        *v = (acc & mask) as u32;
        acc >>= bits;
        nbits -= bits;
    }
    vals
}

// ------------------------------------------------------------------ hashing / expansion ----

/// H = SHAKE-256 over the concatenation of `parts`, squeezing `out.len()` bytes.
fn h(parts: &[&[u8]], out: &mut [u8]) {
    let mut x = Xof::shake256();
    for p in parts {
        x.absorb(p);
    }
    x.squeeze(out);
}

/// RejNTTPoly (Alg 30): sample a uniform NTT-domain polynomial from SHAKE-128(ρ‖s‖r).
/// Three bytes give a 23-bit candidate; candidates ≥ q are REJECTED — this is why the XOF must
/// stream rather than produce a fixed-length output.
fn rej_ntt_poly(rho: &[u8; 32], s: u8, r: u8, caps: &Caps) -> Option<Poly> {
    let mut x = Xof::shake128();
    x.absorb(rho);
    x.absorb(&[s, r]);
    let mut p = [0i32; N];
    let mut i = 0;
    let mut buf = [0u8; 3];
    let cap = if cfg!(feature = "plant_mldsa_no_rejntt_cap") { usize::MAX } else { caps.rej_ntt };
    let mut iters = 0usize;
    while i < N {
        // CAP (FIPS 204 App. C Table 3): the same constant error for every cap, and the partial polynomial is dropped with this frame.
        if iters >= cap {
            return None;
        }
        iters = iters.saturating_add(1);
        x.squeeze(&mut buf);
        let b = (buf[0] as i32) | ((buf[1] as i32) << 8) | (((buf[2] & 0x7F) as i32) << 16);
        if b < Q {
            p[i] = b;
            i += 1;
        }
    }
    Some(p)
}

/// ExpandA (Alg 32): the K×L matrix, row-major (`a[r*L + s]`), already in the NTT domain.
fn expand_a(rho: &[u8; 32], caps: &Caps) -> Option<Vec<Poly>> {
    let mut a = Vec::with_capacity(K * L);
    for r in 0..K {
        for s in 0..L {
            a.push(rej_ntt_poly(rho, s as u8, r as u8, caps)?);
        }
    }
    Some(a)
}

/// RejBoundedPoly (Alg 31) for η = 2: each nibble < 15 maps to `2 − (nibble mod 5)`, i.e. a
/// coefficient in [−2, 2]; nibble 15 is rejected. Stored canonical.
fn rej_bounded_poly(rho_prime: &[u8; 64], nonce: u16, caps: &Caps) -> Option<Poly> {
    let mut x = Xof::shake256();
    x.absorb(rho_prime);
    x.absorb(&nonce.to_le_bytes());
    let mut p = [0i32; N];
    let mut i = 0;
    let mut buf = [0u8; 1];
    let cap = if cfg!(feature = "plant_mldsa_no_rejbounded_cap") { usize::MAX } else { caps.rej_bounded };
    let mut iters = 0usize;
    while i < N {
        if iters >= cap {
            return None;
        }
        iters = iters.saturating_add(1);
        x.squeeze(&mut buf);
        for z in [buf[0] & 15, buf[0] >> 4] {
            if z < 15 && i < N {
                p[i] = canon((ETA - (z % 5) as i32) as i64);
                i += 1;
            }
        }
    }
    Some(p)
}

/// ExpandS (Alg 33): the short secret vectors s1 (length L) and s2 (length K).
fn expand_s(rho_prime: &[u8; 64], caps: &Caps) -> Option<(Vec<Poly>, Vec<Poly>)> {
    let mut s1: Vec<Poly> = Vec::with_capacity(L);
    for r in 0..L {
        s1.push(rej_bounded_poly(rho_prime, r as u16, caps)?);
    }
    let mut s2: Vec<Poly> = Vec::with_capacity(K);
    for r in 0..K {
        s2.push(rej_bounded_poly(rho_prime, (L + r) as u16, caps)?);
    }
    Some((s1, s2))
}

/// ExpandMask (Alg 34): the ephemeral y with coefficients in `(−γ1, γ1]`, 20 bits each. Every
/// 20-bit pattern is valid, so no rejection here — but a FRESH κ each signing attempt is what
/// makes retries independent.
fn expand_mask(rho2: &[u8; 64], kappa: u16) -> Vec<Poly> {
    (0..L)
        .map(|r| {
            let mut x = Xof::shake256();
            x.absorb(rho2);
            x.absorb(&(kappa.wrapping_add(r as u16)).to_le_bytes());
            let mut buf = [0u8; 640];
            x.squeeze(&mut buf);
            let vals = unpack_bits(&buf, 20);
            let mut p = [0i32; N];
            for i in 0..N {
                p[i] = canon((GAMMA1 - vals[i] as i32) as i64);
            }
            p
        })
        .collect()
}

/// SampleInBall (Alg 29): τ coefficients of ±1 placed by a Fisher–Yates shuffle driven by the
/// XOF, signs taken from the first 8 squeezed bytes.
fn sample_in_ball(c_tilde: &[u8; CTILDE], caps: &Caps) -> Option<Poly> {
    let mut x = Xof::shake256();
    x.absorb(c_tilde);
    let mut signs = [0u8; 8];
    x.squeeze(&mut signs);
    let mut c = [0i32; N];
    let mut byte = [0u8; 1];
    let cap = if cfg!(feature = "plant_mldsa_no_ball_cap") { usize::MAX } else { caps.ball };
    for i in (N - TAU)..N {
        let mut iters = 0usize;
        loop {
            if iters >= cap {
                return None;
            }
            iters = iters.saturating_add(1);
            x.squeeze(&mut byte);
            if byte[0] as usize <= i {
                break;
            }
        }
        let j = byte[0] as usize;
        let bit_idx = i - (N - TAU);
        let sign = (signs[bit_idx / 8] >> (bit_idx % 8)) & 1;
        c[i] = c[j];
        c[j] = canon(1 - 2 * sign as i64);
    }
    Some(c)
}

// ------------------------------------------------------------------ encodings ----

/// w1Encode (Alg 28): K polynomials of 4-bit high parts — the exact bytes the challenge hash
/// commits to.
fn w1_encode(w1: &[Vec<i32>]) -> [u8; K * 128] {
    let mut out = [0u8; K * 128];
    for (r, poly) in w1.iter().enumerate() {
        pack_bits(poly.iter().map(|&v| v as u32), 4, &mut out[r * 128..(r + 1) * 128]);
    }
    out
}

/// HintBitPack (Alg 20): sorted 1-bit positions per row, then a running count per row.
fn hint_pack(hints: &[[bool; N]], out: &mut [u8]) {
    let mut index = 0usize;
    for (i, row) in hints.iter().enumerate() {
        for (j, &bit) in row.iter().enumerate() {
            if bit {
                out[index] = j as u8;
                index += 1;
            }
        }
        out[OMEGA + i] = index as u8;
    }
}

/// HintBitUnpack (Alg 21) WITH the canonicity checks. Rejecting non-sorted positions, bad
/// counts, or nonzero padding is not pedantry: without it two different byte strings decode to
/// the same hint set and every signature becomes malleable.
fn hint_unpack(y: &[u8]) -> Option<Vec<[bool; N]>> {
    let mut h = alloc::vec![[false; N]; K];
    let mut index = 0usize;
    for i in 0..K {
        let yi = y[OMEGA + i] as usize;
        if yi < index || yi > OMEGA {
            return None;
        }
        let first = index;
        while index < yi {
            if index > first && y[index - 1] >= y[index] {
                return None;
            }
            h[i][y[index] as usize] = true;
            index += 1;
        }
    }
    for &b in &y[index..OMEGA] {
        if b != 0 {
            return None;
        }
    }
    Some(h)
}

// ------------------------------------------------------------------ key generation ----

/// ML-DSA.KeyGen_internal (Alg 6): expand a 32-byte seed into the full key pair.
///
/// The expansion loops are capped at FIPS 204 Appendix C Table 3 ([`Caps::FIPS`]); a cap reached (probability about 2^-256) cannot happen on any seed anyone has, but it must still end
/// somewhere. This infallible form answers it with an EMPTY pair: `sign_internal` of an empty secret key is `None` and `verify_internal` of an empty public key is `false`, so the failure
/// is closed and nothing weak is produced. Kernel-context callers use [`try_keygen_internal`], which says so.
pub fn keygen_internal(xi: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
    try_keygen_internal(xi).unwrap_or_else(|| (Vec::new(), Vec::new()))
}

/// [`keygen_internal`] with the cap-reached outcome visible: `None` is the FIPS 204 Appendix C "constant that represents an error and no other output".
pub fn try_keygen_internal(xi: &[u8; 32]) -> Option<(Vec<u8>, Vec<u8>)> {
    keygen_with_caps(xi, &Caps::FIPS)
}

/// KeyGen with injectable caps (the cap-hit tests); production passes [`Caps::FIPS`] and nothing else.
pub fn keygen_with_caps(xi: &[u8; 32], caps: &Caps) -> Option<(Vec<u8>, Vec<u8>)> {
    // Domain-separate the seed by (k, ℓ) so ML-DSA-87 keys can never collide with another
    // parameter set expanded from the same ξ.
    let mut seeds = [0u8; 128];
    h(&[xi, &[K as u8, L as u8]], &mut seeds);
    let mut rho = [0u8; 32];
    let mut rho_prime = [0u8; 64];
    let mut cap_k = [0u8; 32];
    rho.copy_from_slice(&seeds[..32]);
    rho_prime.copy_from_slice(&seeds[32..96]);
    cap_k.copy_from_slice(&seeds[96..]);

    let a = expand_a(&rho, caps)?;
    let (s1, s2) = expand_s(&rho_prime, caps)?;

    // t = NTT^{-1}(Â ∘ NTT(s1)) + s2
    let mut s1_hat = s1.clone();
    for p in s1_hat.iter_mut() {
        ntt(p);
    }
    let mut t1_polys: Vec<Poly> = Vec::with_capacity(K);
    let mut t0_polys: Vec<Poly> = Vec::with_capacity(K);
    for r in 0..K {
        let mut acc = [0i32; N];
        for s in 0..L {
            pointwise_acc(&mut acc, &a[r * L + s], &s1_hat[s]);
        }
        inv_ntt(&mut acc);
        let mut t1 = [0i32; N];
        let mut t0 = [0i32; N];
        for i in 0..N {
            let t = add_mod(acc[i], s2[r][i]);
            let (hi, lo) = power2round(t);
            t1[i] = hi;
            t0[i] = lo;
        }
        t1_polys.push(t1);
        t0_polys.push(t0);
    }

    // pkEncode (Alg 22)
    let mut pk = alloc::vec![0u8; PK_LEN];
    pk[..32].copy_from_slice(&rho);
    for r in 0..K {
        pack_bits(
            t1_polys[r].iter().map(|&v| v as u32),
            10,
            &mut pk[32 + r * 320..32 + (r + 1) * 320],
        );
    }

    // skEncode (Alg 24). tr = H(pk, 64) is cached in the sk so signing never re-hashes the pk.
    let mut tr = [0u8; 64];
    h(&[&pk], &mut tr);
    let mut sk = alloc::vec![0u8; SK_LEN];
    sk[..32].copy_from_slice(&rho);
    sk[32..64].copy_from_slice(&cap_k);
    sk[64..128].copy_from_slice(&tr);
    let mut off = 128;
    for p in s1.iter().chain(s2.iter()) {
        pack_bits(p.iter().map(|&v| (ETA - center(v)) as u32), 3, &mut sk[off..off + 96]);
        off += 96;
    }
    for p in t0_polys.iter() {
        pack_bits(
            p.iter().map(|&v| ((1i32 << (D - 1)) - v) as u32),
            13,
            &mut sk[off..off + 416],
        );
        off += 416;
    }
    Some((pk, sk))
}

// ------------------------------------------------------------------ signing ----

struct DecodedSk {
    rho: [u8; 32],
    cap_k: [u8; 32],
    tr: [u8; 64],
    s1_hat: Vec<Poly>,
    s2_hat: Vec<Poly>,
    t0_hat: Vec<Poly>,
}

/// skDecode (Alg 25). Returns None on any malformed field — the 3-bit η encoding has invalid
/// codepoints (5, 6, 7) and accepting them would sign with an out-of-distribution secret.
fn sk_decode(sk: &[u8]) -> Option<DecodedSk> {
    if sk.len() != SK_LEN {
        return None;
    }
    let mut rho = [0u8; 32];
    let mut cap_k = [0u8; 32];
    let mut tr = [0u8; 64];
    rho.copy_from_slice(&sk[..32]);
    cap_k.copy_from_slice(&sk[32..64]);
    tr.copy_from_slice(&sk[64..128]);

    let mut short = Vec::with_capacity(K + L);
    let mut off = 128;
    for _ in 0..(K + L) {
        let vals = unpack_bits(&sk[off..off + 96], 3);
        off += 96;
        let mut p = [0i32; N];
        for i in 0..N {
            if vals[i] > 2 * ETA as u32 {
                return None;
            }
            p[i] = canon((ETA - vals[i] as i32) as i64);
        }
        short.push(p);
    }
    let s2_polys = short.split_off(L);
    let s1_polys = short;

    let mut t0 = Vec::with_capacity(K);
    for _ in 0..K {
        let vals = unpack_bits(&sk[off..off + 416], 13);
        off += 416;
        let mut p = [0i32; N];
        for i in 0..N {
            p[i] = canon(((1i32 << (D - 1)) - vals[i] as i32) as i64);
        }
        t0.push(p);
    }

    let to_hat = |v: Vec<Poly>| -> Vec<Poly> {
        v.into_iter()
            .map(|mut p| {
                ntt(&mut p);
                p
            })
            .collect()
    };
    Some(DecodedSk {
        rho,
        cap_k,
        tr,
        s1_hat: to_hat(s1_polys),
        s2_hat: to_hat(s2_polys),
        t0_hat: to_hat(t0),
    })
}

/// Infinity norm over the centered representatives (FIPS 204 §2.3).
fn inf_norm(p: &Poly) -> i32 {
    p.iter().map(|&c| center(c).abs()).max().unwrap_or(0)
}

/// ML-DSA.Sign_internal (Alg 7). `msg` is the pre-framed message M′ as concatenated parts;
/// `rnd` is 32 zero bytes for the deterministic variant, fresh randomness for the hedged one.
///
/// Returns `None` only for a malformed sk or when a loop cap is reached ([`Caps::FIPS`], FIPS 204 Appendix C Table 3: 814 attempts, probability at most 2^-256; about 3.85 attempts
/// are expected). A capped run returns the one error constant and no signature, and drops every intermediate (VAULT-CAP-1).
pub fn sign_internal(sk: &[u8], msg: &[&[u8]], rnd: &[u8; 32]) -> Option<Vec<u8>> {
    sign_with_caps(sk, msg, rnd, &Caps::FIPS)
}

/// [`sign_internal`] with injectable caps (the cap-hit tests); production passes [`Caps::FIPS`] and nothing else.
pub fn sign_with_caps(sk: &[u8], msg: &[&[u8]], rnd: &[u8; 32], caps: &Caps) -> Option<Vec<u8>> {
    let d = sk_decode(sk)?;
    let a = expand_a(&d.rho, caps)?;

    let mut mu = [0u8; 64];
    {
        let mut x = Xof::shake256();
        x.absorb(&d.tr);
        for m in msg {
            x.absorb(m);
        }
        x.squeeze(&mut mu);
    }
    let mut rho2 = [0u8; 64];
    h(&[&d.cap_k, rnd, &mu], &mut rho2);

    let mut kappa: u16 = 0;
    // Expected attempts ≈ 3.85 for ML-DSA-87. The cap is the FIPS 204 Appendix C Table 3 minimum (814), so a corrupted key cannot spin the kernel forever.
    let max_attempts = if cfg!(feature = "plant_mldsa_no_sign_cap") { usize::MAX } else { caps.sign };
    for _ in 0..max_attempts {
        let y = expand_mask(&rho2, kappa);
        kappa = kappa.wrapping_add(L as u16);

        let mut y_hat = y.clone();
        for p in y_hat.iter_mut() {
            ntt(p);
        }
        // w = NTT^{-1}(Â ∘ ŷ)
        let mut w: Vec<Poly> = Vec::with_capacity(K);
        for r in 0..K {
            let mut acc = [0i32; N];
            for s in 0..L {
                pointwise_acc(&mut acc, &a[r * L + s], &y_hat[s]);
            }
            inv_ntt(&mut acc);
            w.push(acc);
        }
        let w1: Vec<Vec<i32>> = w
            .iter()
            .map(|p| p.iter().map(|&c| decompose(c).0).collect())
            .collect();

        let mut c_tilde = [0u8; CTILDE];
        h(&[&mu, &w1_encode(&w1)], &mut c_tilde);
        let mut c = sample_in_ball(&c_tilde, caps)?;
        ntt(&mut c);

        // z = y + c·s1 ; reject if it leaks (∞-norm too close to γ1).
        let mut z: Vec<Poly> = Vec::with_capacity(L);
        let mut z_ok = true;
        // `s` is the polynomial index into both s1_hat and y (FIPS 204 z = y + c·s1); an explicit
        // index keeps the correspondence to the spec auditable.
        #[allow(clippy::needless_range_loop)]
        for s in 0..L {
            let mut cs1 = [0i32; N];
            pointwise_acc(&mut cs1, &c, &d.s1_hat[s]);
            inv_ntt(&mut cs1);
            let mut zp = [0i32; N];
            for i in 0..N {
                zp[i] = add_mod(y[s][i], cs1[i]);
            }
            if norm_reaches(inf_norm(&zp), GAMMA1 - BETA) {
                z_ok = false;
                break;
            }
            z.push(zp);
        }
        if !z_ok {
            continue;
        }

        // r0 = LowBits(w − c·s2); reject if the low part could reveal c·s2.
        let mut w_cs2: Vec<Poly> = Vec::with_capacity(K);
        let mut r0_ok = true;
        // `r` indexes s2_hat and w in lockstep (r0 = LowBits(w − c·s2)); explicit index mirrors the spec.
        #[allow(clippy::needless_range_loop)]
        for r in 0..K {
            let mut cs2 = [0i32; N];
            pointwise_acc(&mut cs2, &c, &d.s2_hat[r]);
            inv_ntt(&mut cs2);
            let mut p = [0i32; N];
            let mut worst = 0i32;
            for i in 0..N {
                p[i] = sub_mod(w[r][i], cs2[i]);
                worst = worst.max(decompose(p[i]).1.abs());
            }
            if norm_reaches(worst, GAMMA2 - BETA) {
                r0_ok = false;
                break;
            }
            w_cs2.push(p);
        }
        if !r0_ok {
            continue;
        }

        // Hints: record where adding c·t0 (the part the verifier cannot compute) changes the
        // high bits of w − c·s2.
        let mut hints = alloc::vec![[false; N]; K];
        let mut hint_count = 0usize;
        let mut ct0_ok = true;
        for r in 0..K {
            let mut ct0 = [0i32; N];
            pointwise_acc(&mut ct0, &c, &d.t0_hat[r]);
            inv_ntt(&mut ct0);
            if norm_reaches(inf_norm(&ct0), GAMMA2) {
                ct0_ok = false;
                break;
            }
            for i in 0..N {
                let with = add_mod(w_cs2[r][i], ct0[i]);
                let hint = decompose(with).0 != decompose(w_cs2[r][i]).0;
                hints[r][i] = hint;
                hint_count += hint as usize;
            }
        }
        if !ct0_ok || hint_count > OMEGA {
            continue;
        }

        // sigEncode (Alg 26)
        let mut sig = alloc::vec![0u8; SIG_LEN];
        sig[..CTILDE].copy_from_slice(&c_tilde);
        for (s, zp) in z.iter().enumerate() {
            pack_bits(
                zp.iter().map(|&v| (GAMMA1 - center(v)) as u32),
                20,
                &mut sig[CTILDE + s * 640..CTILDE + (s + 1) * 640],
            );
        }
        hint_pack(&hints, &mut sig[CTILDE + L * 640..]);
        return Some(sig);
    }
    None
}

// ------------------------------------------------------------------ verification ----

/// ML-DSA.Verify_internal (Alg 8). Every parse failure and every range violation returns
/// `false` — there is exactly one way a signature verifies and many ways it does not.
pub fn verify_internal(pk: &[u8], msg: &[&[u8]], sig: &[u8]) -> bool {
    if pk.len() != PK_LEN || sig.len() != SIG_LEN {
        return false;
    }
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&pk[..32]);

    // t1·2^d, straight into the NTT domain.
    let mut t1_hat: Vec<Poly> = Vec::with_capacity(K);
    for r in 0..K {
        let vals = unpack_bits(&pk[32 + r * 320..32 + (r + 1) * 320], 10);
        let mut p = [0i32; N];
        for i in 0..N {
            p[i] = canon((vals[i] as i64) << D);
        }
        ntt(&mut p);
        t1_hat.push(p);
    }

    let mut c_tilde = [0u8; CTILDE];
    c_tilde.copy_from_slice(&sig[..CTILDE]);
    let mut z: Vec<Poly> = Vec::with_capacity(L);
    for s in 0..L {
        let vals = unpack_bits(&sig[CTILDE + s * 640..CTILDE + (s + 1) * 640], 20);
        let mut p = [0i32; N];
        for i in 0..N {
            let c = GAMMA1 - vals[i] as i32;
            if norm_reaches(c.abs(), GAMMA1 - BETA) {
                return false; // ‖z‖∞ bound — checked during decode, nothing more to do later
            }
            p[i] = canon(c as i64);
        }
        z.push(p);
    }
    let hints = match hint_unpack(&sig[CTILDE + L * 640..]) {
        Some(h) => h,
        None => return false,
    };

    let Some(a) = expand_a(&rho, &Caps::FIPS) else { return false };
    let mut tr = [0u8; 64];
    h(&[pk], &mut tr);
    let mut mu = [0u8; 64];
    {
        let mut x = Xof::shake256();
        x.absorb(&tr);
        for m in msg {
            x.absorb(m);
        }
        x.squeeze(&mut mu);
    }
    let Some(mut c) = sample_in_ball(&c_tilde, &Caps::FIPS) else { return false };
    ntt(&mut c);
    let mut z_hat = z;
    for p in z_hat.iter_mut() {
        ntt(p);
    }

    // w′ = NTT^{-1}(Â ∘ ẑ − ĉ ∘ t̂1·2^d); the hint recovers the true high bits.
    let mut w1: Vec<Vec<i32>> = Vec::with_capacity(K);
    for r in 0..K {
        let mut acc = [0i32; N];
        for s in 0..L {
            pointwise_acc(&mut acc, &a[r * L + s], &z_hat[s]);
        }
        let mut ct1 = [0i32; N];
        pointwise_acc(&mut ct1, &c, &t1_hat[r]);
        for i in 0..N {
            acc[i] = sub_mod(acc[i], ct1[i]);
        }
        inv_ntt(&mut acc);
        w1.push((0..N).map(|i| use_hint(hints[r][i], acc[i])).collect());
    }

    let mut expect = [0u8; CTILDE];
    h(&[&mu, &w1_encode(&w1)], &mut expect);
    // Not secret data — but compare in constant time anyway; it costs nothing.
    synthyrion_crypto::ct_eq(&expect, &c_tilde)
}

// ------------------------------------------------------------------ pure ML-DSA (Alg 2/3) ----

/// Pure ML-DSA.Sign: frames the message as `0x00 ‖ |ctx| ‖ ctx ‖ M` (domain-separating it from
/// the pre-hashed variant) then signs. `ctx` must be ≤ 255 bytes. Pass `rnd = &[0; 32]` for the
/// deterministic variant.
pub fn sign(sk: &[u8], msg: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> Option<Vec<u8>> {
    if ctx.len() > 255 {
        return None;
    }
    sign_internal(sk, &[&[0u8, ctx.len() as u8], ctx, msg], rnd)
}

/// Pure ML-DSA.Verify with the same framing as `sign` — the two MUST stay byte-identical or
/// valid signatures stop verifying.
pub fn verify(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
    if ctx.len() > 255 {
        return false;
    }
    verify_internal(pk, &[&[0u8, ctx.len() as u8], ctx, msg], sig)
}

// ------------------------------------------------------------------ shared ring arithmetic ----

/// The ring arithmetic of `Zq[X]/(X^256+1)` at the ML-DSA-87 parameter set, published for OTHER
/// first-party lattice constructions to build on.
///
/// # Why this module exists, and why it is only wrappers
///
/// `synthyrion_ringsig` (the post-quantum ANONYMOUS credential — a 1-of-n ring signature) is a different
/// scheme from ML-DSA, but it is the *same* ring, the *same* modulus, the *same* NTT, the *same*
/// `ExpandA`/`ExpandS`/`SampleInBall`, and the *same* Category-5 module dimensions. The alternative
/// was a second 256-point negacyclic NTT and a second 256-entry twiddle table in another crate,
/// which is [[reuse-before-rebuild]] failing in the one place a silent divergence is undetectable:
/// two NTTs that disagree in one coefficient still round-trip, still pass their own tests, and only
/// break the *other* crate's soundness.
///
/// **Every item here is a thin wrapper around the private item ML-DSA itself calls.** Nothing is
/// copied, nothing is re-derived, and this module changes no ML-DSA behaviour whatsoever — the
/// NIST ACVP FIPS 204 keyGen/sigGen/sigVer vectors in `tests/kat.rs` still bind every byte, and are
/// the check that this addition did not move anything.
///
/// ⚠ These are RAW primitives with no protocol around them. A caller that composes them wrongly
/// gets a scheme with no security argument. They are exported for first-party lattice work in this
/// tree, reviewed as a whole, and for nothing else.
pub mod lattice {
    /// A polynomial: 256 coefficients, canonical in `[0, q)` unless a doc comment says otherwise.
    pub type Poly = [i32; super::N];

    /// `q = 8380417`.
    pub const Q: i32 = super::Q;
    /// Polynomial degree.
    pub const N: usize = super::N;
    /// Rows of `A` / length of `s2` (ML-DSA-87: 8).
    pub const K: usize = super::K;
    /// Columns of `A` / length of `s1` (ML-DSA-87: 7).
    pub const L: usize = super::L;
    /// Secret-coefficient bound (2).
    pub const ETA: i32 = super::ETA;
    /// Challenge Hamming weight (60).
    pub const TAU: usize = super::TAU;
    /// Mask bound (2^19).
    pub const GAMMA1: i32 = super::GAMMA1;
    /// `TAU * ETA` = 120 — the bound on `||c·s||∞`.
    pub const BETA: i32 = super::BETA;
    /// Challenge-seed length in bytes (64 = λ/4).
    pub const CTILDE: usize = super::CTILDE;

    /// `(a + b) mod q`, both canonical.
    #[inline]
    pub fn add_mod(a: i32, b: i32) -> i32 {
        super::add_mod(a, b)
    }
    /// `(a − b) mod q`, both canonical.
    #[inline]
    pub fn sub_mod(a: i32, b: i32) -> i32 {
        super::sub_mod(a, b)
    }
    /// `(a · b) mod q`, both canonical.
    #[inline]
    pub fn mul_mod(a: i32, b: i32) -> i32 {
        super::mul_mod(a, b)
    }
    /// Any integer to its canonical residue in `[0, q)`.
    #[inline]
    pub fn canon(x: i64) -> i32 {
        super::canon(x)
    }
    /// Centred representative `mod± q`, in `(−q/2, q/2]` — the representative every infinity norm
    /// in this family is defined over.
    #[inline]
    pub fn center(x: i32) -> i32 {
        super::center(x)
    }
    /// A norm REACHES a bound: `>=`, never `>`. See [`super::norm_reaches`] for why this is a named
    /// predicate and not four inline operators.
    #[inline]
    pub fn norm_reaches(norm: i32, bound: i32) -> bool {
        super::norm_reaches(norm, bound)
    }

    /// Forward NTT (FIPS 204 Alg 41), in place.
    pub fn ntt(w: &mut Poly) {
        super::ntt(w)
    }
    /// Inverse NTT (FIPS 204 Alg 42), in place.
    pub fn inv_ntt(w: &mut Poly) {
        super::inv_ntt(w)
    }
    /// `acc += a ∘ b` in the NTT domain.
    pub fn pointwise_acc(acc: &mut Poly, a: &Poly, b: &Poly) {
        super::pointwise_acc(acc, a, b)
    }

    /// ExpandA (Alg 32): the `K×L` matrix from a 32-byte seed, row-major `a[r*L + s]`, NTT domain.
    ///
    /// `None` is the FIPS 204 Appendix C loop-cap error ([`Caps::FIPS`]): a caller must refuse, never substitute a polynomial.
    pub fn expand_a(rho: &[u8; 32]) -> Option<alloc::vec::Vec<Poly>> {
        super::expand_a(rho, &super::Caps::FIPS)
    }
    /// ExpandS (Alg 33): short `(s1, s2)` with coefficients in `[−η, η]`, canonical.
    /// `None` is the loop-cap error, as for [`expand_a`].
    pub fn expand_s(rho_prime: &[u8; 64]) -> Option<(alloc::vec::Vec<Poly>, alloc::vec::Vec<Poly>)> {
        super::expand_s(rho_prime, &super::Caps::FIPS)
    }
    /// SampleInBall (Alg 29): the ±1 challenge polynomial of Hamming weight τ from a 64-byte seed.
    /// `None` is the loop-cap error, as for [`expand_a`].
    pub fn sample_in_ball(c_tilde: &[u8; super::CTILDE]) -> Option<Poly> {
        super::sample_in_ball(c_tilde, &super::Caps::FIPS)
    }

    /// Pack 256 `bits`-wide values, little-endian bit order.
    pub fn pack_bits(vals: impl IntoIterator<Item = u32>, bits: usize, out: &mut [u8]) {
        super::pack_bits(vals, bits, out)
    }
    /// Unpack 256 `bits`-wide values.
    pub fn unpack_bits(data: &[u8], bits: usize) -> [u32; super::N] {
        super::unpack_bits(data, bits)
    }
}

// ------------------------------------------------------------------ tests ----

#[cfg(test)]
mod tests {
    use super::*;

    // ---------------------------------------------------------- NTT ----

    #[test]
    fn ntt_roundtrip_is_identity() {
        let mut p = [0i32; N];
        for (i, c) in p.iter_mut().enumerate() {
            *c = ((i as i64 * 2654435761 + 12345) % Q as i64) as i32;
        }
        let orig = p;
        ntt(&mut p);
        inv_ntt(&mut p);
        assert_eq!(p, orig);
    }

    #[test]
    fn ntt_multiplication_matches_schoolbook_negacyclic() {
        // The whole point of the NTT is that pointwise products equal negacyclic convolution.
        let mut a = [0i32; N];
        let mut b = [0i32; N];
        for i in 0..N {
            a[i] = (i as i32 * 37 + 1) % Q;
            b[i] = (i as i32 * 101 + 7) % Q;
        }
        // schoolbook: c[k] = Σ a[i]b[j] with X^256 = −1 wraparound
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
        let mut c = [0i32; N];
        pointwise_acc(&mut c, &ah, &bh);
        inv_ntt(&mut c);
        for i in 0..N {
            assert_eq!(c[i] as i64, expect[i], "coeff {i}");
        }
    }

    // ---------------------------------------------------------- rounding ----

    #[test]
    fn decompose_reconstructs_and_bounds() {
        for r in [0, 1, GAMMA2, 2 * GAMMA2, Q - 1, Q - 2, 4_190_208, 1_234_567] {
            let (r1, r0) = decompose(r);
            assert!((0..16).contains(&r1), "r1 {r1} out of range for r {r}");
            assert!(r0.abs() <= GAMMA2, "r0 {r0} out of bound for r {r}");
            assert_eq!(canon((r1 as i64) * 2 * GAMMA2 as i64 + r0 as i64), r, "reconstruct {r}");
        }
    }

    /// The rejection bounds are INCLUSIVE — `>=`, not `>` — and this is the only test in the crate
    /// that can see the difference. The 2026-08-06 mutation sweep flipped the r0 bound's `>=` to `>`
    /// and the entire suite stayed green: the boundary event (`worst == γ2 − β` exactly) is decided
    /// by SHAKE output inside the rejection loop, so no signing fixture can pin it. A signature
    /// accepted at the boundary leaks c·s2 exactly as much as one past it; FIPS 204 rejects AT the
    /// bound, and so must we. Each bound is asserted on both sides so the assertion cannot be
    /// satisfied by a constant.
    #[test]
    fn rejection_bounds_are_inclusive_at_the_boundary() {
        // the r0 bound (sign): reject when ||r0||∞ REACHES γ2 − β — the surviving mutation's site
        assert!(norm_reaches(GAMMA2 - BETA, GAMMA2 - BETA), ">= became > : the boundary r0 leaks");
        assert!(!norm_reaches(GAMMA2 - BETA - 1, GAMMA2 - BETA), "one below the bound must pass");
        // the z bound (sign) and the verifier's z bound: reject when ||z||∞ REACHES γ1 − β
        assert!(norm_reaches(GAMMA1 - BETA, GAMMA1 - BETA), ">= became > : the boundary z leaks");
        assert!(!norm_reaches(GAMMA1 - BETA - 1, GAMMA1 - BETA), "one below the bound must pass");
        // the c·t0 bound (sign): reject when ||c·t0||∞ REACHES γ2
        assert!(norm_reaches(GAMMA2, GAMMA2), ">= became > : boundary c·t0 accepted");
        assert!(!norm_reaches(GAMMA2 - 1, GAMMA2), "one below the bound must pass");
        // and past the bound rejects, so the predicate is not a frozen `true` either way
        assert!(norm_reaches(GAMMA2 - BETA + 1, GAMMA2 - BETA));
    }

    #[test]
    fn power2round_reconstructs() {
        for r in [0, 1, (1 << D) - 1, 1 << D, Q - 1, 5_000_000] {
            let (r1, r0) = power2round(r);
            assert_eq!(canon(((r1 as i64) << D) + r0 as i64), r);
            assert!(r0 > -(1 << (D - 1)) && r0 <= (1 << (D - 1)));
        }
    }

    #[test]
    fn use_hint_recovers_high_bits_of_sum() {
        // The contract hints exist for: HighBits(r+z) == UseHint(MakeHint(z,r), r) for small z.
        for r in [0, 77, GAMMA2 - 3, GAMMA2, 2 * GAMMA2 + 5, Q - 1, Q - GAMMA2] {
            for z in [-(GAMMA2 / 2), -3, 0, 3, GAMMA2 / 2] {
                let rz = canon(r as i64 + z as i64);
                let hint = decompose(rz).0 != decompose(r).0;
                assert_eq!(use_hint(hint, r), decompose(rz).0, "r {r} z {z}");
            }
        }
    }

    // ---------------------------------------------------------- hints ----

    #[test]
    fn hint_pack_roundtrip_and_canonicity() {
        let mut hints = alloc::vec![[false; N]; K];
        hints[0][3] = true;
        hints[0][200] = true;
        hints[5][0] = true;
        hints[7][255] = true;
        let mut buf = [0u8; OMEGA + K];
        hint_pack(&hints, &mut buf);
        assert_eq!(hint_unpack(&buf).unwrap(), hints);

        // Malleability probes: each mutation must be REJECTED, not silently normalized.
        let mut bad = buf;
        bad[0] = 200; // breaks sorted order (200 then 3 in row 0)
        assert!(hint_unpack(&bad).is_none(), "unsorted positions accepted");
        let mut bad = buf;
        bad[OMEGA] = 80; // count > ω
        assert!(hint_unpack(&bad).is_none(), "count over omega accepted");
        let mut bad = buf;
        bad[10] = 9; // nonzero padding past the last used slot
        assert!(hint_unpack(&bad).is_none(), "nonzero padding accepted");
    }

    // ---------------------------------------------------------- end to end ----

    #[test]
    fn sign_verify_roundtrip_and_tamper_rejection() {
        let xi = [7u8; 32];
        let (pk, sk) = keygen_internal(&xi);
        assert_eq!(pk.len(), PK_LEN);
        assert_eq!(sk.len(), SK_LEN);

        let msg = b"the synt kernel authenticates its modules";
        let sig = sign(&sk, msg, b"", &[0u8; 32]).expect("signing failed");
        assert_eq!(sig.len(), SIG_LEN);
        assert!(verify(&pk, msg, b"", &sig), "honest signature must verify");

        // Tampered message
        assert!(!verify(&pk, b"the synt kernel authenticates its modulez", b"", &sig));
        // Wrong context
        assert!(!verify(&pk, msg, b"x", &sig));
        // Every corrupted signature byte region must fail: c̃, z, hints.
        for pos in [0usize, CTILDE + 5, CTILDE + L * 640 + 2, SIG_LEN - 1] {
            let mut bad = sig.clone();
            bad[pos] ^= 1;
            assert!(!verify(&pk, msg, b"", &bad), "flip at {pos} verified");
        }
        // Wrong key
        let (pk2, _) = keygen_internal(&[8u8; 32]);
        assert!(!verify(&pk2, msg, b"", &sig));
    }

    #[test]
    fn deterministic_signing_is_deterministic_and_hedged_is_not() {
        let (pk, sk) = keygen_internal(&[3u8; 32]);
        let msg = b"determinism check";
        let s1 = sign(&sk, msg, b"", &[0u8; 32]).unwrap();
        let s2 = sign(&sk, msg, b"", &[0u8; 32]).unwrap();
        assert_eq!(s1, s2, "deterministic variant must be reproducible");
        let s3 = sign(&sk, msg, b"", &[0xAB; 32]).unwrap();
        assert_ne!(s1, s3, "different rnd must change the signature");
        assert!(verify(&pk, msg, b"", &s3), "hedged signature must still verify");
    }

    #[test]
    fn context_binds_the_signature() {
        let (pk, sk) = keygen_internal(&[5u8; 32]);
        let sig = sign(&sk, b"m", b"module-auth", &[0u8; 32]).unwrap();
        assert!(verify(&pk, b"m", b"module-auth", &sig));
        assert!(!verify(&pk, b"m", b"user-auth", &sig), "ctx must domain-separate");
        // Oversized context is refused outright.
        assert!(sign(&sk, b"m", &[0u8; 256], &[0u8; 32]).is_none());
    }
}

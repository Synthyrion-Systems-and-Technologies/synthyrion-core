// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Ed25519 digital signatures (RFC 8032) — the AUTHENTICATION primitive.
//!
//! ⚠ **RETIRED AS A SIGNATURE SCHEME 2026-09-16** (owner rulings #10/#24; floor: no classical crypto at
//! all, no hybrid; authenticity is ML-DSA-87). [`public_key`], [`sign`] and [`verify`] are now
//! `#[cfg(test)]`: they survive ONLY as RFC 8032 byte-exact oracles, because a signature that reproduces
//! the published vectors is the strongest evidence this file's curve and scalar arithmetic are right —
//! and that arithmetic is still exported as [`group`], which `synthyrion_zk` builds on (owner-accepted). No
//! build outside this crate's own tests can sign or verify an Ed25519 signature. The header below is
//! kept as history of what the module was written to be.
//!
//! X25519 agrees a secret with *somebody*; it cannot prove *who*, which is exactly a machine-in-the-
//! middle's opening (see `x25519`'s module note). Ed25519 closes it: a signature over the transcript,
//! verifiable against a public key bound to an identity, is what makes the peer on the other end of a
//! handshake the RIGHT peer rather than an interposer. `synthyrion_kex`, `synthyrion_ratchet` and `synthyrion_multipath`
//! all establish or carry material with no classical signature under them today; this is that layer.
//!
//! WHY FIRST-PARTY, AND WHY IT MUST INTEROPERATE. A signature scheme is only useful if a signature we
//! produce verifies under *every other* correct Ed25519 implementation, and vice versa. That is not
//! something we can assert — it is demonstrated by the tests reproducing byte-exact known-answer
//! vectors (deterministic Ed25519 has exactly one valid signature per key+message, so a single wrong
//! bit anywhere — curve constant, base point, scalar reduction, nonce derivation — changes the output
//! and fails the vector).
//!
//! CONSTANT TIME WHERE IT COUNTS. Signing touches two secrets: the private scalar `a`, and the per-
//! message nonce `r`. Both the point multiply (`scalar_mult`) and the scalar arithmetic
//! (`sc_muladd`/`sc_reduce`) are branch-free: a timing signal on `r` leaks nonce bits, and a single
//! recovered nonce yields the private key outright. Verification handles only public values, so its
//! comparisons may be — and are — ordinary.
#![allow(clippy::needless_range_loop)]

extern crate alloc;
// Test-only since 2026-09-16: only the signature API (now `#[cfg(test)]`) builds messages or hashes.
#[cfg(test)]
use alloc::vec::Vec;

use super::field25519::{
    fe_add, fe_invert, fe_is_negative, fe_is_zero, fe_mul, fe_neg, fe_pow22523, fe_sq, fe_sub,
    fe_eq, fe_from_bytes, fe_to_bytes, Fe, FE_ONE, FE_ZERO,
};
#[cfg(test)]
use super::sha512::sha512;

// -------------------------------------------------------------------------------------------------
// Curve constants (twisted Edwards form: -x^2 + y^2 = 1 + d x^2 y^2, a = -1)
// -------------------------------------------------------------------------------------------------

/// d = -121665/121666 mod p, little-endian.
const D_BYTES: [u8; 32] = [
    0xa3, 0x78, 0x59, 0x13, 0xca, 0x4d, 0xeb, 0x75, 0xab, 0xd8, 0x41, 0x41, 0x4d, 0x0a, 0x70, 0x00,
    0x98, 0xe8, 0x79, 0x77, 0x79, 0x40, 0xc7, 0x8c, 0x73, 0xfe, 0x6f, 0x2b, 0xee, 0x6c, 0x03, 0x52,
];

/// sqrt(-1) mod p = 2^((p-1)/4), little-endian — used to pick the correct square root in decoding.
const SQRTM1_BYTES: [u8; 32] = [
    0xb0, 0xa0, 0x0e, 0x4a, 0x27, 0x1b, 0xee, 0xc4, 0x78, 0xe4, 0x2f, 0xad, 0x06, 0x18, 0x43, 0x2f,
    0xa7, 0xd7, 0xfb, 0x3d, 0x99, 0x00, 0x4d, 0x2b, 0x0b, 0xdf, 0xc1, 0x4f, 0x80, 0x24, 0x83, 0x2b,
];

/// Base point x-coordinate (little-endian).
const BX_BYTES: [u8; 32] = [
    0x1a, 0xd5, 0x25, 0x8f, 0x60, 0x2d, 0x56, 0xc9, 0xb2, 0xa7, 0x25, 0x95, 0x60, 0xc7, 0x2c, 0x69,
    0x5c, 0xdc, 0xd6, 0xfd, 0x31, 0xe2, 0xa4, 0xc0, 0xfe, 0x53, 0x6e, 0xcd, 0xd3, 0x36, 0x69, 0x21,
];

/// Base point y-coordinate = 4/5 mod p (little-endian).
const BY_BYTES: [u8; 32] = [
    0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
];

/// The group order L = 2^252 + 27742317777372353535851937790883648493 (little-endian). A valid
/// signature's scalar S must be in [0, L); RFC 8032 requires rejecting S >= L to block malleability.
const L_BYTES: [u8; 32] = [
    0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10,
];

fn d() -> Fe {
    fe_from_bytes(&D_BYTES)
}
fn d2() -> Fe {
    let d = d();
    fe_add(&d, &d)
}
fn sqrtm1() -> Fe {
    fe_from_bytes(&SQRTM1_BYTES)
}

// -------------------------------------------------------------------------------------------------
// Group elements — extended twisted-Edwards coordinates (X, Y, Z, T), with x = X/Z, y = Y/Z, T = XY/Z
// -------------------------------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Point {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

/// The neutral element (0, 1) in extended coordinates.
const IDENTITY: Point = Point { x: FE_ZERO, y: FE_ONE, z: FE_ONE, t: FE_ZERO };

fn base_point() -> Point {
    let x = fe_from_bytes(&BX_BYTES);
    let y = fe_from_bytes(&BY_BYTES);
    Point { x, y, z: FE_ONE, t: fe_mul(&x, &y) }
}

/// Unified point addition (Hisil–Wong–Carter–Dawson "add-2008-hwcd-3", a = -1).
///
/// This formula is COMPLETE for Ed25519 (d is a non-square), meaning it returns the correct result for
/// every pair of inputs — including P + P and anything + identity — with no special cases. Using one
/// complete routine for both addition and doubling removes the branchy exceptional-case handling that
/// is a classic source of signing bugs.
fn point_add(p: &Point, q: &Point) -> Point {
    let a = fe_mul(&fe_sub(&p.y, &p.x), &fe_sub(&q.y, &q.x));
    let b = fe_mul(&fe_add(&p.y, &p.x), &fe_add(&q.y, &q.x));
    let c = fe_mul(&fe_mul(&p.t, &q.t), &d2());
    let dd = fe_mul(&fe_add(&p.z, &p.z), &q.z); // 2 * Z1 * Z2
    let e = fe_sub(&b, &a);
    let f = fe_sub(&dd, &c);
    let g = fe_add(&dd, &c);
    let h = fe_add(&b, &a);
    Point { x: fe_mul(&e, &f), y: fe_mul(&g, &h), z: fe_mul(&f, &g), t: fe_mul(&e, &h) }
}

/// Copy `q` into `p` when `mv == 1`, else leave `p` — branch-free, coordinate by coordinate.
fn point_cmov(p: &mut Point, q: &Point, mv: u64) {
    super::field25519::fe_cmov(&mut p.x, &q.x, mv);
    super::field25519::fe_cmov(&mut p.y, &q.y, mv);
    super::field25519::fe_cmov(&mut p.z, &q.z, mv);
    super::field25519::fe_cmov(&mut p.t, &q.t, mv);
}

/// Scalar multiplication [k]P, constant time in the bits of `k`.
///
/// Montgomery-style double-and-add over all 256 bits: every iteration does one doubling and one
/// addition regardless of the bit, and a branch-free conditional move selects whether the addition is
/// kept. Execution is therefore independent of the scalar, which is mandatory when `k` is a secret
/// nonce or private scalar.
fn scalar_mult(k: &[u8; 32], p: &Point) -> Point {
    let mut r = IDENTITY;
    for i in (0..256).rev() {
        r = point_add(&r, &r);
        let sum = point_add(&r, p);
        let bit = ((k[i >> 3] >> (i & 7)) & 1) as u64;
        point_cmov(&mut r, &sum, bit);
    }
    r
}

/// Compress a point to 32 bytes: y in little-endian, with the x-coordinate's sign in the top bit.
fn point_compress(p: &Point) -> [u8; 32] {
    let zinv = fe_invert(&p.z);
    let x = fe_mul(&p.x, &zinv);
    let y = fe_mul(&p.y, &zinv);
    let mut out = fe_to_bytes(&y);
    out[31] |= fe_is_negative(&x) << 7;
    out
}

/// Decompress a 32-byte encoding back to a curve point, or `None` if it is not a valid encoding.
///
/// Rejects non-canonical y (y >= p), points not on the curve, and the one illegal "x = 0 with sign
/// bit set" encoding — all required by RFC 8032 §5.1.3.
fn point_decompress(s: &[u8; 32]) -> Option<Point> {
    let y = fe_from_bytes(s); // masks bit 255 (the sign bit)
    // Canonical check: the low 255 bits must already be reduced mod p.
    let mut expected = *s;
    expected[31] &= 0x7f;
    if fe_to_bytes(&y) != expected {
        return None;
    }

    let y2 = fe_sq(&y);
    let u = fe_sub(&y2, &FE_ONE); // y^2 - 1
    let v = fe_add(&fe_mul(&d(), &y2), &FE_ONE); // d*y^2 + 1

    // x = sqrt(u/v) computed as x = (u/v)^((p+3)/8) = u * v^3 * (u * v^7)^((p-5)/8).
    let v3 = fe_mul(&fe_sq(&v), &v);
    let v7 = fe_mul(&fe_sq(&v3), &v);
    let mut x = fe_mul(&fe_pow22523(&fe_mul(&u, &v7)), &fe_mul(&u, &v3));

    // Correct the candidate: it satisfies v*x^2 == ±u. If it is -u, multiply by sqrt(-1).
    let vxx = fe_mul(&v, &fe_sq(&x));
    if !fe_eq(&vxx, &u) {
        if fe_eq(&vxx, &fe_neg(&u)) {
            x = fe_mul(&x, &sqrtm1());
        } else {
            return None; // u/v is not a square: not on the curve
        }
    }

    let sign = (s[31] >> 7) & 1;
    if fe_is_zero(&x) && sign == 1 {
        return None; // the one forbidden encoding
    }
    if fe_is_negative(&x) != sign {
        x = fe_neg(&x);
    }

    let t = fe_mul(&x, &y);
    Some(Point { x, y, z: FE_ONE, t })
}

// -------------------------------------------------------------------------------------------------
// Scalar arithmetic mod L — branch-free, 21-bit signed limbs (RFC 8032 reference reduction)
// -------------------------------------------------------------------------------------------------

// synthyrion-mediation: argued -- NOT A DECODE: a fixed-width little-endian integer load of exactly three
// bytes, part of the branch-free RFC 8032 scalar reduction. There is no cursor, no length field, no
// loop and no conditional of any kind -- three fixed indices are read and combined -- so
// attacker-chosen bytes cannot steer control flow here because there is no control flow to steer.
// Branch-freedom is the whole point of the 21-bit limb representation these feed.
fn load_3(b: &[u8]) -> i64 {
    (b[0] as i64) | ((b[1] as i64) << 8) | ((b[2] as i64) << 16)
}
// synthyrion-mediation: argued -- NOT A DECODE: the four-byte twin of load_3, same argument. A fixed-width
// little-endian integer load with no cursor, no length field, no loop and no conditional; four fixed
// indices are read and combined, so there is no control flow for attacker-chosen bytes to steer.
fn load_4(b: &[u8]) -> i64 {
    (b[0] as i64) | ((b[1] as i64) << 8) | ((b[2] as i64) << 16) | ((b[3] as i64) << 24)
}

/// The shared reduction tail: given 24 limbs (each already ~21 bits) representing a value up to ~2^504,
/// fold the high limbs down using 2^252 ≡ -(L - 2^252) (mod L) and carry into a canonical 32-byte
/// scalar in [0, L). Both `sc_reduce` and `sc_muladd` funnel through here.
fn sc_reduce_tail(mut s: [i64; 24]) -> [u8; 32] {
    // Fold limbs 23..18 into 11..5. The six constants are the 21-bit limbs of (L - 2^252).
    for k in (18..24).rev() {
        let c = s[k];
        s[k - 12] += c * 666643;
        s[k - 11] += c * 470296;
        s[k - 10] += c * 654183;
        s[k - 9] -= c * 997805;
        s[k - 8] += c * 136657;
        s[k - 7] -= c * 683901;
        s[k] = 0;
    }

    // Carry the middle range (rounded, so limbs land signed-symmetric around zero).
    for k in [6i64, 8, 10, 12, 14, 16] {
        let k = k as usize;
        let carry = (s[k] + (1 << 20)) >> 21;
        s[k + 1] += carry;
        s[k] -= carry << 21;
    }
    for k in [7i64, 9, 11, 13, 15] {
        let k = k as usize;
        let carry = (s[k] + (1 << 20)) >> 21;
        s[k + 1] += carry;
        s[k] -= carry << 21;
    }

    // Fold limbs 17..12 into 5..0.
    for k in (12..18).rev() {
        let c = s[k];
        s[k - 12] += c * 666643;
        s[k - 11] += c * 470296;
        s[k - 10] += c * 654183;
        s[k - 9] -= c * 997805;
        s[k - 8] += c * 136657;
        s[k - 7] -= c * 683901;
        s[k] = 0;
    }

    for k in [0i64, 2, 4, 6, 8, 10] {
        let k = k as usize;
        let carry = (s[k] + (1 << 20)) >> 21;
        s[k + 1] += carry;
        s[k] -= carry << 21;
    }
    for k in [1i64, 3, 5, 7, 9, 11] {
        let k = k as usize;
        let carry = (s[k] + (1 << 20)) >> 21;
        s[k + 1] += carry;
        s[k] -= carry << 21;
    }

    // One residual limb 12 may have appeared; fold and carry (unrounded now) to finish.
    fold12(&mut s);
    for k in 0..12 {
        let carry = s[k] >> 21;
        s[k + 1] += carry;
        s[k] -= carry << 21;
    }
    fold12(&mut s);
    for k in 0..11 {
        let carry = s[k] >> 21;
        s[k + 1] += carry;
        s[k] -= carry << 21;
    }

    serialize(&s)
}

/// Fold the single limb 12 down into limbs 0..5 and clear it.
fn fold12(s: &mut [i64; 24]) {
    let c = s[12];
    s[0] += c * 666643;
    s[1] += c * 470296;
    s[2] += c * 654183;
    s[3] -= c * 997805;
    s[4] += c * 136657;
    s[5] -= c * 683901;
    s[12] = 0;
}

/// Pack 12 limbs of 21 bits (little-endian) into a 32-byte scalar.
fn serialize(s: &[i64; 24]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[0] = s[0] as u8;
    out[1] = (s[0] >> 8) as u8;
    out[2] = ((s[0] >> 16) | (s[1] << 5)) as u8;
    out[3] = (s[1] >> 3) as u8;
    out[4] = (s[1] >> 11) as u8;
    out[5] = ((s[1] >> 19) | (s[2] << 2)) as u8;
    out[6] = (s[2] >> 6) as u8;
    out[7] = ((s[2] >> 14) | (s[3] << 7)) as u8;
    out[8] = (s[3] >> 1) as u8;
    out[9] = (s[3] >> 9) as u8;
    out[10] = ((s[3] >> 17) | (s[4] << 4)) as u8;
    out[11] = (s[4] >> 4) as u8;
    out[12] = (s[4] >> 12) as u8;
    out[13] = ((s[4] >> 20) | (s[5] << 1)) as u8;
    out[14] = (s[5] >> 7) as u8;
    out[15] = ((s[5] >> 15) | (s[6] << 6)) as u8;
    out[16] = (s[6] >> 2) as u8;
    out[17] = (s[6] >> 10) as u8;
    out[18] = ((s[6] >> 18) | (s[7] << 3)) as u8;
    out[19] = (s[7] >> 5) as u8;
    out[20] = (s[7] >> 13) as u8;
    out[21] = s[8] as u8;
    out[22] = (s[8] >> 8) as u8;
    out[23] = ((s[8] >> 16) | (s[9] << 5)) as u8;
    out[24] = (s[9] >> 3) as u8;
    out[25] = (s[9] >> 11) as u8;
    out[26] = ((s[9] >> 19) | (s[10] << 2)) as u8;
    out[27] = (s[10] >> 6) as u8;
    out[28] = ((s[10] >> 14) | (s[11] << 7)) as u8;
    out[29] = (s[11] >> 1) as u8;
    out[30] = (s[11] >> 9) as u8;
    out[31] = (s[11] >> 17) as u8;
    out
}

/// Reduce a 64-byte little-endian value mod L, yielding a 32-byte scalar in [0, L).
fn sc_reduce(input: &[u8; 64]) -> [u8; 32] {
    let m = 2097151i64; // 2^21 - 1
    let mut s = [0i64; 24];
    s[0] = m & load_3(&input[0..]);
    s[1] = m & (load_4(&input[2..]) >> 5);
    s[2] = m & (load_3(&input[5..]) >> 2);
    s[3] = m & (load_4(&input[7..]) >> 7);
    s[4] = m & (load_4(&input[10..]) >> 4);
    s[5] = m & (load_3(&input[13..]) >> 1);
    s[6] = m & (load_4(&input[15..]) >> 6);
    s[7] = m & (load_3(&input[18..]) >> 3);
    s[8] = m & load_3(&input[21..]);
    s[9] = m & (load_4(&input[23..]) >> 5);
    s[10] = m & (load_3(&input[26..]) >> 2);
    s[11] = m & (load_4(&input[28..]) >> 7);
    s[12] = m & (load_4(&input[31..]) >> 4);
    s[13] = m & (load_3(&input[34..]) >> 1);
    s[14] = m & (load_4(&input[36..]) >> 6);
    s[15] = m & (load_3(&input[39..]) >> 3);
    s[16] = m & load_3(&input[42..]);
    s[17] = m & (load_4(&input[44..]) >> 5);
    s[18] = m & (load_3(&input[47..]) >> 2);
    s[19] = m & (load_4(&input[49..]) >> 7);
    s[20] = m & (load_4(&input[52..]) >> 4);
    s[21] = m & (load_3(&input[55..]) >> 1);
    s[22] = m & (load_4(&input[57..]) >> 6);
    s[23] = load_4(&input[60..]) >> 3;
    sc_reduce_tail(s)
}

/// 32-byte scalar → its 12 little-endian 21-bit limbs.
fn sc_limbs(a: &[u8; 32]) -> [i64; 12] {
    let m = 2097151i64;
    [
        m & load_3(&a[0..]),
        m & (load_4(&a[2..]) >> 5),
        m & (load_3(&a[5..]) >> 2),
        m & (load_4(&a[7..]) >> 7),
        m & (load_4(&a[10..]) >> 4),
        m & (load_3(&a[13..]) >> 1),
        m & (load_4(&a[15..]) >> 6),
        m & (load_3(&a[18..]) >> 3),
        m & load_3(&a[21..]),
        m & (load_4(&a[23..]) >> 5),
        m & (load_3(&a[26..]) >> 2),
        load_4(&a[28..]) >> 7,
    ]
}

/// Compute (a*b + c) mod L, all 32-byte scalars — the signing equation S = (r + k*a) mod L is
/// `sc_muladd(k, a, r)`.
fn sc_muladd(a: &[u8; 32], b: &[u8; 32], c: &[u8; 32]) -> [u8; 32] {
    let a = sc_limbs(a);
    let b = sc_limbs(b);
    let c = sc_limbs(c);
    let mut s = [0i64; 24];

    s[0] = c[0] + a[0] * b[0];
    s[1] = c[1] + a[0] * b[1] + a[1] * b[0];
    s[2] = c[2] + a[0] * b[2] + a[1] * b[1] + a[2] * b[0];
    s[3] = c[3] + a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0];
    s[4] = c[4] + a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0];
    s[5] = c[5] + a[0] * b[5] + a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1] + a[5] * b[0];
    s[6] = c[6] + a[0] * b[6] + a[1] * b[5] + a[2] * b[4] + a[3] * b[3] + a[4] * b[2] + a[5] * b[1] + a[6] * b[0];
    s[7] = c[7] + a[0] * b[7] + a[1] * b[6] + a[2] * b[5] + a[3] * b[4] + a[4] * b[3] + a[5] * b[2] + a[6] * b[1] + a[7] * b[0];
    s[8] = c[8] + a[0] * b[8] + a[1] * b[7] + a[2] * b[6] + a[3] * b[5] + a[4] * b[4] + a[5] * b[3] + a[6] * b[2] + a[7] * b[1] + a[8] * b[0];
    s[9] = c[9] + a[0] * b[9] + a[1] * b[8] + a[2] * b[7] + a[3] * b[6] + a[4] * b[5] + a[5] * b[4] + a[6] * b[3] + a[7] * b[2] + a[8] * b[1] + a[9] * b[0];
    s[10] = c[10] + a[0] * b[10] + a[1] * b[9] + a[2] * b[8] + a[3] * b[7] + a[4] * b[6] + a[5] * b[5] + a[6] * b[4] + a[7] * b[3] + a[8] * b[2] + a[9] * b[1] + a[10] * b[0];
    s[11] = c[11] + a[0] * b[11] + a[1] * b[10] + a[2] * b[9] + a[3] * b[8] + a[4] * b[7] + a[5] * b[6] + a[6] * b[5] + a[7] * b[4] + a[8] * b[3] + a[9] * b[2] + a[10] * b[1] + a[11] * b[0];
    s[12] = a[1] * b[11] + a[2] * b[10] + a[3] * b[9] + a[4] * b[8] + a[5] * b[7] + a[6] * b[6] + a[7] * b[5] + a[8] * b[4] + a[9] * b[3] + a[10] * b[2] + a[11] * b[1];
    s[13] = a[2] * b[11] + a[3] * b[10] + a[4] * b[9] + a[5] * b[8] + a[6] * b[7] + a[7] * b[6] + a[8] * b[5] + a[9] * b[4] + a[10] * b[3] + a[11] * b[2];
    s[14] = a[3] * b[11] + a[4] * b[10] + a[5] * b[9] + a[6] * b[8] + a[7] * b[7] + a[8] * b[6] + a[9] * b[5] + a[10] * b[4] + a[11] * b[3];
    s[15] = a[4] * b[11] + a[5] * b[10] + a[6] * b[9] + a[7] * b[8] + a[8] * b[7] + a[9] * b[6] + a[10] * b[5] + a[11] * b[4];
    s[16] = a[5] * b[11] + a[6] * b[10] + a[7] * b[9] + a[8] * b[8] + a[9] * b[7] + a[10] * b[6] + a[11] * b[5];
    s[17] = a[6] * b[11] + a[7] * b[10] + a[8] * b[9] + a[9] * b[8] + a[10] * b[7] + a[11] * b[6];
    s[18] = a[7] * b[11] + a[8] * b[10] + a[9] * b[9] + a[10] * b[8] + a[11] * b[7];
    s[19] = a[8] * b[11] + a[9] * b[10] + a[10] * b[9] + a[11] * b[8];
    s[20] = a[9] * b[11] + a[10] * b[10] + a[11] * b[9];
    s[21] = a[10] * b[11] + a[11] * b[10];
    s[22] = a[11] * b[11];
    s[23] = 0;

    // Initial rounded carry across all product limbs, so they enter the fold tail at ~21 bits.
    for k in [0i64, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] {
        let k = k as usize;
        let carry = (s[k] + (1 << 20)) >> 21;
        s[k + 1] += carry;
        s[k] -= carry << 21;
    }
    for k in [1i64, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21] {
        let k = k as usize;
        let carry = (s[k] + (1 << 20)) >> 21;
        s[k + 1] += carry;
        s[k] -= carry << 21;
    }

    sc_reduce_tail(s)
}

/// Whether a 32-byte little-endian scalar is >= L (constant-ish; used only on the public S).
#[cfg(test)]
fn sc_geq_l(s: &[u8; 32]) -> bool {
    // Compare from the most significant byte down.
    for i in (0..32).rev() {
        if s[i] > L_BYTES[i] {
            return true;
        }
        if s[i] < L_BYTES[i] {
            return false;
        }
    }
    true // equal to L is also out of range
}

// -------------------------------------------------------------------------------------------------
// Public API
// -------------------------------------------------------------------------------------------------

/// The scalar and prefix an Ed25519 seed expands to (RFC 8032 §5.1.5): SHA-512(seed), with the low
/// half clamped into the private scalar and the high half kept as the deterministic-nonce prefix.
#[cfg(test)]
fn expand_seed(seed: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    let h = sha512(seed);
    let mut a = [0u8; 32];
    a.copy_from_slice(&h[0..32]);
    // Clamp: clear cofactor bits, fix the high bit position — same discipline as X25519.
    a[0] &= 248;
    a[31] &= 63;
    a[31] |= 64;
    let mut prefix = [0u8; 32];
    prefix.copy_from_slice(&h[32..64]);
    (a, prefix)
}

/// Derive the 32-byte public key (compressed [a]B) for a 32-byte seed. TEST-ONLY since 2026-09-16.
#[cfg(test)]
pub(crate) fn public_key(seed: &[u8; 32]) -> [u8; 32] {
    let (a, _) = expand_seed(seed);
    point_compress(&scalar_mult(&a, &base_point()))
}

/// Sign `message` with a 32-byte seed, producing a 64-byte signature (R ‖ S). Deterministic: the same
/// seed and message always yield the same signature, because the nonce is derived by hashing rather
/// than sampled — which also means signing never needs a random source. TEST-ONLY since 2026-09-16.
#[cfg(test)]
pub(crate) fn sign(seed: &[u8; 32], message: &[u8]) -> [u8; 64] {
    let (a, prefix) = expand_seed(seed);
    let a_pub = point_compress(&scalar_mult(&a, &base_point()));

    // r = H(prefix ‖ M) mod L; R = [r]B.
    let mut buf = Vec::with_capacity(32 + message.len());
    buf.extend_from_slice(&prefix);
    buf.extend_from_slice(message);
    let r = sc_reduce(&sha512(&buf));
    let r_point = point_compress(&scalar_mult(&r, &base_point()));

    // k = H(R ‖ A ‖ M) mod L; S = (r + k*a) mod L.
    let mut buf2 = Vec::with_capacity(64 + message.len());
    buf2.extend_from_slice(&r_point);
    buf2.extend_from_slice(&a_pub);
    buf2.extend_from_slice(message);
    let k = sc_reduce(&sha512(&buf2));
    let s = sc_muladd(&k, &a, &r);

    let mut sig = [0u8; 64];
    sig[0..32].copy_from_slice(&r_point);
    sig[32..64].copy_from_slice(&s);
    sig
}

/// Verify a 64-byte signature (R ‖ S) over `message` against a 32-byte public key. Returns `false` for
/// any malformed input rather than panicking, and rejects S >= L to prevent signature malleability.
/// TEST-ONLY since 2026-09-16.
#[cfg(test)]
pub(crate) fn verify(public: &[u8; 32], message: &[u8], signature: &[u8; 64]) -> bool {
    let mut r_bytes = [0u8; 32];
    r_bytes.copy_from_slice(&signature[0..32]);
    let mut s_bytes = [0u8; 32];
    s_bytes.copy_from_slice(&signature[32..64]);

    if sc_geq_l(&s_bytes) {
        return false;
    }
    let a_point = match point_decompress(public) {
        Some(p) => p,
        None => return false,
    };
    let r_point = match point_decompress(&r_bytes) {
        Some(p) => p,
        None => return false,
    };

    // k = H(R ‖ A ‖ M) mod L.
    let mut buf = Vec::with_capacity(64 + message.len());
    buf.extend_from_slice(&r_bytes);
    buf.extend_from_slice(public);
    buf.extend_from_slice(message);
    let k = sc_reduce(&sha512(&buf));

    // Accept iff [S]B == R + [k]A (the cofactor-less check RFC 8032 §5.1.7 permits).
    let lhs = scalar_mult(&s_bytes, &base_point());
    let rhs = point_add(&r_point, &scalar_mult(&k, &a_point));
    point_compress(&lhs) == point_compress(&rhs)
}

/// A curated, safe public wrapper over the vetted Ed25519 group arithmetic — the primitives a
/// zero-knowledge layer ([`synthyrion_zk`]) builds on WITHOUT reimplementing the curve. Points are constrained to
/// the prime-order subgroup (decompress rejects anything else), and a second generator `H` with unknown
/// discrete log w.r.t. the base point `B` supports Pedersen commitments. All operations reuse the same
/// constant-time `point_add`/`scalar_mult`/`sc_*` routines proven against RFC 8032.
pub mod group {
    use super::{
        base_point, point_add, point_compress, point_decompress, scalar_mult, sc_muladd, sc_reduce, Point,
        IDENTITY, L_BYTES,
    };

    const EIGHT: [u8; 32] = {
        let mut e = [0u8; 32];
        e[0] = 8;
        e
    };

    /// A group element in the Ed25519 prime-order subgroup.
    #[derive(Clone, Copy)]
    pub struct GPoint(Point);

    /// A scalar reduced modulo the group order `L`.
    #[derive(Clone, Copy)]
    pub struct GScalar([u8; 32]);

    fn is_identity(p: &Point) -> bool {
        point_compress(p) == point_compress(&IDENTITY)
    }

    impl GPoint {
        /// The standard base point `B` (a prime-order generator).
        pub fn base() -> GPoint {
            GPoint(base_point())
        }

        /// The neutral element.
        pub fn identity() -> GPoint {
            GPoint(IDENTITY)
        }

        /// A second generator `H` whose discrete log w.r.t. `B` is unknown (a nothing-up-my-sleeve point:
        /// hash-to-point of a fixed domain string, cofactor-cleared into the prime-order subgroup). Suitable
        /// as the blinding generator in a Pedersen commitment.
        ///
        /// # The hash-to-point was SHA-256 until 2026-08-07, and nothing outside this crate could see it
        ///
        /// `crypto-floor` fires on the token `sha256` — but the whole of `synthyrion_crypto` is the scanner's
        /// `crypto_provider`, exempt by crate name so the primitives can be IMPLEMENTED here. That
        /// exemption is right for the SHA-256 compression function two files away; it was silently also
        /// covering this, which is not an implementation of a primitive but a CHOICE of one, made by our
        /// code, for our own generator, with no interoperability obliging it. It never appeared in any
        /// `sast` count and never would have. Recorded because the shape generalises: an exemption
        /// granted for one reason covers everything that happens to live inside it.
        ///
        /// Now `sha512_32`. The domain string moves `v1` → `v2` in the same breath, because the derived
        /// `H` is a DIFFERENT point and a silent change of generator is the failure mode worth avoiding:
        /// a commitment made under the old `H` and verified under the new one simply does not open, and
        /// the version in the domain says which is which. Nothing in this tree persists a commitment
        /// across processes — `synthyrion_zk` proofs are produced and verified in one run — so no stored
        /// artefact is invalidated, and the bump is cheap insurance rather than a migration.
        ///
        /// Note what this does NOT fix: `H`'s binding strength is Ed25519's discrete log (~128-bit
        /// classical, and Shor-breakable), not the hash's. Raising the hash raises the floor; it does not
        /// make `synthyrion_zk` post-quantum. That is a separate and much larger piece of work — see the
        /// `crypto-pq` findings on `synthyrion_zk/src/lib.rs`.
        pub fn h() -> GPoint {
            let mut ctr = 0u8;
            loop {
                let mut m = [0u8; 32 + 1];
                m[..21].copy_from_slice(b"synt-zk/pedersen-H/v2");
                m[21] = ctr;
                let cand = crate::sha512::sha512_32(&m[..22]);
                if let Some(p) = point_decompress(&cand) {
                    let cleared = scalar_mult(&EIGHT, &p); // *8: land in the prime-order subgroup
                    if !is_identity(&cleared) {
                        return GPoint(cleared);
                    }
                }
                if ctr == 255 {
                    return GPoint(base_point()); // astronomically unreachable
                }
                ctr += 1;
            }
        }

        /// Group addition.
        pub fn add(&self, other: &GPoint) -> GPoint {
            GPoint(point_add(&self.0, &other.0))
        }

        /// Scalar multiplication `[s]·self` (constant time in `s`).
        pub fn mul(&self, s: &GScalar) -> GPoint {
            GPoint(scalar_mult(&s.0, &self.0))
        }

        /// 32-byte compressed encoding.
        pub fn compress(&self) -> [u8; 32] {
            point_compress(&self.0)
        }

        /// Decompress, REJECTING any encoding that is not a canonical point in the prime-order subgroup
        /// (`[L]·P == identity`) — closes small-subgroup attacks from attacker-supplied commitments.
        pub fn decompress(bytes: &[u8; 32]) -> Option<GPoint> {
            let p = point_decompress(bytes)?;
            if is_identity(&scalar_mult(&L_BYTES, &p)) {
                Some(GPoint(p))
            } else {
                None
            }
        }

        /// Constant-shape equality via compressed encodings.
        pub fn equals(&self, other: &GPoint) -> bool {
            self.compress() == other.compress()
        }

        /// `-self`, via `-P ≡ [L-1]·P`.
        pub fn neg(&self) -> GPoint {
            self.mul(&L_MINUS_ONE)
        }

        /// `self - other`.
        pub fn sub(&self, other: &GPoint) -> GPoint {
            self.add(&other.neg())
        }
    }

    impl GScalar {
        /// Reduce a 32-byte little-endian value modulo `L`.
        pub fn from_bytes_mod_l(b: &[u8; 32]) -> GScalar {
            let mut wide = [0u8; 64];
            wide[..32].copy_from_slice(b);
            GScalar(sc_reduce(&wide))
        }

        /// Derive a scalar from a 64-byte hash (reduced mod `L`) — the Fiat–Shamir challenge path.
        pub fn from_hash64(h: &[u8; 64]) -> GScalar {
            GScalar(sc_reduce(h))
        }

        /// A small integer as a scalar.
        pub fn from_u64(n: u64) -> GScalar {
            let mut b = [0u8; 32];
            b[..8].copy_from_slice(&n.to_le_bytes());
            GScalar(b)
        }

        /// `self + other  (mod L)`.
        pub fn add(&self, other: &GScalar) -> GScalar {
            GScalar(sc_muladd(&self.0, &ONE.0, &other.0)) // self*1 + other
        }

        /// `self * other  (mod L)`.
        pub fn mul(&self, other: &GScalar) -> GScalar {
            GScalar(sc_muladd(&self.0, &other.0, &ZERO.0)) // self*other + 0
        }

        /// `self * b + c  (mod L)` — the Schnorr response `z = a + e·x` uses this.
        pub fn muladd(&self, b: &GScalar, c: &GScalar) -> GScalar {
            GScalar(sc_muladd(&self.0, &b.0, &c.0))
        }

        /// `-self  (mod L)`, via the identity `-x ≡ x·(L-1)`.
        pub fn neg(&self) -> GScalar {
            self.mul(&L_MINUS_ONE)
        }

        /// `self - other  (mod L)`.
        pub fn sub(&self, other: &GScalar) -> GScalar {
            self.add(&other.neg())
        }

        pub fn to_bytes(&self) -> [u8; 32] {
            self.0
        }
    }

    /// The scalar `L - 1` (used to negate). `L` is odd, so the low byte can't borrow.
    const L_MINUS_ONE: GScalar = GScalar({
        let mut b = L_BYTES;
        b[0] -= 1;
        b
    });

    /// The scalar 0.
    pub const ZERO: GScalar = GScalar([0u8; 32]);
    /// The scalar 1.
    pub const ONE: GScalar = GScalar({
        let mut b = [0u8; 32];
        b[0] = 1;
        b
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    /// **THE POINT-OF-USE PIN for the Pedersen generator `H`** — the one place `sha512_32` is used
    /// inside this crate for a derivation of our own.
    ///
    /// Stated honestly for what it is: **a regression pin, not a known-answer test.** There is no
    /// published vector for "hash-to-point of `synthyrion-zk/pedersen-H/v2`" — the value below was read
    /// out of this implementation once and written down. What it can therefore prove is narrow and
    /// still worth having: that `h()` is DETERMINISTIC and that any change to its derivation — the
    /// hash, the domain string, the counter, the cofactor clearing — is red by `file:line` instead
    /// of silently producing a different generator that every existing test still passes with.
    /// That last part is the whole hazard: a Pedersen commitment opens correctly under ANY `H`, so
    /// `synthyrion_zk`'s 12 tests were green before this change and green after it, and would be green
    /// again under a third `H`. They cannot see this. This can.
    ///
    /// The claim that the digest underneath is genuinely SHA-512 is NOT made here — it is made by
    /// `sha512::tests::fips_180_4_narrowed_to_32_is_the_leading_half` against FIPS 180-4 literals,
    /// which is the only place in this tree a same-width impostor can be caught.
    ///
    /// The negative half is the old value, kept: `H` under the SHA-256 derivation this replaced.
    /// A revert would restore it, so naming it makes the revert loud.
    #[test]
    fn pedersen_h_is_pinned_and_is_not_the_sha256_derived_generator_it_replaced() {
        let got = group::GPoint::h().compress();
        let mut hex = alloc::string::String::new();
        for b in got {
            hex.push(char::from_digit((b >> 4) as u32, 16).unwrap());
            hex.push(char::from_digit((b & 15) as u32, 16).unwrap());
        }
        assert_eq!(
            hex, "11ba481e7f308241a5fea5da1ec4600ab6f03cfbebed6f606a57c550a454878c",
            "the Pedersen blinding generator H changed. If that was deliberate, bump the domain \
             string (currently `synthyrion-zk/pedersen-H/v2`) in the same commit and update this pin; if \
             it was not, a commitment scheme's generator just moved under every caller."
        );
        // H must not be the base point (its discrete log w.r.t. B must be UNKNOWN — if H == B it is
        // 1, and the commitment stops being binding) nor the identity.
        assert_ne!(got, group::GPoint::base().compress(), "H must not be the base point");
        assert_ne!(got, group::GPoint::identity().compress(), "H must not be the identity");
        // Determinism: two calls, same point. A generator derived from anything ambient would fail
        // here, and every other test in the tree would still pass.
        assert_eq!(got, group::GPoint::h().compress(), "h() must be deterministic");
    }

    fn h(s: &str) -> Vec<u8> {
        let b = s.as_bytes();
        let mut out = Vec::with_capacity(s.len() / 2);
        let mut i = 0;
        while i < b.len() {
            let hi = (b[i] as char).to_digit(16).unwrap() as u8;
            let lo = (b[i + 1] as char).to_digit(16).unwrap() as u8;
            out.push((hi << 4) | lo);
            i += 2;
        }
        out
    }
    fn h32(s: &str) -> [u8; 32] {
        let v = h(s);
        let mut a = [0u8; 32];
        a.copy_from_slice(&v);
        a
    }
    fn h64(s: &str) -> [u8; 64] {
        let v = h(s);
        let mut a = [0u8; 64];
        a.copy_from_slice(&v);
        a
    }

    // Known-answer vectors are inserted by the test-vector generation step (independent ground truth).
    include!("ed25519_vectors.rs");

    #[test]
    fn known_answer_public_keys() {
        for (seed, public, _msg, _sig) in VECTORS.iter() {
            assert_eq!(public_key(&h32(seed)), h32(public), "public key mismatch for seed {seed}");
        }
    }

    #[test]
    fn known_answer_signatures_are_byte_exact() {
        // Deterministic Ed25519 has exactly ONE valid signature per (key, message). Matching the
        // ground-truth bytes proves the whole signing path — nonce derivation, scalar_mult, sc_muladd —
        // not merely that we produced *a* valid signature.
        for (seed, _public, msg, sig) in VECTORS.iter() {
            let m = h(msg);
            assert_eq!(sign(&h32(seed), &m), h64(sig), "signature mismatch for seed {seed}");
        }
    }

    #[test]
    fn known_answer_verify_accepts() {
        for (_seed, public, msg, sig) in VECTORS.iter() {
            let m = h(msg);
            assert!(verify(&h32(public), &m, &h64(sig)), "verify rejected a valid signature");
        }
    }

    #[test]
    fn tampered_message_is_rejected() {
        let (_seed, public, msg, sig) = VECTORS[1];
        let mut m = h(msg);
        m[0] ^= 0x01;
        assert!(!verify(&h32(public), &m, &h64(sig)), "a modified message must not verify");
    }

    #[test]
    fn tampered_signature_is_rejected() {
        let (_seed, public, msg, sig) = VECTORS[1];
        let m = h(msg);
        let mut bad = h64(sig);
        bad[10] ^= 0x01;
        assert!(!verify(&h32(public), &m, &bad), "a modified signature must not verify");
    }

    #[test]
    fn wrong_public_key_is_rejected() {
        let (_seed, _public, msg, sig) = VECTORS[1];
        let m = h(msg);
        let other = public_key(&[0x42u8; 32]);
        assert!(!verify(&other, &m, &h64(sig)), "verifying under the wrong key must fail");
    }

    #[test]
    fn round_trip_for_arbitrary_seeds() {
        for seed_byte in [0u8, 1, 7, 99, 200, 255] {
            let seed = [seed_byte; 32];
            let pk = public_key(&seed);
            for msg in [&b""[..], &b"synt"[..], &[0u8; 128][..]] {
                let sig = sign(&seed, msg);
                assert!(verify(&pk, msg, &sig), "round trip failed for seed {seed_byte}");
            }
        }
    }

    #[test]
    fn signing_is_deterministic() {
        let seed = [0x11u8; 32];
        let msg = b"the same message signed twice";
        assert_eq!(sign(&seed, msg), sign(&seed, msg), "Ed25519 signing must be deterministic");
    }

    #[test]
    fn s_out_of_range_is_rejected() {
        // Take a valid signature and set S = L (out of range); it must be refused even though the
        // point equation might otherwise be satisfiable.
        let (_seed, public, msg, sig) = VECTORS[0];
        let m = h(msg);
        let mut bad = h64(sig);
        bad[32..64].copy_from_slice(&L_BYTES);
        assert!(!verify(&h32(public), &m, &bad), "S >= L must be rejected (malleability guard)");
    }

    /// **THE CLASSICAL SIGNATURE API CANNOT QUIETLY RETURN (2026-09-16).** Read from this crate's own
    /// source: every Ed25519 signature entry point is `#[cfg(test)]` and at most `pub(crate)`, and
    /// `lib.rs` declares no `x25519` module. A `pub fn sign` — or a restored `pub mod x25519` — is red
    /// here by name, before any caller can take a dependency on it.
    #[test]
    fn the_retired_classical_api_is_test_only_and_x25519_is_not_declared() {
        let me = include_str!("ed25519.rs");
        let lines: Vec<&str> = me.lines().collect();
        for name in ["public_key", "sign", "verify"] {
            let decl = alloc::format!("pub(crate) fn {name}(");
            let at = lines
                .iter()
                .position(|l| l.starts_with(&decl))
                .unwrap_or_else(|| panic!("`{name}` is not declared `pub(crate) fn` at column 0"));
            assert_eq!(lines[at - 1].trim(), "#[cfg(test)]", "`{name}` must be #[cfg(test)] (line {})", at + 1);
            let public = alloc::format!("pub fn {name}(");
            assert!(!lines.iter().any(|l| l.starts_with(&public)), "`pub fn {name}` is exported again");
        }
        let lib = include_str!("lib.rs");
        assert!(
            !lib.lines().any(|l| {
                let t = l.trim_start();
                !t.starts_with("//") && t.contains("mod x25519")
            }),
            "lib.rs declares an x25519 module again -- retired 2026-09-16 (rulings #10/#24)"
        );
    }
}

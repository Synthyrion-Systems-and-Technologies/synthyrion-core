// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Field arithmetic over p = 2^255 - 19 — the shared foundation of X25519 AND Ed25519.
//!
//! Both primitives operate on the SAME curve (Curve25519) over the SAME prime field; they differ only
//! in the curve *model* they use (Montgomery form for the X25519 ladder, twisted-Edwards form for
//! Ed25519 signatures). The field operations — multiply, square, invert, encode/decode — are therefore
//! identical, and keeping a single implementation here means there is exactly ONE copy of this delicate,
//! constant-time code to audit, rather than two that can silently drift apart.
//!
//! REPRESENTATION. Field elements are five 51-bit limbs (radix 2^51). This keeps products inside `u128`
//! without overflow and lets carries be deferred, which is what makes the arithmetic branch-free.
//!
//! CONSTANT TIME. Nothing here branches or indexes on a field-element value: field elements carry
//! secrets (a private scalar, an intermediate point coordinate), and a data-dependent branch or memory
//! access is the standard way such secrets leak through timing. Reduction and the conditional
//! swap/move are done with arithmetic masking, not `if`.

pub(crate) const MASK: u64 = (1u64 << 51) - 1;

/// A field element mod 2^255 - 19, as five 51-bit limbs.
pub(crate) type Fe = [u64; 5];

pub(crate) const FE_ZERO: Fe = [0, 0, 0, 0, 0];
pub(crate) const FE_ONE: Fe = [1, 0, 0, 0, 0];

pub(crate) fn fe_add(f: &Fe, g: &Fe) -> Fe {
    let mut h = [0u64; 5];
    for i in 0..5 {
        h[i] = f[i] + g[i];
    }
    h
}

/// f - g, computed as f + 2p - g so no limb can go negative (these are unsigned), then CARRIED so the
/// result's limbs are back under 2^51.
///
/// The carry matters beyond tidiness: an un-carried difference can have limbs near 2^52, and feeding
/// such a value back in as the SUBTRAHEND `g` would make `2p - g` underflow. X25519's ladder only ever
/// subtracted freshly-multiplied (already small) operands, so it never hit this; Ed25519 point
/// decoding negates a raw difference (`fe_neg` of `y^2 - 1`), which does. Carrying here keeps every
/// `fe_sub` output small enough to be a safe subtrahend next time.
pub(crate) fn fe_sub(f: &Fe, g: &Fe) -> Fe {
    // 2p in this radix: 2*(2^51 - 19) in limb 0, 2*(2^51 - 1) elsewhere.
    let h = [
        (f[0] + 0xFFFFFFFFFFFDA - g[0]) as u128,
        (f[1] + 0xFFFFFFFFFFFFE - g[1]) as u128,
        (f[2] + 0xFFFFFFFFFFFFE - g[2]) as u128,
        (f[3] + 0xFFFFFFFFFFFFE - g[3]) as u128,
        (f[4] + 0xFFFFFFFFFFFFE - g[4]) as u128,
    ];
    fe_carry(h)
}

/// Negation: 0 - f (mod p).
pub(crate) fn fe_neg(f: &Fe) -> Fe {
    fe_sub(&FE_ZERO, f)
}

/// Propagate carries so every limb is back under 2^51.
pub(crate) fn fe_carry(mut r: [u128; 5]) -> Fe {
    let m = MASK as u128;
    let mut c;
    c = r[0] >> 51; r[0] &= m; r[1] += c;
    c = r[1] >> 51; r[1] &= m; r[2] += c;
    c = r[2] >> 51; r[2] &= m; r[3] += c;
    c = r[3] >> 51; r[3] &= m; r[4] += c;
    // The top limb wraps into the bottom scaled by 19, because 2^255 ≡ 19 (mod p).
    c = r[4] >> 51; r[4] &= m; r[0] += c * 19;
    c = r[0] >> 51; r[0] &= m; r[1] += c;
    [r[0] as u64, r[1] as u64, r[2] as u64, r[3] as u64, r[4] as u64]
}

pub(crate) fn fe_mul(f: &Fe, g: &Fe) -> Fe {
    let (f0, f1, f2, f3, f4) = (f[0] as u128, f[1] as u128, f[2] as u128, f[3] as u128, f[4] as u128);
    let (g0, g1, g2, g3, g4) = (g[0] as u128, g[1] as u128, g[2] as u128, g[3] as u128, g[4] as u128);
    // Terms that would land above limb 4 fold back down multiplied by 19 (2^255 ≡ 19 mod p).
    let r = [
        f0 * g0 + 19 * (f1 * g4 + f2 * g3 + f3 * g2 + f4 * g1),
        f0 * g1 + f1 * g0 + 19 * (f2 * g4 + f3 * g3 + f4 * g2),
        f0 * g2 + f1 * g1 + f2 * g0 + 19 * (f3 * g4 + f4 * g3),
        f0 * g3 + f1 * g2 + f2 * g1 + f3 * g0 + 19 * (f4 * g4),
        f0 * g4 + f1 * g3 + f2 * g2 + f3 * g1 + f4 * g0,
    ];
    fe_carry(r)
}

pub(crate) fn fe_sq(f: &Fe) -> Fe {
    fe_mul(f, f)
}

// `fe_mul121665` (the X25519 ladder's a24 multiply) moved to _archived_crates/synthyrion_crypto_classical_retired_2026-09-16/ on 2026-09-16.

/// Modular inverse via Fermat: z^(p-2). Uses the standard addition chain (about 254 squarings and 11
/// multiplications) rather than a Euclidean algorithm, because exponentiation is data-independent —
/// a binary GCD would branch on the secret value.
pub(crate) fn fe_invert(z: &Fe) -> Fe {
    let t0 = fe_sq(z);
    let mut t1 = fe_sq(&t0);
    t1 = fe_sq(&t1);
    t1 = fe_mul(z, &t1);
    let t0 = fe_mul(&t0, &t1);
    let mut t2 = fe_sq(&t0);
    t1 = fe_mul(&t1, &t2);
    t2 = fe_sq(&t1);
    for _ in 1..5 {
        t2 = fe_sq(&t2);
    }
    t1 = fe_mul(&t2, &t1);
    t2 = fe_sq(&t1);
    for _ in 1..10 {
        t2 = fe_sq(&t2);
    }
    t2 = fe_mul(&t2, &t1);
    let mut t3 = fe_sq(&t2);
    for _ in 1..20 {
        t3 = fe_sq(&t3);
    }
    t2 = fe_mul(&t3, &t2);
    t2 = fe_sq(&t2);
    for _ in 1..10 {
        t2 = fe_sq(&t2);
    }
    t1 = fe_mul(&t2, &t1);
    t2 = fe_sq(&t1);
    for _ in 1..50 {
        t2 = fe_sq(&t2);
    }
    t2 = fe_mul(&t2, &t1);
    t3 = fe_sq(&t2);
    for _ in 1..100 {
        t3 = fe_sq(&t3);
    }
    t2 = fe_mul(&t3, &t2);
    t2 = fe_sq(&t2);
    for _ in 1..50 {
        t2 = fe_sq(&t2);
    }
    t1 = fe_mul(&t2, &t1);
    t1 = fe_sq(&t1);
    for _ in 1..5 {
        t1 = fe_sq(&t1);
    }
    fe_mul(&t1, &t0)
}

/// z^((p-5)/8) — the exponentiation Ed25519 point decompression needs to take a square root.
///
/// For p ≡ 5 (mod 8), a square root of a residue is computed from this power (multiplied by a fixed
/// factor of sqrt(-1) when the first candidate is wrong). The addition chain is data-independent, same
/// reasoning as `fe_invert`.
pub(crate) fn fe_pow22523(z: &Fe) -> Fe {
    let mut t0 = fe_sq(z);
    let mut t1 = fe_sq(&t0);
    t1 = fe_sq(&t1);
    t1 = fe_mul(z, &t1);
    t0 = fe_mul(&t0, &t1);
    t0 = fe_sq(&t0);
    t0 = fe_mul(&t1, &t0);
    t1 = fe_sq(&t0);
    for _ in 1..5 {
        t1 = fe_sq(&t1);
    }
    t0 = fe_mul(&t1, &t0);
    t1 = fe_sq(&t0);
    for _ in 1..10 {
        t1 = fe_sq(&t1);
    }
    t1 = fe_mul(&t1, &t0);
    let mut t2 = fe_sq(&t1);
    for _ in 1..20 {
        t2 = fe_sq(&t2);
    }
    t1 = fe_mul(&t2, &t1);
    t1 = fe_sq(&t1);
    for _ in 1..10 {
        t1 = fe_sq(&t1);
    }
    t0 = fe_mul(&t1, &t0);
    t1 = fe_sq(&t0);
    for _ in 1..50 {
        t1 = fe_sq(&t1);
    }
    t1 = fe_mul(&t1, &t0);
    t2 = fe_sq(&t1);
    for _ in 1..100 {
        t2 = fe_sq(&t2);
    }
    t1 = fe_mul(&t2, &t1);
    t1 = fe_sq(&t1);
    for _ in 1..50 {
        t1 = fe_sq(&t1);
    }
    t0 = fe_mul(&t1, &t0);
    t0 = fe_sq(&t0);
    t0 = fe_sq(&t0);
    fe_mul(&t0, z)
}

// `cswap` (the X25519 ladder's constant-time swap) moved to _archived_crates/synthyrion_crypto_classical_retired_2026-09-16/ on 2026-09-16.

/// Copy `g` into `f` when `mv` is 1, leave `f` when it is 0 — WITHOUT branching.
///
/// The point-multiply loop selects "did this scalar bit call for an add?" with this, so the choice
/// cannot be observed through timing.
pub(crate) fn fe_cmov(f: &mut Fe, g: &Fe, mv: u64) {
    let mask = 0u64.wrapping_sub(mv);
    for i in 0..5 {
        f[i] ^= mask & (f[i] ^ g[i]);
    }
}

/// Decode a field element from 32 little-endian bytes, IGNORING the most significant bit.
///
/// X25519 (RFC 7748) requires bit 255 to be masked off so peers that set it interoperate. Ed25519
/// point decoding reads that bit separately as the x-coordinate sign BEFORE calling this, so masking
/// it here is correct for both callers.
pub(crate) fn fe_from_bytes(s: &[u8; 32]) -> Fe {
    let load = |i: usize| -> u64 {
        let mut v = 0u64;
        for j in 0..8 {
            if i + j < 32 {
                v |= (s[i + j] as u64) << (8 * j);
            }
        }
        v
    };
    let mut h = [0u64; 5];
    h[0] = load(0) & MASK;
    h[1] = (load(6) >> 3) & MASK;
    h[2] = (load(12) >> 6) & MASK;
    h[3] = (load(19) >> 1) & MASK;
    // Masking limb 4 to 51 bits keeps bits 204..254 and DROPS bit 255, which is exactly the
    // "ignore the most significant bit" rule — no separate clearing step is needed.
    h[4] = (load(24) >> 12) & MASK;
    h
}

/// Encode a field element to 32 little-endian bytes, fully reduced mod p.
pub(crate) fn fe_to_bytes(f: &Fe) -> [u8; 32] {
    // Carry once so limbs are in range.
    let mut t = fe_carry([f[0] as u128, f[1] as u128, f[2] as u128, f[3] as u128, f[4] as u128]);

    // The value may still be in [p, 2^255): compute q = 1 if t >= p, then subtract q*p. Done with
    // arithmetic rather than a comparison so the reduction is branch-free.
    let mut q = (t[0] + 19) >> 51;
    q = (t[1] + q) >> 51;
    q = (t[2] + q) >> 51;
    q = (t[3] + q) >> 51;
    q = (t[4] + q) >> 51;
    t[0] += 19 * q;
    let mut c;
    c = t[0] >> 51; t[0] &= MASK; t[1] += c;
    c = t[1] >> 51; t[1] &= MASK; t[2] += c;
    c = t[2] >> 51; t[2] &= MASK; t[3] += c;
    c = t[3] >> 51; t[3] &= MASK; t[4] += c;
    t[4] &= MASK;

    // Repack 5 x 51 bits into 32 bytes, little-endian. Done a bit at a time: limb boundaries (51
    // bits) do not align to bytes, and the word-shifting version of this is where the first attempt
    // went wrong — it silently dropped the bits spanning bytes 16..19.
    let mut out = [0u8; 32];
    for (i, limb) in t.iter().enumerate() {
        let base = 51 * i;
        for b in 0..51 {
            let bit = ((limb >> b) & 1) as u8;
            let pos = base + b;
            if pos < 256 {
                out[pos / 8] |= bit << (pos % 8);
            }
        }
    }
    out
}

/// The parity of the canonical encoding — Ed25519's definition of a coordinate's "sign".
pub(crate) fn fe_is_negative(f: &Fe) -> u8 {
    fe_to_bytes(f)[0] & 1
}

/// Whether the element is zero (after full reduction). Constant-time over the encoded bytes.
pub(crate) fn fe_is_zero(f: &Fe) -> bool {
    let b = fe_to_bytes(f);
    let mut acc = 0u8;
    for &x in b.iter() {
        acc |= x;
    }
    acc == 0
}

/// Whether two elements are equal (after full reduction).
pub(crate) fn fe_eq(a: &Fe, b: &Fe) -> bool {
    fe_to_bytes(a) == fe_to_bytes(b)
}

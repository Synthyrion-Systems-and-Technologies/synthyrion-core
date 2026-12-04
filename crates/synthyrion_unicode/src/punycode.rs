// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// SPDX-License-Identifier: MIT OR Apache-2.0
//! Punycode (RFC 3492) — the Bootstring encoding of Unicode with the parameter values
//! for IDNA. First-party, implemented from the algorithm described in RFC 3492 (a
//! specification is FACTS, not expression — standing orders rule 6a); no encoder/decoder
//! source from any other implementation was read or ported.
//!
//! This module encodes/decodes a SINGLE label WITHOUT the ACE prefix (`xn--`). The prefix
//! and the "is this label all-ASCII?" decision belong to the UTS-46 layer (`synthyrion_idna`),
//! not here. RFC 3492 §7.1's own worked examples are the conformance oracle
//! (`tests/punycode.rs`), together with a malformed-input negative control.
//!
//! Overflow is detected, not ignored: every accumulation that RFC 3492 flags as an
//! overflow point uses checked arithmetic and returns [`PunycodeError::Overflow`] rather
//! than wrapping. `no_std + alloc`, `#![forbid(unsafe_code)]` (inherited from the crate).

use alloc::string::String;
use alloc::vec::Vec;

// ---- Bootstring parameters for Punycode (RFC 3492 §5) ----
const BASE: u32 = 36;
const TMIN: u32 = 1;
const TMAX: u32 = 26;
const SKEW: u32 = 38;
const DAMP: u32 = 700;
const INITIAL_BIAS: u32 = 72;
const INITIAL_N: u32 = 128;
const DELIMITER: char = '-';

/// Errors from Punycode decoding/encoding. Every variant is a REJECTION the RFC mandates,
/// never a silently-swallowed condition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PunycodeError {
    /// An arithmetic accumulator exceeded the representable range (RFC 3492 overflow).
    Overflow,
    /// A code point in the extended (post-delimiter) part is not a valid base-36 digit.
    BadDigit,
    /// The digit stream ended in the middle of a variable-length integer.
    UnexpectedEnd,
    /// A decoded insertion tried to introduce a *basic* (ASCII < 0x80) code point, which
    /// Punycode never encodes in the extended part (RFC 3492 §6.2).
    BasicCodePointInExtended,
    /// A decoded value is not a valid Unicode scalar value (a surrogate, or > 0x10FFFF).
    InvalidCodePoint,
    /// The input to the encoder or a basic code point in the input is not representable.
    NotBasic,
}

/// `adapt` (RFC 3492 §6.1): bias adaptation after each delta is consumed/emitted.
fn adapt(mut delta: u32, num_points: u32, first_time: bool) -> u32 {
    delta /= if first_time { DAMP } else { 2 };
    delta += delta / num_points;
    let mut k = 0u32;
    while delta > ((BASE - TMIN) * TMAX) / 2 {
        delta /= BASE - TMIN;
        k += BASE;
    }
    k + (((BASE - TMIN + 1) * delta) / (delta + SKEW))
}

/// Map a base-36 digit value (0..=35) to its ASCII code point.
/// 0..=25 -> 'a'..='z', 26..=35 -> '0'..='9' (RFC 3492 §5).
fn digit_to_basic(d: u32) -> char {
    debug_assert!(d < BASE);
    if d < 26 {
        char::from(b'a' + d as u8)
    } else {
        char::from(b'0' + (d - 26) as u8)
    }
}

/// Map an ASCII code point to its base-36 digit value, or `None` if it is not a digit.
/// Case-insensitive for the letters (RFC 3492 §5).
fn basic_to_digit(c: char) -> Option<u32> {
    match c {
        'A'..='Z' => Some(c as u32 - 'A' as u32),
        'a'..='z' => Some(c as u32 - 'a' as u32),
        '0'..='9' => Some(c as u32 - '0' as u32 + 26),
        _ => None,
    }
}

/// The variable-length-integer threshold `t(k)` for a given `k` and `bias` (RFC 3492 §6).
fn threshold(k: u32, bias: u32) -> u32 {
    // RFC 3492 §6.2/§6.3: t = tmin if k <= bias; tmax if k >= bias + tmax; else k - bias.
    if k <= bias {
        TMIN
    } else if k >= bias + TMAX {
        TMAX
    } else {
        k - bias
    }
}

/// Encode a sequence of Unicode scalar values into a Punycode string (no `xn--` prefix).
///
/// Basic (ASCII < 0x80) code points are copied verbatim, followed by a delimiter iff at
/// least one basic code point was present; the non-basic code points are then encoded as
/// the extended part. RFC 3492 §6.3.
pub fn encode(input: &str) -> Result<String, PunycodeError> {
    let input: Vec<u32> = input.chars().map(|c| c as u32).collect();
    let mut output = String::new();

    // Copy basic code points; count them (b == h to start).
    let mut basic_count: u32 = 0;
    for &c in &input {
        if c < INITIAL_N {
            output.push(char::from_u32(c).ok_or(PunycodeError::InvalidCodePoint)?);
            basic_count += 1;
        }
    }
    let b = basic_count;
    let mut h = basic_count;
    if b > 0 {
        output.push(DELIMITER);
    }

    let mut n = INITIAL_N;
    let mut delta: u32 = 0;
    let mut bias = INITIAL_BIAS;
    let input_len = input.len() as u32;

    while h < input_len {
        // m = minimum code point >= n in the input.
        // NOT `.expect("h < input_len implies …")`. The implication holds — `h` counts the code
        // points already emitted and every un-emitted one is `>= n`, so the filter cannot be
        // empty — and that is exactly why it must not be a panic: this crate is in the kernel's
        // boot closure, the input is a DOMAIN NAME off the wire, and an encoder that halts the
        // machine when its own loop invariant is wrong is a remote denial of service waiting for
        // one arithmetic slip. `NotBasic` is the encoder's own "this input is not representable",
        // which is precisely what an exhausted filter would mean.
        let Some(m) = input.iter().copied().filter(|&c| c >= n).min() else {
            return Err(PunycodeError::NotBasic);
        };

        // delta += (m - n) * (h + 1), with overflow detection.
        delta = delta
            .checked_add(
                (m - n)
                    .checked_mul(h.checked_add(1).ok_or(PunycodeError::Overflow)?)
                    .ok_or(PunycodeError::Overflow)?,
            )
            .ok_or(PunycodeError::Overflow)?;
        n = m;

        for &c in &input {
            if c < n {
                delta = delta.checked_add(1).ok_or(PunycodeError::Overflow)?;
            }
            if c == n {
                // Emit the variable-length integer for delta.
                let mut q = delta;
                let mut k = BASE;
                loop {
                    let t = threshold(k, bias);
                    if q < t {
                        break;
                    }
                    let digit = t + ((q - t) % (BASE - t));
                    output.push(digit_to_basic(digit));
                    q = (q - t) / (BASE - t);
                    k += BASE;
                }
                output.push(digit_to_basic(q));
                bias = adapt(delta, h + 1, h == b);
                delta = 0;
                h += 1;
            }
        }
        delta = delta.checked_add(1).ok_or(PunycodeError::Overflow)?;
        n = n.checked_add(1).ok_or(PunycodeError::Overflow)?;
    }

    Ok(output)
}

/// Decode a Punycode string (no `xn--` prefix) into its Unicode scalar values.
/// RFC 3492 §6.2.
pub fn decode(input: &str) -> Result<String, PunycodeError> {
    let input: Vec<char> = input.chars().collect();

    // The basic code points are everything before the LAST delimiter. If there is no
    // delimiter, there are no basic code points and the whole string is extended.
    let (basic, mut extended_idx) = match input.iter().rposition(|&c| c == DELIMITER) {
        Some(pos) => {
            let mut out = Vec::with_capacity(pos);
            for &c in &input[..pos] {
                if (c as u32) >= INITIAL_N {
                    return Err(PunycodeError::NotBasic);
                }
                out.push(c as u32);
            }
            (out, pos + 1)
        }
        None => (Vec::new(), 0usize),
    };

    let mut output: Vec<u32> = basic;
    let mut n = INITIAL_N;
    let mut i: u32 = 0;
    let mut bias = INITIAL_BIAS;

    while extended_idx < input.len() {
        let old_i = i;
        let mut w: u32 = 1;
        let mut k = BASE;
        loop {
            let c = *input.get(extended_idx).ok_or(PunycodeError::UnexpectedEnd)?;
            extended_idx += 1;
            let digit = basic_to_digit(c).ok_or(PunycodeError::BadDigit)?;
            // i += digit * w, with overflow detection.
            i = i
                .checked_add(digit.checked_mul(w).ok_or(PunycodeError::Overflow)?)
                .ok_or(PunycodeError::Overflow)?;
            let t = threshold(k, bias);
            if digit < t {
                break;
            }
            // w *= (base - t), with overflow detection.
            w = w.checked_mul(BASE - t).ok_or(PunycodeError::Overflow)?;
            k += BASE;
        }

        let out_len = output.len() as u32 + 1;
        bias = adapt(i - old_i, out_len, old_i == 0);
        // n += i / out_len, with overflow detection; i %= out_len.
        n = n
            .checked_add(i / out_len)
            .ok_or(PunycodeError::Overflow)?;
        i %= out_len;

        // The extended part never encodes a basic code point (RFC 3492 §6.2).
        if n < INITIAL_N {
            return Err(PunycodeError::BasicCodePointInExtended);
        }
        // Reject non-scalar values (surrogates / out of range) before inserting.
        if char::from_u32(n).is_none() {
            return Err(PunycodeError::InvalidCodePoint);
        }
        output.insert(i as usize, n);
        i += 1;
    }

    // Assemble; every element is a valid scalar (basics are < 0x80; extendeds checked).
    let mut s = String::with_capacity(output.len());
    for cp in output {
        s.push(char::from_u32(cp).ok_or(PunycodeError::InvalidCodePoint)?);
    }
    Ok(s)
}

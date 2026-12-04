// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Forge-signed time** — the third source of decision #33, and the only authenticated one.
//!
//! > *"double checking forge may help as confirmation."* — owner, 2026-09-16 17:50
//!
//! A station sends Forge a fresh 32-byte nonce; Forge answers with its clock reading, its own
//! uncertainty, and an **ML-DSA-87** signature over both and the nonce. The station verifies against
//! Forge's pinned raw public key (no X.509 — the key IS the identity) and turns the answer into a
//! [`Reading`] bounded by the round trip it measured on its own monotonic clock.
//!
//! # Wire format (version 1)
//!
//! ```text
//! request  (40 bytes)   "SYNTHYRIONFTQ1" | nonce[32]
//! response (4 679 bytes) "SYNTHYRIONFTS1" | nonce[32] | unix_ms u64 BE | uncertainty_ms u32 BE | ML-DSA-87 sig[4 627]
//! signed message         the first 52 bytes of the response, under context "synthyrion-forge-time-v1"
//! ```
//!
//! # Why the nonce is signed
//!
//! Without it a captured response is a valid signature forever, and replaying yesterday's response
//! is exactly the clock rewind this source exists to catch. With it, a response answers ONE request:
//! [`verify_response`] refuses any nonce but the one this station just sent, before the signature is
//! even checked.
//!
//! # Stated limits
//!
//! * **Forge's clock is only as independent as Forge's own time source.** If the Forge host
//!   disciplines its clock from the test server, this source and [`Source::TestsrvNtp`] share a failure. That is
//!   a deployment fact to check, not something this module can see.
//! * **Signing cost is the server's.** ML-DSA-87 signing is milliseconds; an unauthenticated flood of
//!   requests costs Forge one signature each. The server rate-limits; this module is the format.

use alloc::vec::Vec;
use core::fmt;

use crate::wallclock::{Reading, Source};

pub const REQUEST_MAGIC: &[u8; 8] = b"SYNTFTQ1";
pub const RESPONSE_MAGIC: &[u8; 8] = b"SYNTFTS1";
/// The ML-DSA-87 context string. Domain-separates this signature from every other use of the key.
pub const CONTEXT: &[u8] = b"synt-forge-time-v1";
pub const NONCE_LEN: usize = 32;
pub const REQUEST_LEN: usize = 8 + NONCE_LEN;
/// Magic, nonce, unix_ms, uncertainty_ms — the signed body.
pub const BODY_LEN: usize = 8 + NONCE_LEN + 8 + 4;
pub const RESPONSE_LEN: usize = BODY_LEN + synthyrion_mldsa::SIG_LEN;

/// Why a request or response was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StampError {
    /// Wrong length for the message kind.
    Length { got: usize, want: usize },
    BadMagic,
    /// The response answers a different request (a replay, or a response for another station).
    NonceMismatch,
    /// The pinned public key is not an ML-DSA-87 public key.
    BadPublicKey(usize),
    /// The secret key is not an ML-DSA-87 secret key.
    BadSecretKey(usize),
    /// The signature did not verify under the pinned key.
    BadSignature,
    /// The signer refused (only on a malformed key).
    SignFailed,
    MonotonicWentBackwards,
}

impl fmt::Display for StampError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StampError::Length { got, want } => write!(f, "forge time refused: {got} bytes, want {want}"),
            StampError::BadMagic => write!(f, "forge time refused: bad magic"),
            StampError::NonceMismatch => {
                write!(f, "forge time refused: the response answers a different nonce (replayed or misdirected)")
            }
            StampError::BadPublicKey(n) => write!(f, "forge time refused: pinned key is {n} bytes, not ML-DSA-87"),
            StampError::BadSecretKey(n) => write!(f, "forge time refused: signing key is {n} bytes, not ML-DSA-87"),
            StampError::BadSignature => write!(f, "forge time refused: ML-DSA-87 signature does not verify"),
            StampError::SignFailed => write!(f, "forge time refused: signing failed"),
            StampError::MonotonicWentBackwards => write!(f, "forge time refused: monotonic clock went backwards"),
        }
    }
}

/// A request carrying `nonce` (32 bytes from a CSPRNG).
pub fn request(nonce: [u8; NONCE_LEN]) -> [u8; REQUEST_LEN] {
    let mut q = [0u8; REQUEST_LEN];
    q[..8].copy_from_slice(REQUEST_MAGIC);
    q[8..].copy_from_slice(&nonce);
    q
}

/// The server's parse of a request: the nonce, or a refusal.
pub fn parse_request(buf: &[u8]) -> Result<[u8; NONCE_LEN], StampError> {
    if buf.len() != REQUEST_LEN {
        return Err(StampError::Length { got: buf.len(), want: REQUEST_LEN });
    }
    if &buf[..8] != REQUEST_MAGIC {
        return Err(StampError::BadMagic);
    }
    let mut n = [0u8; NONCE_LEN];
    n.copy_from_slice(&buf[8..]);
    Ok(n)
}

fn body(nonce: &[u8; NONCE_LEN], unix_ms: u64, uncertainty_ms: u32) -> [u8; BODY_LEN] {
    let mut b = [0u8; BODY_LEN];
    b[..8].copy_from_slice(RESPONSE_MAGIC);
    b[8..40].copy_from_slice(nonce);
    b[40..48].copy_from_slice(&unix_ms.to_be_bytes());
    b[48..52].copy_from_slice(&uncertainty_ms.to_be_bytes());
    b
}

/// The server side: sign `unix_ms ± uncertainty_ms` for `nonce` with Forge's ML-DSA-87 secret key.
/// `rnd` is the FIPS 204 hedging randomness (from a CSPRNG; all-zero is the permitted deterministic
/// variant).
pub fn sign_response(
    sk: &[u8],
    nonce: &[u8; NONCE_LEN],
    unix_ms: u64,
    uncertainty_ms: u32,
    rnd: &[u8; 32],
) -> Result<Vec<u8>, StampError> {
    if sk.len() != synthyrion_mldsa::SK_LEN {
        return Err(StampError::BadSecretKey(sk.len()));
    }
    let b = body(nonce, unix_ms, uncertainty_ms);
    let sig = synthyrion_mldsa::sign(sk, &b, CONTEXT, rnd).ok_or(StampError::SignFailed)?;
    let mut out = Vec::with_capacity(RESPONSE_LEN);
    out.extend_from_slice(&b);
    out.extend_from_slice(&sig);
    Ok(out)
}

/// The station side: verify a response to the request built with `nonce`, against Forge's pinned
/// public key `pk`, and bound it by the round trip `t1_mono_ms` → `t4_mono_ms`.
///
/// Checked in order, cheapest first, and the signature LAST so an unauthenticated flood of wrong
/// nonces costs no verification: length, magic, nonce, key length, signature.
pub fn verify_response(
    buf: &[u8],
    pk: &[u8],
    nonce: &[u8; NONCE_LEN],
    t1_mono_ms: u64,
    t4_mono_ms: u64,
    resolution_ms: u64,
) -> Result<Reading, StampError> {
    if buf.len() != RESPONSE_LEN {
        return Err(StampError::Length { got: buf.len(), want: RESPONSE_LEN });
    }
    if &buf[..8] != RESPONSE_MAGIC {
        return Err(StampError::BadMagic);
    }
    if &buf[8..40] != nonce {
        return Err(StampError::NonceMismatch);
    }
    if pk.len() != synthyrion_mldsa::PK_LEN {
        return Err(StampError::BadPublicKey(pk.len()));
    }
    if !synthyrion_mldsa::verify(pk, &buf[..BODY_LEN], CONTEXT, &buf[BODY_LEN..]) {
        return Err(StampError::BadSignature);
    }
    if t4_mono_ms < t1_mono_ms {
        return Err(StampError::MonotonicWentBackwards);
    }
    let mut u = [0u8; 8];
    u.copy_from_slice(&buf[40..48]);
    let unix_ms = u64::from_be_bytes(u);
    let mut c = [0u8; 4];
    c.copy_from_slice(&buf[48..52]);
    let server_uncertainty = u32::from_be_bytes(c) as u64;
    // The stamp was taken somewhere inside [t1, t4] in true time: the midpoint, ± half the trip.
    let rtt = t4_mono_ms - t1_mono_ms;
    Ok(Reading {
        source: Source::ForgeSigned,
        unix_ms: unix_ms.saturating_add(rtt / 2),
        uncertainty_ms: rtt
            .div_ceil(2)
            .saturating_add(server_uncertainty)
            .saturating_add(resolution_ms)
            .saturating_add(1),
        mono_ms: t4_mono_ms,
    })
}

#[cfg(test)]
#[path = "forge_stamp_tests.rs"]
mod tests;

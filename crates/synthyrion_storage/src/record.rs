// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A self-verifying record** — bytes that can say, on their own, whether they are the bytes that were
//! written.
//!
//! # Why this sits beside `replace_file`
//!
//! [`crate::replace_file`] makes the SWITCH from old content to new atomic. It cannot say anything about
//! whether the content it reads back after a reboot is the content anybody wrote: a disk that has been
//! off is a stranger's bytes until something checks them. A persisted record that is read on the next
//! boot and acted on needs its own check, and this is it — written once, host-tested, and used by the
//! kernel's T42 scene rather than re-derived inside a `no_std` binary nothing can unit-test.
//!
//! # Layout (little-endian)
//!
//! ```text
//!   0 ..  8        MAGIC  b"SYNTHYRIONREC1"
//!   8 .. 12        payload length n (u32)
//!  12 .. 12+n      payload
//!  12+n .. 76+n    digest = SHA-512( u32 len(domain) || domain || bytes[0..12] || payload )
//! ```
//!
//! The DOMAIN is not stored: it is the caller's statement of what the record is for, so a valid record
//! written for one purpose does not open as another's.
//!
//! # What the digest is — and is not
//!
//! **INTEGRITY, NOT AUTHENTICITY.** It is an UNKEYED SHA-512. It detects corruption — a flipped bit, a
//! torn or truncated file, a length that lies, bytes from a different record — exhaustively over every
//! bit of a record in `tests/sealed_record.rs`. It does NOT stop an attacker who can write the disk:
//! they can compute SHA-512 too. A keyed MAC would need a secret the attacker does not hold, and on the
//! legacy-firmware path there is none — the kernel's T37 scene prints `provenance=image-constant-no-tpm-no-
//! verified-boot` on every boot for exactly that reason. Using that constant as a MAC key would look
//! stronger and be the same thing. So this is named for what it is.
//!
//! **SHA-512, per the estate crypto floor** (SHA-512 or above; SHA-256/384 refused). The digest width
//! is enforced by the TYPE — the caller passes a `fn(&[u8]) -> [u8; 64]` — so a 256-bit hash cannot be
//! slotted in. That this crate takes the function rather than a dependency on a hash crate keeps
//! `synthyrion_storage` dependency-light; the test file pins the framing against a digest computed by Python's
//! `hashlib`, which shares no code with this tree, so a caller passing something that is not SHA-512
//! would be caught there.

use alloc::vec::Vec;

/// The eight bytes every record starts with.
pub const MAGIC: [u8; 8] = *b"SYNTREC1";

/// Bytes a record adds around its payload: magic (8) + length (4) + digest (64).
pub const OVERHEAD: usize = 8 + 4 + 64;

/// A 512-bit digest function. The kernel passes `synthyrion_crypto::sha512::sha512`.
pub type Sha512 = fn(&[u8]) -> [u8; 64];

/// Why a record was refused. Every variant names a different thing an operator would do something
/// different about, which is why they are not folded into one `Invalid`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordError {
    /// Shorter than a record with an empty payload — not a record at all.
    TooShort,
    /// Does not start with [`MAGIC`] — some other file, or corruption in the first bytes.
    BadMagic,
    /// The length field and the actual size disagree — truncated, extended, or a lying header.
    LengthMismatch,
    /// Well-formed, and the digest does not match: the bytes are not the ones that were sealed.
    DigestMismatch,
    /// A payload or domain too long for the 32-bit length field. Refused at seal time.
    TooLong,
}

impl RecordError {
    /// A stable kebab-case name for logs and serial markers.
    pub fn name(self) -> &'static str {
        match self {
            RecordError::TooShort => "too-short",
            RecordError::BadMagic => "bad-magic",
            RecordError::LengthMismatch => "length-mismatch",
            RecordError::DigestMismatch => "digest-mismatch",
            RecordError::TooLong => "too-long",
        }
    }
}

/// A record that opened: its payload, and the digest that sealed it (for display, and for chaining the
/// next record to this one).
#[derive(Debug, PartialEq, Eq)]
pub struct Opened<'a> {
    pub payload: &'a [u8],
    pub digest: [u8; 64],
}

fn digest(domain: &[u8], header: &[u8; 12], payload: &[u8], sha512: Sha512) -> Result<[u8; 64], RecordError> {
    let dl = u32::try_from(domain.len()).map_err(|_| RecordError::TooLong)?;
    let mut m = Vec::with_capacity(4 + domain.len() + 12 + payload.len());
    m.extend_from_slice(&dl.to_le_bytes());
    m.extend_from_slice(domain);
    m.extend_from_slice(header);
    m.extend_from_slice(payload);
    Ok(sha512(&m))
}

/// Seal `payload` for `domain`.
pub fn seal(domain: &[u8], payload: &[u8], sha512: Sha512) -> Result<Vec<u8>, RecordError> {
    let n = u32::try_from(payload.len()).map_err(|_| RecordError::TooLong)?;
    let mut header = [0u8; 12];
    header[..8].copy_from_slice(&MAGIC);
    header[8..].copy_from_slice(&n.to_le_bytes());
    let d = digest(domain, &header, payload, sha512)?;
    let mut out = Vec::with_capacity(OVERHEAD + payload.len());
    out.extend_from_slice(&header);
    out.extend_from_slice(payload);
    out.extend_from_slice(&d);
    Ok(out)
}

/// Open a record sealed for `domain`, refusing anything that is not exactly such a record.
///
/// The checks run cheapest-first, and every one of them runs before the payload is handed back — there
/// is no path that returns bytes without the digest having been recomputed and compared.
pub fn open<'a>(domain: &[u8], bytes: &'a [u8], sha512: Sha512) -> Result<Opened<'a>, RecordError> {
    if bytes.len() < OVERHEAD {
        return Err(RecordError::TooShort);
    }
    if bytes[..8] != MAGIC {
        return Err(RecordError::BadMagic);
    }
    let n = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as usize;
    // `n` comes off the disk; the addition is checked so a hostile 0xFFFF_FFFF cannot wrap on a 32-bit
    // target into a length that matches.
    if OVERHEAD.checked_add(n) != Some(bytes.len()) {
        return Err(RecordError::LengthMismatch);
    }
    let mut header = [0u8; 12];
    header.copy_from_slice(&bytes[..12]);
    let payload = &bytes[12..12 + n];
    let stored = &bytes[12 + n..];
    let want = digest(domain, &header, payload, sha512)?;
    // Constant-time compare. Nothing here is secret, so this is not a side-channel defence; it is the
    // comparison that cannot be "optimised" into one that stops at the first difference and then be
    // copied somewhere that IS secret.
    let diff = want.iter().zip(stored).fold(0u8, |acc, (a, b)| acc | (a ^ b));
    if diff != 0 {
        return Err(RecordError::DigestMismatch);
    }
    Ok(Opened { payload, digest: want })
}

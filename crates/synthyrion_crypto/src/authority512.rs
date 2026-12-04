// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! AUTHORITY512: a per-boot 64-byte capability authority for the bring-up scenario kernels that have no hardware
//! entropy instruction (the ARM and RISC-V images; CRYPTO-CONSTKEY-ZERO-1 U21).
//!
//! ```text
//! k_extract = SHAKE256("synthyrion/authority512/v1/extract" || len(seed) || seed || n || counters...)[..64]   512-bit
//! k_domain  = SHAKE256("synthyrion/authority512/v1/domain"  || len(label) || label)[..64]                      512-bit
//! authority = HMAC-SHA-512(key = k_extract, msg = k_domain || label)
//! ```
//!
//! Two 512-bit keys, no hybrid, no constant: the only inputs are what the image is handed at boot (`seed`, the device tree's
//! `/chosen/rng-seed` when the firmware gave one) and what it reads (`counters`, timer-counter readings). Distinct `label`s give
//! unrelated authorities from one boot's inputs, so scenes never share a key.
//!
//! HONEST LIMIT: with an EMPTY `seed` the result varies per boot but is only as unpredictable as the counters (it is not
//! entropy and is not a security boundary); the caller says which case it is in ([`Source`]) and the boot log prints it.
//! With a firmware `rng-seed` it is as strong as that seed (the firmware's randomness, up to 512 bits of it are absorbed).

use crate::keccak::Xof;
use crate::zeroize::zeroize;

/// Where a derived authority's unpredictability came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    /// The firmware's device-tree `rng-seed` was mixed in.
    FirmwareSeed,
    /// No seed: timer-counter readings only (varies per boot; NOT entropy, NOT a security boundary).
    CountersOnly,
}

/// Which [`Source`] a `seed` slice means.
pub fn source_of(seed: &[u8]) -> Source {
    if seed.is_empty() { Source::CountersOnly } else { Source::FirmwareSeed }
}

/// Derive the 64-byte authority for `label` (see the module docs).
pub fn derive(label: &[u8], seed: &[u8], counters: &[u64]) -> [u8; 64] {
    let mut k_extract = [0u8; 64];
    let mut x = Xof::shake256();
    x.absorb(b"synt/authority512/v1/extract");
    x.absorb(&(seed.len() as u64).to_le_bytes());
    x.absorb(seed);
    x.absorb(&(counters.len() as u64).to_le_bytes());
    for c in counters {
        x.absorb(&c.to_le_bytes());
    }
    x.squeeze(&mut k_extract);

    let mut k_domain = [0u8; 64];
    let mut d = Xof::shake256();
    d.absorb(b"synt/authority512/v1/domain");
    d.absorb(&(label.len() as u64).to_le_bytes());
    d.absorb(label);
    d.squeeze(&mut k_domain);

    let mut msg = [0u8; 64 + 64];
    let take = label.len().min(64);
    msg[..64].copy_from_slice(&k_domain);
    msg[64..64 + take].copy_from_slice(&label[..take]);
    let out = crate::hmac_sha512(&k_extract, &msg[..64 + take]);
    zeroize(&mut k_extract);
    zeroize(&mut k_domain);
    zeroize(&mut msg);
    out
}

/// SEED-FAILCLOSED-1 (coordinator ruling 2026-11-21, inverted: SAFE BY DEFAULT): an authority whose only source is timer counters is REFUSED unless the
/// build explicitly opted out (feature `allow_counter_only` of an image crate, a test or QEMU build). A forgotten flag refuses; it never ships weak.
/// `Ok(source)` = the authority may be used (an opted-out build with `CountersOnly` is allowed, with the boot warning line naming the opt-out);
/// `Err(CounterOnlyRefused)` = refuse: the caller must NOT start the scene or authority, and prints a clear line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CounterOnlyRefused;

/// Decide whether an authority with `source` may be used. `allow_counter_only` is the build's explicit opt-out (false in every default build).
pub fn admit(allow_counter_only: bool, source: Source) -> Result<Source, CounterOnlyRefused> {
    match (allow_counter_only, source) {
        (false, Source::CountersOnly) => Err(CounterOnlyRefused),
        _ => Ok(source),
    }
}

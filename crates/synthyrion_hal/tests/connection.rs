// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_hal` wired to `synthyrion_crypto`. The HAL is the sovereign OS's only unsafe surface;
//! among its duties is supplying hardware entropy/timing. This proves the composition — a timestamp counter
//! reading seeds a crypto hash, and CPUID feature discovery returns real data — the hardware layer feeding
//! the pure crypto layer above it.

use synthyrion_crypto::sha512::sha512;
use synthyrion_hal::{cpuid, tsc};

#[test]
fn hardware_timing_and_features_feed_the_crypto_layer() {
    // Two TSC reads advance (monotonic timestamp), and hashing the reading yields a 32-byte digest.
    let t1 = tsc();
    let t2 = tsc();
    assert!(t2 >= t1, "the timestamp counter is monotonic");
    // SHA-512, not SHA-256 — the hash here is only a byte generator, but a test is the most-copied
    // code in a crate and the crypto floor is lowered by EXAMPLE before it is lowered by decision.
    let seed = sha512(&t1.to_le_bytes());
    assert_eq!(seed.len(), 64, "the HAL reading seeds a 512-bit crypto digest");
    // The width assertion above passes for any fixed-size array, so it cannot on its own show the HAL
    // reading REACHED the hash. This can: a different TSC value must produce a different digest.
    assert_ne!(seed, sha512(&t1.wrapping_add(1).to_le_bytes()), "the digest depends on the HAL reading");

    // CPUID leaf 0 returns the vendor identification (non-zero on any real/emulated x86-64).
    let (_max_leaf, ebx, _ecx, edx) = cpuid(0, 0);
    assert!(ebx != 0 || edx != 0, "CPUID returned vendor information");
}

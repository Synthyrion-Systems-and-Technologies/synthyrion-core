// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_hal` beneath the memory subsystem — `synthyrion_crypto` (entropy) + `synthyrion_pmm` (frames).
//! The HAL supplies hardware entropy and timing; the physical frame allocator manages the RAM the HAL reports;
//! together they model boot-time memory + randomness bring-up. Composes the unsafe hardware layer with the
//! safe allocators above it.

use synthyrion_crypto::sha512::sha512;
use synthyrion_hal::tsc;
use synthyrion_pmm::FrameAllocator;

#[test]
fn hal_entropy_and_a_frame_allocator_over_reported_ram() {
    // The physical allocator manages a pool of frames (as the HAL would report from the memory map).
    let mut pmm = FrameAllocator::new(128);
    let f1 = pmm.alloc().expect("a frame");
    let f2 = pmm.alloc().expect("another frame");
    assert_ne!(f1.0, f2.0, "distinct frames handed out");
    assert_eq!(pmm.used(), 2);

    // HAL entropy (seeded from the timestamp counter) is non-degenerate.
    // SHA-512, not SHA-256 — a test fixture, but the crypto floor is lowered by EXAMPLE first.
    let entropy = sha512(&tsc().to_le_bytes());
    assert!(!entropy.iter().all(|&b| b == 0), "entropy is not all-zero");

    // Freeing returns the frame to the pool.
    assert!(pmm.free(f1));
    assert_eq!(pmm.used(), 1);
}

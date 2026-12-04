// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The per-boot capability authority of this image's scenario kernels (CRYPTO-CONSTKEY-ZERO-1 U21).
//!
//! No compiled-in constant: `note_dtb` takes the device tree's `/chosen/rng-seed` (up to 512 bits, when the firmware gave one) and
//! `authority512(label)` mixes it with the physical counter readings through `synthyrion_crypto::authority512` (SHAKE256 extract + HMAC-SHA-512,
//! two 512-bit keys). Every scene passes its own label, so scenes never share a key. With no `rng-seed` the result varies per boot
//! but is counter-only and says so (A32-AUTH source=counter-only): it is NOT entropy and NOT a security boundary.

use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

const SEED_MAX: usize = 64;
static SEED: [AtomicU64; SEED_MAX / 8] = [const { AtomicU64::new(0) }; SEED_MAX / 8];
static SEED_LEN: AtomicUsize = AtomicUsize::new(0);
static NONCE: AtomicU64 = AtomicU64::new(0);

/// Remember the firmware's `rng-seed` (the first 64 bytes of it) from the parsed device tree. Called once, early.
#[allow(dead_code)]
pub fn note_dtb(fdt: &synthyrion_fdt::Fdt<'_>) {
    // PROOF ONLY (feature plant_no_seed, never shipped): the firmware seed is ignored, so the source is counter-only.
    if cfg!(feature = "plant_no_seed") {
        return;
    }
    let seed = match fdt.child_prop(b"chosen", b"rng-seed") {
        Ok(Some(s)) => s,
        _ => &[],
    };
    let n = seed.len().min(SEED_MAX);
    for (i, w) in SEED.iter().enumerate() {
        let mut b = [0u8; 8];
        for (j, byte) in b.iter_mut().enumerate() {
            if let Some(v) = seed.get(i.saturating_mul(8).saturating_add(j)).filter(|_| i.saturating_mul(8).saturating_add(j) < n) {
                *byte = *v;
            }
        }
        w.store(u64::from_le_bytes(b), Ordering::SeqCst);
    }
    SEED_LEN.store(n, Ordering::SeqCst);
}

/// True only in a build that explicitly allows a counter-only authority (feature `allow_counter_only`: a test or QEMU build). Named in the boot AUTH line.
#[allow(dead_code)]
pub fn opted_out() -> bool {
    cfg!(feature = "allow_counter_only")
}

/// Which source the authorities of this boot have.
#[allow(dead_code)]
pub fn source() -> synthyrion_crypto::authority512::Source {
    let mut seed = [0u8; SEED_MAX];
    let n = read_seed(&mut seed);
    synthyrion_crypto::authority512::source_of(&seed[..n])
}

fn read_seed(out: &mut [u8; SEED_MAX]) -> usize {
    for (i, w) in SEED.iter().enumerate() {
        let b = w.load(Ordering::SeqCst).to_le_bytes();
        for (j, byte) in b.iter().enumerate() {
            if let Some(slot) = out.get_mut(i.saturating_mul(8).saturating_add(j)) {
                *slot = *byte;
            }
        }
    }
    SEED_LEN.load(Ordering::SeqCst).min(SEED_MAX)
}

/// A fresh 64-byte authority for the scene `label` (distinct per label and per call).
pub fn authority512(label: &[u8]) -> [u8; 64] {
    // SEED-FAILCLOSED-1 (safe by default): no scene starts on a counter-only authority unless this build opted out (feature allow_counter_only).
    if synthyrion_crypto::authority512::admit(opted_out(), source()).is_err() {
        crate::puts("A32-AUTH REFUSED: counter-only authority (no firmware rng-seed) and this build did not opt out (allow_counter_only); the scene does not start\n");
        crate::halt();
    }
    let mut seed = [0u8; SEED_MAX];
    let n = read_seed(&mut seed);
    let nonce = NONCE.fetch_add(1, Ordering::SeqCst);
    let counters = [crate::mrs_cntpct(), nonce];
    let out = synthyrion_crypto::authority512::derive(label, &seed[..n], &counters);
    synthyrion_crypto::zeroize::zeroize(&mut seed);
    out
}

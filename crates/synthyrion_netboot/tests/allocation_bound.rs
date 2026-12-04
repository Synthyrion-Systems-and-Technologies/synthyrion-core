// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **THE BOUND ON [`synthyrion_netboot::MAX_VERIFY_ATTEMPTS`] IS A MEASUREMENT, NOT A GUESS.**
//!
//! Closing the netboot authenticity defect puts a lattice signature verification on a path a remote
//! peer can drive. That is a new cost, and the receiver's heap is a BUMP allocator that never frees
//! (`kernel_legacy/src/main.rs`, `BumpAlloc` over `[0x40_0000, 0x140_0000)` = 16 MiB). The attacker
//! controls the staged bytes, so they can always make the cheap SHA-512 pre-filter pass and reach
//! the verifier. Without a cap that is a remote memory-exhaustion primitive against a box whose
//! `panic = "abort"`.
//!
//! For a bump allocator the number that matters is **CUMULATIVE bytes allocated**, not peak live
//! bytes — nothing is ever returned, so every allocation is permanent. `System` frees, so this file
//! records both and reasons from the cumulative figure.
//!
//! The pattern (thread-local counters behind a `System`-forwarding `GlobalAlloc`) is
//! `synthyrion_storage/tests/allocation_bound.rs`'s, for the reason recorded there: `#[test]` functions
//! run concurrently and a process-global high-water mark measures whatever the other thread happened
//! to be doing.

use synthyrion_netboot::{Receiver, Verdict, CTX, MAX_VERIFY_ATTEMPTS, PK_LEN, SIG_CHUNK, SIG_CHUNKS};

// **MIGRATED TO THE ONE DECLARED SHIM, Q13, 2026-08-17**, and this file is the one the migration had
// to be careful with.
//
// The 50 lines that used to sit here were five `unsafe` sites in a crate that is not on
// `UNSAFE_ALLOWED`. The shim now lives once, in `synthyrion_testalloc`, which IS declared, and the line
// below installs it holding no `unsafe` of its own.
//
// **WHY THIS FILE WAS THE RISK — the three copies were NOT byte-for-byte identical.** Every
// description in the tree called them that. Measured, they had three different digests, and THIS
// file's was the substantive divergence: it carried a THIRD counter, `TOTAL`, that neither sibling
// had, because the receiver's heap is a BUMP allocator that never frees, so the number that matters
// here is CUMULATIVE bytes allocated and not the high-water mark. A migration that had believed the
// "identical" claim would have replaced this file with a two-counter instrument and silently deleted
// the only figure the headroom assertion below reads.
//
// Nothing was lost, because the shared engine already reports both:
//
//   * the siblings' `PEAK`  is `synthyrion_testalloc::Counts::peak_live_bytes`
//   * this file's `TOTAL`   is `synthyrion_testalloc::Counts::bytes_allocated`
//
// Both are per-thread, for the reason recorded above and proven against this exact shim in
// `synthyrion_testalloc/tests/shim_installed.rs`. The figures are UNCHANGED by the migration: peak-live
// 83,136 B and cumulative 83,136 B for one ML-DSA-87 verification, before and after.
#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

/// The receiver's bump heap: `HEAP_START = 0x40_0000` .. `HEAP_END = 0x140_0000` in
/// `kernel_legacy/src/main.rs`. Kept here so the headroom assertion below names a real number rather
/// than an assumption.
const KERNEL_BUMP_HEAP: usize = 0x140_0000 - 0x40_0000; // 16 MiB

fn keypair(seed: u8) -> ([u8; PK_LEN], Vec<u8>) {
    let (pk, sk) = synthyrion_mldsa::keygen_internal(&[seed; 32]);
    let mut a = [0u8; PK_LEN];
    a.copy_from_slice(&pk);
    (a, sk)
}

/// The SHIPPING digest, not a local copy of it.
///
/// This WAS a local `sha512(image)[..32]`, and on 2026-08-22 — when the protocol moved to SHA3-512 —
/// it became the fifth independent implementation of one hash choice and the only one left behind.
/// It failed loudly (`left: DigestMismatch, right: Accept`) rather than passing against itself,
/// which is the only reason a half-landed migration was visible at all. Calling
/// `synthyrion_netboot::wire_digest` means there is nothing here that CAN drift.
fn digest32(image: &[u8]) -> [u8; 32] {
    synthyrion_netboot::wire_digest(image)
}

#[test]
fn one_verification_costs_what_the_budget_assumes() {
    let image = vec![0xA5u8; 96 * 1024]; // a realistic kernel image size
    let (pk, sk) = keypair(1);
    let anchors = [pk, [0u8; PK_LEN]];
    let sig = synthyrion_mldsa::sign(&sk, &synthyrion_netboot::signed_preimage(&image), CTX, &[0u8; 32]).unwrap();

    let mut rx = Receiver::new();
    for k in 0..SIG_CHUNKS {
        let s = k * SIG_CHUNK;
        assert!(rx.on_sig_chunk(k, &sig[s..s + synthyrion_netboot::chunk_len(k)]));
    }

    // `digest32` stays INSIDE the measured scope because it was inside it before: it was evaluated
    // as an argument after `reset()` and before the counters were read. Moving it out would quietly
    // shrink the measured cost.
    let (v, counts) = synthyrion_testalloc::measure(|| rx.decide(&anchors, &image, image.len(), &digest32(&image)));
    let (p, t) = (counts.peak_live_bytes as usize, counts.bytes_allocated as usize);
    assert_eq!(v, Verdict::Accept);

    // The figures this run measured are printed so a future change that moves them is visible in the
    // test log, not just in a pass/fail bit. Run with `--nocapture` to see them.
    println!("one ML-DSA-87 netboot verification: peak-live {p} B, cumulative {t} B");

    // Headroom: the WHOLE budget must fit in the receiver's bump heap with room to spare, because
    // nothing else on that heap is ever freed either. Half the heap is the line.
    let worst = t.saturating_mul(MAX_VERIFY_ATTEMPTS as usize);
    assert!(
        worst < KERNEL_BUMP_HEAP / 2,
        "MAX_VERIFY_ATTEMPTS={MAX_VERIFY_ATTEMPTS} x {t} B = {worst} B does not leave half of the \
         {KERNEL_BUMP_HEAP} B kernel bump heap free; lower the cap or raise the heap"
    );
    assert!(p > 0, "the counting allocator saw nothing -- the measurement is not measuring");
}

/// The refusal paths that run before the verifier must not allocate at all, or an attacker gets the
/// exhaustion primitive back through the cheap door.
#[test]
fn refusals_before_the_verifier_allocate_nothing() {
    let image = vec![0x5Au8; 4096];
    let (pk, _) = keypair(2);
    let anchors = [pk, [0u8; PK_LEN]];
    let empty_anchors = [[0u8; PK_LEN], [0u8; PK_LEN]];
    let mut rx = Receiver::new(); // the one allocation, made at construction

    for (label, verdict) in [
        (("no signature", Verdict::NoSignature), {
            let (v, c) = synthyrion_testalloc::measure(|| rx.decide(&anchors, &image, image.len(), &digest32(&image)));
            // `bytes_allocated` is the cumulative figure the local `TOTAL` counter used to report,
            // and it is the one that matters against a bump heap. `allocs` is a strictly stronger
            // second check the local instrument could not make: a zero-byte allocation is still an
            // allocation, and on a bump allocator it still moves the pointer.
            assert_eq!(c.bytes_allocated, 0, "NoSignature path allocated: {c}");
            assert_eq!(c.allocs, 0, "NoSignature path allocated: {c}");
            v
        }),
        (("digest mismatch", Verdict::DigestMismatch), {
            let (v, c) = synthyrion_testalloc::measure(|| rx.decide(&anchors, &image, image.len(), &[0u8; 32]));
            // `bytes_allocated` is the cumulative figure the local `TOTAL` counter used to report,
            // and it is the one that matters against a bump heap. `allocs` is a strictly stronger
            // second check the local instrument could not make: a zero-byte allocation is still an
            // allocation, and on a bump allocator it still moves the pointer.
            assert_eq!(c.bytes_allocated, 0, "DigestMismatch path allocated: {c}");
            assert_eq!(c.allocs, 0, "DigestMismatch path allocated: {c}");
            v
        }),
        (("no anchor", Verdict::NoAnchor), {
            let (v, c) = synthyrion_testalloc::measure(|| rx.decide(&empty_anchors, &image, image.len(), &digest32(&image)));
            // `bytes_allocated` is the cumulative figure the local `TOTAL` counter used to report,
            // and it is the one that matters against a bump heap. `allocs` is a strictly stronger
            // second check the local instrument could not make: a zero-byte allocation is still an
            // allocation, and on a bump allocator it still moves the pointer.
            assert_eq!(c.bytes_allocated, 0, "NoAnchor path allocated: {c}");
            assert_eq!(c.allocs, 0, "NoAnchor path allocated: {c}");
            v
        }),
        (("bad length", Verdict::BadLength), {
            let (v, c) = synthyrion_testalloc::measure(|| rx.decide(&anchors, &[], 0, &[0u8; 32]));
            // `bytes_allocated` is the cumulative figure the local `TOTAL` counter used to report,
            // and it is the one that matters against a bump heap. `allocs` is a strictly stronger
            // second check the local instrument could not make: a zero-byte allocation is still an
            // allocation, and on a bump allocator it still moves the pointer.
            assert_eq!(c.bytes_allocated, 0, "BadLength path allocated: {c}");
            assert_eq!(c.allocs, 0, "BadLength path allocated: {c}");
            v
        }),
    ] {
        // NOT `assert_ne!(verdict, Accept)`. That is the weak form and it is how this test survived
        // a wrong digest: every one of these four labels collapsed to DigestMismatch, and
        // DigestMismatch is also not Accept, so four distinct refusal paths were being checked by a
        // predicate that could not tell them apart. The label now has to be TRUE.
        let (label, want) = label;
        assert_eq!(verdict, want, "{label} must refuse with its own verdict, not merely refuse");
    }
    assert_eq!(rx.attempts(), 0, "no budget may be spent by a pre-verifier refusal");
}

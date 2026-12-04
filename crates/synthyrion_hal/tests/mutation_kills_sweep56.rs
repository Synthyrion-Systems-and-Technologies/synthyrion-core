// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — the two `synthyrion_hal` survivors of the §16 mutation sweep.
//!
//! # These two were NOT ordinary fixture gaps. They were UNREACHABLE THROUGH THEIR OWN GUARD.
//!
//! Counted before anything was written: **19 tests** (6 unit + 9 `hal_proofs.rs` + 2 `proofs.rs` +
//! 1 `connection.rs` + 1 `grouping.rs`). **0 of 19** name `VIRTIO_VENDOR_ID`,
//! `VIRTIO_GPU_DEVICE_ID`, `virtio_gpu_open` or `demo_own_gdt` — and, unlike every other survivor
//! examined in this sweep, **writing a test would not have been enough.**
//!
//! | site | the value it decides came from | why no hosted test could reach it |
//! |---|---|---|
//! | `lib.rs:1700` `read_msr(MSR_STAR) == syscall_star()` | `rdmsr` | a ring-0 privileged instruction; faults under `cargo test` |
//! | `lib.rs:3303` the virtio-gpu id match | `PciConfigIo::read32` | `out dx, eax` / `in eax, dx` on ports 0xCF8/0xCFC — likewise ring-0 |
//!
//! Both predicates were written INLINE, fused to their acquisition. A rule whose only input is a
//! privileged instruction is not under-tested — it is a rule that **cannot be exercised through its
//! own interface**, which is the defect shape this tree has now catalogued two dozen times, and the
//! reason both operators survived every mutation of them.
//!
//! # What changed in `src/`, and why it is the smallest change that closes it
//!
//! The DECISION was split from the ACQUISITION. `is_virtio_gpu(id: u32)` and
//! `star_readback_matches(read_back: u64)` are the same expressions, now named, `const`/pure, and
//! taking their input as an argument. The boot path is byte-identical in behaviour — it reads the
//! MSR / the config dword exactly as before and passes the value in — so nothing about the ring-0
//! sequence, its ordering, or its safety argument moved. What moved is that the rule can now be
//! asked a question without a CPU in ring 0.
//!
//! This is recorded as a **code change**, not merely a test: the surviving mutations could not have
//! been killed without it.

#![cfg(target_arch = "x86_64")]

use synthyrion_hal::{is_virtio_gpu, star_readback_matches, VIRTIO_GPU_DEVICE_ID, VIRTIO_VENDOR_ID};

/// The virtio-gpu identity is BOTH halves of the config dword, in the PCI-defined order.
///
/// # What each conjunct buys, and what the mutations do
///
/// * `vendor == 0x1AF4` weakened away — every device at the right *device* id matches, including
///   any other vendor that happens to use 0x1050. The driver would then program a foreign device's
///   registers as if they were virtio's.
/// * `device == 0x1050` weakened away — every virtio device on the bus matches: the net card, the
///   block device, the console. `virtio_gpu_open` would drive the NIC as a display.
/// * the `&&` weakened to `||` — either half alone suffices, which is both failures at once.
///
/// The halves are asserted SEPARATELY (each present without the other must NOT match), because a
/// test that only checked the fully-correct id passes under `||` — the whole point of a conjunction
/// mutation is that the true case stays true.
///
/// The byte ORDER is asserted too. `(id & 0xFFFF)` is the vendor and `(id >> 16)` is the device; the
/// swapped implementation is a distinct, plausible bug that agrees with this predicate on nothing
/// but a hypothetical device whose two ids are equal — so the swapped dword is given its own case.
#[test]
fn a_virtio_gpu_is_identified_by_both_halves_of_its_config_dword_in_the_right_order() {
    // The real thing: vendor in the LOW half, device in the HIGH half.
    let real = u32::from(VIRTIO_VENDOR_ID) | (u32::from(VIRTIO_GPU_DEVICE_ID) << 16);
    assert!(
        is_virtio_gpu(real),
        "the genuine virtio-gpu id 0x{real:08X} must match — without this the refusals below are \
         satisfied by a predicate that is constantly false and the GPU is never found at all"
    );

    // ── vendor right, device wrong: another virtio device (0x1041 = virtio-net) ──────────────────
    let virtio_net = u32::from(VIRTIO_VENDOR_ID) | (0x1041u32 << 16);
    assert!(
        !is_virtio_gpu(virtio_net),
        "virtio-NET carries the same vendor id. Matching it would have `virtio_gpu_open` reset and \
         program the network card as a display"
    );

    // ── device right, vendor wrong ───────────────────────────────────────────────────────────────
    let foreign_vendor = 0x1234u32 | (u32::from(VIRTIO_GPU_DEVICE_ID) << 16);
    assert!(
        !is_virtio_gpu(foreign_vendor),
        "a foreign vendor that happens to use device id 0x1050 is not a virtio-gpu"
    );

    // ── both wrong ───────────────────────────────────────────────────────────────────────────────
    assert!(!is_virtio_gpu(0x1234_5678), "an unrelated device matches nothing");

    // ── the SWAPPED dword: the halves in the other order ─────────────────────────────────────────
    let swapped = u32::from(VIRTIO_GPU_DEVICE_ID) | (u32::from(VIRTIO_VENDOR_ID) << 16);
    assert!(
        !is_virtio_gpu(swapped),
        "vendor is the LOW half and device the HIGH half. An implementation with them swapped \
         agrees with this one on the correct id being rejected/accepted only by accident; 0x{swapped:08X} \
         is the input that separates them"
    );

    // ── the absent-function sentinel ─────────────────────────────────────────────────────────────
    // The enumeration loop skips 0xFFFF_FFFF before ever calling this, but the predicate must not
    // depend on that: an all-ones dword is not a virtio-gpu on its own account.
    assert!(
        !is_virtio_gpu(0xFFFF_FFFF),
        "0xFFFF_FFFF is what the host bridge returns for an ABSENT function — it must never read as \
         a present device, with or without the caller's own skip"
    );
}

/// The STAR read-back must accept the value this kernel wrote and reject anything else.
///
/// # Why the negative half is the load-bearing one
///
/// The read-back exists because a silently-dropped MSR write turns the first `syscall` into a jump
/// through a garbage selector. Inverted to `!=`, the check reports `MISMATCH` on a correct write and
/// `OK` on a wrong one — the diagnostic inverted, which is worse than absent, because a boot log
/// reading `STAR read-back OK` is then positive evidence of the failure it was meant to detect.
///
/// Both halves, and the near-miss deliberately differs in ONE selector field rather than being
/// arbitrary: a comparison narrowed to some sub-field of STAR would accept it, and that narrowing
/// is the realistic wrong version.
#[test]
fn the_star_readback_accepts_only_the_value_this_kernel_wrote() {
    let expected = synthyrion_hal_arch::syscall_star();

    assert!(
        star_readback_matches(expected),
        "the value written must read back as a match — otherwise the boot log reports MISMATCH on \
         every correct boot and the check is noise"
    );

    // ── a dropped write: the MSR still holds its reset value ────────────────────────────────────
    assert!(
        !star_readback_matches(0),
        "a STAR of 0 is the dropped-write case this check exists to catch — `syscall` would load \
         CS=0 and the kernel would fault on its first system call"
    );

    // ── a near miss: the SYSRET selector base off by one entry ──────────────────────────────────
    // Differs from `expected` only in bits[63:48]. A comparison narrowed to the SYSCALL half
    // (bits[47:32]) accepts this, and that narrowing is the plausible wrong version — so the
    // near miss is chosen to separate the whole-register check from a field-wise one.
    let sysret_off_by_one = expected.wrapping_add(1u64 << 48);
    assert!(
        !star_readback_matches(sysret_off_by_one),
        "the SYSRET selector base is part of STAR and part of what must read back. 0x{sysret_off_by_one:016X} \
         differs from the written value only in bits[63:48], and a check that compared only the \
         SYSCALL half would call it OK"
    );

    // ── and the SYSCALL half, likewise ──────────────────────────────────────────────────────────
    let syscall_off_by_one = expected.wrapping_add(1u64 << 32);
    assert!(
        !star_readback_matches(syscall_off_by_one),
        "…and symmetrically for bits[47:32], so neither half can be the one silently ignored"
    );

    // ── the low 32 bits are compared too ─────────────────────────────────────────────────────────
    // This kernel writes them zero. A hypervisor that left something there is a real discrepancy.
    assert!(
        !star_readback_matches(expected | 0xDEAD_BEEF),
        "STAR's low 32 bits are compared as well — this kernel writes them zero, so anything else \
         is a discrepancy the read-back must report rather than mask away"
    );
}

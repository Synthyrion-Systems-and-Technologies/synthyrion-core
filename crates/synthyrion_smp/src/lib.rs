// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B15 -- x86 SMP: the logic half.** Everything here is pure (integers and byte slices) so a host `cargo test` can convict it; the parts that
//! touch the machine (INIT-SIPI-SIPI, the low-memory trampoline, the lock's data cell) are in `boot_uefi/src/smp.rs` and are proven in QEMU `-smp 4`.
//!
//! * [`madt`]   -- which CPUs the firmware says exist (ACPI MADT, type 0 xAPIC and type 9 x2APIC entries), parsed defensively: the table is firmware input.
//! * [`layout`] -- trampoline slot offsets, the SIPI vector for a page, and per-core stack carving that cannot overlap or run off the area.
//! * [`lock`]   -- a ticket lock (fair: cores are served in arrival order, so no core starves behind its neighbours) -- the big kernel lock.
//!
//! Design note (B15, matching seL4's own multicore approach): ONE big kernel lock around the whole kernel, taken on every kernel entry, so the
//! single-core transition model (and every proof about it) holds unchanged for the code that runs under the lock. Per-core data (current task,
//! idle stack) lives outside the lock and is indexed by core.
#![no_std]
#![forbid(unsafe_code)]
extern crate alloc;

pub mod colour;
pub mod coreidx;
pub mod layout;
pub mod leakage;
pub mod lock;
pub mod lockpath;
pub mod madt;
pub mod mce;
pub mod pvyield;
pub mod shootdown;
pub mod switchpad;
pub mod timeprot;
pub mod tpreport;
pub mod vmentry;

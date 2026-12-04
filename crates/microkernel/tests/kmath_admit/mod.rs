// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The admission grants the KERNEL-MATH test files spawn through (`kernel_math_sep.rs`, `kernel_math_live.rs`,
//! `kernel_math_ipc.rs`), defined once. The admission gate verifies an ML-DSA-87 signature per grant, so each grant
//! is minted ONCE per test binary and the same `&Admitted` is presented for every spawn.
#![allow(dead_code)] // each including binary uses the subset it needs

use std::sync::OnceLock;

use synthyrion_appreg::Admitted;

/// A grant whose disposition is "confine": the task is parked until placed in a box.
pub fn sandboxed() -> &'static Admitted {
    static A: OnceLock<Admitted> = OnceLock::new();
    A.get_or_init(|| Admitted::from_grant(synthyrion_admit::fixture::sandboxed()))
}

/// A first-party grant: the task runs unconfined, in the kernel's own address space.
pub fn first_party() -> &'static Admitted {
    static A: OnceLock<Admitted> = OnceLock::new();
    A.get_or_init(|| Admitted::from_grant(synthyrion_admit::fixture::first_party()))
}

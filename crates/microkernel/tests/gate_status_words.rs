// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! The gate's status words are ONE table: `microkernel::gate::st` is a re-export of `synthyrion_abi::def::status` (F29-CONTAIN-PREEMPT-1 added `BUSY` and found the old local copy had no pin).
//! A local copy of the numbers can drift silently from the ABI crate, so this test pins two things:
//!   1. `gate.rs` defines no local `st` module of constants (it re-exports); a scanner reads the source;
//!   2. the scanner itself CONVICTS a planted local copy (`BUSY = 14`), by test name: a check that cannot fail is not a check.
//! It also pins the values the kernel returns for the refusals this unit adds.

use synthyrion_abi::def::status;
use microkernel::gate_st as st;

/// Whether the source text declares a local module of status constants named `st`.
fn declares_local_status_copy(src: &str) -> bool {
    let mut lines = src.lines();
    while let Some(l) = lines.next() {
        let t = l.trim_start();
        if (t.starts_with("pub mod st {") || t.starts_with("mod st {") || t.starts_with("pub mod st{")) && !t.starts_with("//") {
            return true;
        }
    }
    false
}

#[test]
fn gate_rs_has_no_local_copy_of_the_status_words() {
    let src = include_str!("../src/gate.rs");
    assert!(!declares_local_status_copy(src), "gate.rs must re-export synthyrion_abi::def::status, not declare its own `st` constants");
    assert!(src.contains("pub use synthyrion_abi::def::status as st;"), "gate.rs re-exports the ABI table as `st`");
}

#[test]
fn the_scanner_convicts_a_planted_local_copy() {
    let planted = "pub mod st {\n    pub const OK: u64 = 0;\n    pub const BUSY: u64 = 14;\n}\n";
    assert!(declares_local_status_copy(planted), "a local `st` module with BUSY = 14 must be flagged");
    assert!(!declares_local_status_copy("pub use synthyrion_abi::def::status as st;\n// pub mod st { commented out }\n"), "a re-export and a comment are not a copy");
}

#[test]
fn the_kernel_status_words_are_the_abi_values() {
    // by identity of the re-export these cannot differ; the named values are what a task observes
    assert_eq!(st::BUSY, status::BUSY);
    assert_eq!(st::BUSY, 15);
    assert_eq!(st::DENIED, status::DENIED);
    assert_eq!(st::INVALID, status::INVALID);
    assert_eq!(st::LOOKUP, status::LOOKUP);
    assert_eq!(st::ALREADY_MAPPED, status::ALREADY_MAPPED);
    assert_eq!(st::MISSING_LEVEL, status::MISSING_LEVEL);
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-6: a whole crate as one unit. A module that says `crate::..` cannot be compiled alone, so before this every function in
//! such a file was UNREACHED; compiled as the crate's build compiles it, the checker sees all of them -- and a panic reached THROUGH a
//! `crate::` call must still be reported (the planted RED below).

use crate::loops::{classify_crate, FnResult, McFileReport};

/// A throw-away crate (own `[workspace]`, no dependencies) in the system temp dir.
fn crate_of(tag: &str, lib: &str, m: &str) -> McFileReport {
    let dir = std::env::temp_dir().join(format!("synthyrion_kmath_crate_{}_{}", tag, std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("Cargo.toml"), format!("[package]\nname = \"kmc_{tag}\"\nversion = \"0.0.1\"\nedition = \"2021\"\n\n[workspace]\n")).unwrap();
    std::fs::write(dir.join("src").join("lib.rs"), format!("#![forbid(unsafe_code)]\n#![allow(dead_code)]\nmod m;\n{lib}\n")).unwrap();
    std::fs::write(dir.join("src").join("m.rs"), m).unwrap();
    let r = classify_crate(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    r.unwrap_or_else(|e| panic!("{tag}: {e}"))
}

fn result<'a>(r: &'a McFileReport, leaf: &str) -> &'a FnResult {
    &r.functions.iter().find(|(n, _)| n.ends_with(&format!("::{leaf}")) || n == leaf).unwrap_or_else(|| panic!("no function {leaf} in {:?}", r.functions)).1
}


/// A function reaching a masked table access through `crate::m::get` -- both are measured, both are proven, nothing is blocked.
#[test]
fn a_crate_path_call_into_a_module_is_measured_and_proven() {
    let r = crate_of(
        "ok",
        "pub fn top(v: &[u8; 4]) -> u8 { crate::m::get(v, 7) }",
        "pub fn get(v: &[u8; 4], i: usize) -> u8 { v[i & 3] }\n",
    );
    assert!(result(&r, "get").panic_free_proven(), "{:?}", r.functions);
    assert!(result(&r, "top").panic_free_proven(), "{:?}", r.functions);
    assert!(r.blocked_callees.is_empty(), "{:?}", r.blocked_callees);
}

/// PLANTED RED: the module function indexes with no guard. It must be reported, and so must the caller that reaches it through `crate::`.
#[test]
fn a_panic_reached_through_a_crate_call_is_still_reported() {
    let r = crate_of(
        "red",
        "pub fn top(v: &[u8], i: usize) -> u8 { crate::m::bad(v, i) }",
        "pub fn bad(v: &[u8], i: usize) -> u8 { v[i] }\n",
    );
    assert!(!result(&r, "bad").panic_free_proven(), "{:?}", r.functions);
    assert!(
        r.blocked_callees.iter().any(|(caller, callee)| (caller.ends_with("::top") || caller == "top") && (callee.ends_with("::bad") || callee == "bad")),
        "the caller must be disclosed as calling a function that can panic: {:?}",
        r.blocked_callees
    );
}

/// A constant of another module is a NUMBER, not an unknown: `PAGE - 1` cannot underflow when `PAGE` is 4096.
#[test]
fn a_named_constant_of_another_module_is_resolved_from_its_source() {
    let r = crate_of(
        "const_ok",
        "pub fn mask(a: u64) -> u64 { a & (crate::m::PAGE - 1) }",
        "pub const PAGE: u64 = 1 << 12;\npub fn last(a: u64) -> u64 { PAGE - 1 + (a & 0) }\n",
    );
    assert!(result(&r, "mask").panic_free_proven(), "{:?}", r.functions);
    assert!(result(&r, "last").panic_free_proven(), "{:?}", r.functions);
}

/// PLANTED RED: resolving the constant must not manufacture a proof. `x + BIG` with `BIG = 255: u8` can still overflow; and a constant the
/// source declares twice (so the checker cannot know which) stays opaque.
#[test]
fn a_resolved_constant_does_not_manufacture_a_proof() {
    let r = crate_of(
        "const_red",
        "pub fn add(x: u8) -> u8 { x + crate::m::BIG }",
        "pub const BIG: u8 = 255;\n",
    );
    assert!(!result(&r, "add").panic_free_proven(), "{:?}", r.functions);
    let r = crate_of(
        "const_dup",
        "pub fn sub() -> u64 { crate::m::TWICE - 1 }",
        "#[cfg(any())]\npub const TWICE: u64 = 0;\n#[cfg(not(any()))]\npub const TWICE: u64 = 5;\n",
    );
    assert!(!result(&r, "sub").panic_free_proven(), "an ambiguous constant must stay opaque: {:?}", r.functions);
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **The `overflow-checks` canary — this crate's safety results depend on it being ON.**
//!
//! `synthyrion_verify::safety` documents its own findings as conditional on the build profile: *"Rust only
//! panics on arithmetic overflow when `debug-assertions` are on (the default for `cargo test`, off for
//! `--release`). Run these under `cargo test` or set `overflow-checks = true`, or integer overflow will
//! silently wrap instead of being reported."*
//!
//! That made the safety engine's overflow findings true under `cargo test` and **possibly false in the
//! shipped binary** — a measurement that cannot fail where it actually matters. `overflow-checks = true`
//! was added to the workspace `[profile.release]` on 2026-08-03 to close that gap.
//!
//! **A manifest line can be deleted by anyone, and nothing would go red.** This test is the guard: it
//! asserts the flag is genuinely armed *inside a release test binary*, rather than merely present in
//! `Cargo.toml`. It is the same lesson as the `#[cfg(panic = "abort")] compile_error!` in
//! `tools/synthyrion_suitectl/src/main.rs` — a profile setting that silently disarms a checker must fail
//! loudly when someone puts it back.
//!
//! **This canary was proven able to fail** (2026-08-03), which is the only reason it is trustworthy:
//!
//! ```text
//! $ cargo test --release -p synthyrion_verify --test ovcanary
//! test canary_bare_overflow_must_panic_in_release ... ok
//!
//! $ RUSTFLAGS="-C overflow-checks=off" cargo test --release -p synthyrion_verify --test ovcanary
//! panicked at ovcanary.rs: overflow-checks NOT armed: 250u8+10 = Ok(4)
//! test result: FAILED. 0 passed; 1 failed
//! ```
//!
//! Note it must test a **bare** operator. `wrapping_add` wraps regardless of profile, so a canary
//! written with `wrapping_*` would pass in both builds and detect nothing.

/// A bare `+` that overflows must panic in release, or this crate's overflow findings are unsound.
#[test]
fn canary_bare_overflow_must_panic_in_release() {
    // `black_box` prevents const-folding, so the addition genuinely happens at runtime rather than
    // being computed by the optimiser (which would reject it at compile time instead).
    let a: u8 = std::hint::black_box(250);
    let b: u8 = std::hint::black_box(10);

    let r = std::panic::catch_unwind(|| a + b);

    assert!(
        r.is_err(),
        "overflow-checks NOT armed: 250u8+10 = {:?} — `overflow-checks = true` is missing from \
         [profile.release] in the workspace Cargo.toml, and synthyrion_verify's overflow results are \
         silently unsound in release builds",
        r
    );
}

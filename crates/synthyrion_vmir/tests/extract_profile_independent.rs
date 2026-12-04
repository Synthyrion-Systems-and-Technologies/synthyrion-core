// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **TEST-OPT2-1: the MIR the analyses read does not depend on the build profile.**
//!
//! `extract_crate` runs `cargo rustc --lib -- --emit=mir` on a crate, and cargo applies the crate's DEV PROFILE to that rustc call. With `opt-level = 2` rustc emits MIR at mir-opt-level 2
//! (small callees inlined, blocks merged), so every analysis that reads this MIR (the WCET table, the census, the loop bounds) would silently see different function bodies the day a
//! profile raises the opt-level: the first opt-2 profile of the kernel crates lost 59 BOUNDED WCET entries this way. The extractor therefore ends its rustc arguments with `-C opt-level=0`.
//!
//! The same two-function crate is extracted under a dev profile of opt-level 0 and of opt-level 2 (each in its own scratch directory, so each has its own target) and the control-flow graphs
//! must be identical. The fixture is chosen so that opt-level 2 changes the MIR: `twice` calls the `#[inline]` function `step`, which the mir inliner folds into `twice` at opt-level 2.
//! Planted fault: the `-C opt-level=0` is dropped from the extractor -> the two extractions differ and this goes RED (a non-vacuity check below asserts the fixture DOES differ when compiled
//! directly at opt-level 2, so a fixture that no longer exercises the difference is refused by name rather than passing).

use synthyrion_vmir::invoke::{extract_crate, Extraction};
use synthyrion_vmir::Cfg;
use std::path::{Path, PathBuf};

const LIB: &str = "#![no_std]\n#[inline]\npub fn step(x: u32) -> u32 {\n    x.wrapping_add(1)\n}\npub fn twice(x: u32) -> u32 {\n    step(step(x)).wrapping_mul(2)\n}\n";

fn fixture(opt_level: u32) -> PathBuf {
    let root = std::env::temp_dir().join(format!("synthyrion_vmir_profile_fixture_{}_o{opt_level}", std::process::id())).join("crate");
    let _ = std::fs::remove_dir_all(root.parent().expect("parent"));
    std::fs::create_dir_all(root.join("src")).expect("scratch dir");
    std::fs::write(
        root.join("Cargo.toml"),
        format!("[package]\nname = \"profile_fixture\"\nversion = \"0.0.1\"\nedition = \"2021\"\n\n[workspace]\n\n[lib]\npath = \"src/lib.rs\"\n\n[profile.dev]\nopt-level = {opt_level}\n"),
    )
    .expect("manifest");
    std::fs::write(root.join("src").join("lib.rs"), LIB).expect("source");
    root
}

fn cfgs_of(dir: &Path) -> Vec<Cfg> {
    match extract_crate(dir) {
        Extraction::Ok { mut cfgs, .. } => {
            cfgs.sort_by(|a, b| a.name.cmp(&b.name));
            cfgs
        }
        other => panic!("extraction of {dir:?} did not succeed: {}", match other {
            Extraction::NoToolchain { detail } => detail,
            Extraction::DidNotCompile { stderr } => stderr,
            Extraction::Ok { .. } => String::new(),
        }),
    }
}

#[test]
fn the_extracted_mir_is_the_same_under_an_opt_level_0_and_an_opt_level_2_profile() {
    let (d0, d2) = (fixture(0), fixture(2));
    let (a, b) = (cfgs_of(&d0), cfgs_of(&d2));
    assert!(a.iter().any(|c| c.name.ends_with("twice")), "the fixture's `twice` was extracted: {:?}", a.iter().map(|c| &c.name).collect::<Vec<_>>());
    assert_eq!(a, b, "the control-flow graphs the analyses read must not depend on the profile's opt-level");
    for d in [d0, d2] {
        let _ = std::fs::remove_dir_all(d.parent().expect("parent"));
    }
}

/// The fixture is not vacuous: compiled DIRECTLY at opt-level 2 (no extractor, so nothing forces opt-level 0), rustc's MIR for `twice` differs from the opt-level 0 MIR.
#[test]
fn the_fixture_really_has_different_mir_at_opt_level_2() {
    let dir = std::env::temp_dir().join(format!("synthyrion_vmir_profile_direct_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("scratch dir");
    std::fs::write(dir.join("lib.rs"), LIB).expect("source");
    let mir_at = |opt: &str| -> String {
        let out = dir.join(format!("o{opt}"));
        std::fs::create_dir_all(&out).expect("out dir");
        let status = std::process::Command::new("rustc")
            .args(["--crate-type=lib", "--edition=2021", "--emit=mir", "-C"])
            .arg(format!("opt-level={opt}"))
            .arg("--out-dir")
            .arg(&out)
            .arg(dir.join("lib.rs"))
            .output()
            .expect("rustc runs");
        assert!(status.status.success(), "{}", String::from_utf8_lossy(&status.stderr));
        std::fs::read_to_string(out.join("lib.mir")).expect("mir written")
    };
    let (m0, m2) = (mir_at("0"), mir_at("2"));
    let _ = std::fs::remove_dir_all(&dir);
    assert_ne!(m0, m2, "opt-level 2 must change this fixture's MIR, or the profile-independence test above proves nothing");
}

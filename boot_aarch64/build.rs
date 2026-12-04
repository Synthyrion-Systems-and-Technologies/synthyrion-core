// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// B17: turn the microkernel's OWN scenario files (`crates/microkernel/tests/*.rs`) into code the bare-metal image runs, so there is ONE stored copy of every scenario and the
// aarch64 image runs exactly the assertions the host tests run. Each listed file becomes `pub mod <name> { ... }` with its `#[test]` attributes removed (the functions stay
// public) and the alloc prelude a `no_std` image lacks added after the file's inner attributes; the list of scenario functions is emitted as `SCENARIOS`.
//
// The extraction itself is `scen_extract.rs` (SCEN-EXTRACT-1), `include!`d here and by the host guard test `crates/microkernel/tests/scen_embed_std_free.rs`, so the guard reads
// exactly what the images are built from: items behind `#[cfg(not(target_os = "none"))]` and tests marked `// SYNTHYRION-HOST-ONLY: <reason>` are not embedded.
use std::fmt::Write as _;
use std::path::PathBuf;

include!("scen_extract.rs");

/// The scenario files to run, relative to `crates/microkernel/tests`.
const FILES: &[&str] = &["kernel_ipc.rs", "sel4_equiv.rs"];

fn main() {
    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let tests = manifest.join("..").join("crates").join("microkernel").join("tests");
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("scen_gen.rs");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=scen_extract.rs");
    println!("cargo:rerun-if-changed=link.ld");
    let mut src = String::new();
    let mut list = String::new();
    for f in FILES {
        let path = tests.join(f);
        println!("cargo:rerun-if-changed={}", path.display());
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
        let modname = f.trim_end_matches(".rs");
        let ex = extract(modname, &text);
        assert!(ex.problems.is_empty(), "{f}: {}", ex.problems.join("; "));
        src.push_str(&ex.module);
        for n in &ex.names {
            let _ = writeln!(list, "    (\"{modname}::{n}\", {modname}::{n}),");
        }
    }
    let _ = write!(src, "pub const SCENARIOS: &[(&str, fn())] = &[\n{list}];\n");
    std::fs::write(&out, src).unwrap();
}

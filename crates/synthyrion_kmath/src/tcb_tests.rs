// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
use super::*;

#[test]
fn path_deps_reads_runtime_sections_only() {
    let m = "[package]\nname = \"x\"\n[dependencies]\na = { path = \"../a\" }\nb = { version = \"1\" }\nc = { path = \"../c\", optional = true }\n[dev-dependencies]\nd = { path = \"../d\" }\n[target.'cfg(unix)'.dependencies]\ne = { path = \"../e\" }\n[build-dependencies]\nf = { path = \"../f\" }\n";
    assert_eq!(manifest_path_deps(m), vec!["../a".to_string(), "../c".to_string(), "../e".to_string()]);
}

#[test]
fn a_file_that_imports_its_crate_is_not_a_standalone_candidate() {
    assert!(standalone_candidate("use core::fmt;\nuse alloc::vec::Vec;\npub fn f() {}\n"));
    assert!(!standalone_candidate("use crate::x::Y;\n"));
    assert!(!standalone_candidate("use synthyrion_caps::Cap;\n"));
    assert!(!standalone_candidate("mod inner;\n"));
    assert!(!standalone_candidate("fn f() { super::g(); }\n"));
    assert!(!standalone_candidate("extern crate other;\n"));
    assert!(standalone_candidate("extern crate alloc;\n"));
}

#[test]
#[ignore = "walks the Forge's whole kernel workspace (boot crates and drivers) for the trusted computing base; the export holds only the core closure"]
fn the_closure_contains_the_kernel_and_what_it_pulls_in() {
    let names: Vec<String> = tcb_closure().into_iter().map(|c| c.name).collect();
    for want in ["microkernel", "kernel", "kernel_legacy", "boot_uefi", "synthyrion_caps", "synthyrion_abi", "synthyrion_hal", "synthyrion_hal_arch", "iommu", "synthyrion_driver", "synthyrion_pmm", "synthyrion_vmm"] {
        assert!(names.iter().any(|n| n == want), "{want} must be in the TCB closure: {names:?}");
    }
    // a crate only a TEST depends on is not in it
    assert!(!names.iter().any(|n| n == "synthyrion_kmath"), "synthyrion_kmath is a dev-style dependency of microkernel tests only");
}

#[test]
fn a_table_the_document_does_not_state_is_refused() {
    let row = TcbRow { name: "k".into(), files: 2, checked_files: 1, checked_fns: 3, proven: 2, induction: 0, blocked: 1, unreached_fns: 4, };
    assert_eq!(row.census_status(), "PARTIAL");
    let doc = tcb_lines(std::slice::from_ref(&row)).join("\n");
    assert!(tcb_verdict(std::slice::from_ref(&row), &doc).is_empty());
    assert!(!tcb_verdict(std::slice::from_ref(&row), "nothing").is_empty());
    let lie = doc.replace("proven=2", "proven=3");
    assert!(!tcb_verdict(std::slice::from_ref(&row), &lie).is_empty(), "a miscounted crate");
    let none = TcbRow { name: "z".into(), files: 1, checked_files: 0, checked_fns: 0, proven: 0, induction: 0, blocked: 0, unreached_fns: 9 };
    assert_eq!(none.census_status(), "NOT-AT-ALL");
}

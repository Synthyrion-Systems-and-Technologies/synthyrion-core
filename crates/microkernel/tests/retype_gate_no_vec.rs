// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! RETYPE-ENTRY-1 (coordinator 2026-11-27, F29 class B): the WCET registry entry `retype` names `cspace::Kernel::cs_retype`, the function the kernel GATE runs for RETYPE (selector 48, gate.rs).
//! The public `Kernel::retype` (the `Vec<SealedCap>` collector, a host/test convenience and the boot path) must therefore be reachable from NO gate or self-service source file: if one called it, the
//! entry would hide an allocating path. This test reads the gate and self-service sources and convicts any `.retype(` call by file name; the planted-call test proves the scan can fail.
#![forbid(unsafe_code)]

/// Every non-test source file of a gate or self-service path (selector rows, the ring serve, the ASID control path, self-heal).
const GATE_FILES: &[(&str, &str)] = &[
    ("gate.rs", include_str!("../src/gate.rs")),
    ("gate/asid_rows.rs", include_str!("../src/gate/asid_rows.rs")),
    ("gate/cnode_rows.rs", include_str!("../src/gate/cnode_rows.rs")),
    ("gate/io_rows.rs", include_str!("../src/gate/io_rows.rs")),
    ("gate/tcb_rows.rs", include_str!("../src/gate/tcb_rows.rs")),
    ("gate_driver.rs", include_str!("../src/gate_driver.rs")),
    ("gate_taskcfg.rs", include_str!("../src/gate_taskcfg.rs")),
    ("gate_virt.rs", include_str!("../src/gate_virt.rs")),
    ("gate_vspace.rs", include_str!("../src/gate_vspace.rs")),
    ("ring.rs", include_str!("../src/ring.rs")),
    ("asidcs.rs", include_str!("../src/asidcs.rs")),
    ("selfheal.rs", include_str!("../src/selfheal.rs")),
    ("selfheal_tick.rs", include_str!("../src/selfheal_tick.rs")),
    ("reserved.rs", include_str!("../src/reserved.rs")),
    ("inboxring.rs", include_str!("../src/inboxring.rs")),
    ("cspace/capheal.rs", include_str!("../src/cspace/capheal.rs")),
];

/// The files that call the Vec collector `.retype(` (code, not comments): `.retype_in(` and the other `retype_*` names do not match.
fn offenders(files: &[(&str, &str)]) -> Vec<String> {
    offenders_of(files, ".retype(")
}

/// The files that call `needle` (code, not comments).
fn offenders_of(files: &[(&str, &str)], needle: &str) -> Vec<String> {
    let mut v = Vec::new();
    for (name, src) in files {
        for (i, line) in src.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            if code.contains(needle) {
                v.push(format!("{name}:{}: {}", i + 1, line.trim()));
            }
        }
    }
    v
}

#[test]
fn no_gate_or_self_service_file_calls_the_vec_collector() {
    let o = offenders(GATE_FILES);
    assert!(o.is_empty(), "the gate-path registry entry `retype` (cs_retype) would hide these calls of the allocating Kernel::retype:\n{}", o.join("\n"));
}

/// PLANT: a gate file that calls `self.retype(` must be convicted, by name; a comment and `.retype_in(` must not be.
#[test]
fn a_planted_gate_call_of_the_vec_collector_is_convicted_by_name() {
    let planted = [("gate_planted.rs", "fn serve(&mut self) {\n    let made = self.retype(ut, kind, 1);\n}\n"), ("gate_ok.rs", "// self.retype(ut, kind, 1) in a comment\nlet m = self.retype_in(id, kind, 1);\n")];
    let o = offenders(&planted);
    assert_eq!(o.len(), 1, "exactly the planted call is convicted: {o:?}");
    assert!(o[0].starts_with("gate_planted.rs:2:"), "convicted by file and line: {o:?}");
}

/// U-B2 (coordinator ruling): `Kernel::untyped_descendants` (the exact, whole-subtree count: a known limit bounded by SUBTREE_MAX) and the sealed `Kernel::revoke_untyped_step` (selector 49 is NOT_WIRED;
/// the gate revokes through `cnode_revoke_step`) are HOST APIs: no gate or self-service source file reaches them.
#[test]
fn no_gate_or_self_service_file_reaches_the_host_only_descendant_count_or_the_sealed_revoke() {
    for needle in [".untyped_descendants(", ".revoke_untyped_step("] {
        let o = offenders_of(GATE_FILES, needle);
        assert!(o.is_empty(), "the gate path reaches the host-only `{needle}`:\n{}", o.join("\n"));
    }
}

/// PLANT: a planted gate call of either is convicted by file and line.
#[test]
fn a_planted_gate_call_of_a_host_only_api_is_convicted_by_name() {
    let planted = [("gate_planted.rs", "fn serve(&mut self) {\n    let n = self.untyped_descendants(&c);\n    let r = self.revoke_untyped_step(&c, 8);\n}\n")];
    assert_eq!(offenders_of(&planted, ".untyped_descendants(").len(), 1);
    assert_eq!(offenders_of(&planted, ".revoke_untyped_step(").len(), 1);
    assert!(offenders_of(&planted, ".untyped_descendants(")[0].starts_with("gate_planted.rs:2:"));
}

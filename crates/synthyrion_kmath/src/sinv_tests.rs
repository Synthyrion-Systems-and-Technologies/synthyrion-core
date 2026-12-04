// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests for [`crate::sinv`]: a struct invariant is a counted, proven premise -- and each way to break it is
//! a planted counter-example that must leave the dependent functions REPORTED.

use crate::loops::{classify_file, FnResult, McFileReport};

fn case(tag: &str, body: &str) -> McFileReport {
    let dir = std::env::temp_dir().join(format!("synthyrion_sinv_{}_{}", tag, std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join(format!("{tag}.rs"));
    std::fs::write(&f, format!("#![forbid(unsafe_code)]\n#![allow(dead_code)]\n{body}\n")).unwrap();
    let r = classify_file(&f);
    let _ = std::fs::remove_dir_all(&dir);
    r.unwrap_or_else(|e| panic!("{tag}: {e}"))
}

fn proven(r: &McFileReport, name: &str) -> bool {
    let (_, v) = r.functions.iter().find(|(n, _)| n.ends_with(name)).unwrap_or_else(|| panic!("no function {name}"));
    matches!(v, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. })
}

const RING: &str = "const N: usize = 8;\n#[derive(Clone, Copy)]\npub struct R { head: usize, tail: usize }\n";
const GAP: &str = "    pub fn gap(&self) -> usize { (self.tail + N - self.head) % N }\n";
const STEP: &str = "    pub fn step(&mut self) { self.head = (self.head + 1) % N; self.tail = (self.tail + 1) % N; }\n";
const NEW: &str = "    pub const fn new() -> R { R { head: 0, tail: 4 } }\n";

fn ring(extra: &str) -> String {
    format!("{RING}impl R {{\n{NEW}{STEP}{GAP}{extra}}}")
}

/// Constructors establish it, every write preserves it, so the reads are bounded and `gap` / `step` cannot
/// overflow -- and the premise is COUNTED, with the functions that needed it named.
#[test]
fn an_inductive_invariant_proves_the_reads_and_is_counted() {
    let r = case("ind_ok", &ring(""));
    assert!(proven(&r, "gap") && proven(&r, "step"), "{:?}", r.functions);
    assert!(
        r.fact_lines.iter().any(|l| l.starts_with("struct-invariant R: head <= 7") && l.contains("2 constructor site(s), 1 write site(s)")),
        "{:?}",
        r.fact_lines
    );
    assert!(r.fact_dependent.iter().any(|n| n.ends_with("gap")), "{:?}", r.fact_dependent);
}

/// PLANTED: a write that is NOT bounded (`head + 1`, no modulo). The invariant must not exist, and `gap` and
/// `step` are REPORTED.
#[test]
fn an_unbounded_write_removes_the_invariant() {
    let src = format!(
        "{RING}impl R {{\n{NEW}    pub fn step(&mut self) {{ self.head = self.head + 1; self.tail = (self.tail + 1) % N; }}\n{GAP}}}"
    );
    let r = case("ind_write", &src);
    assert!(!proven(&r, "gap"));
    assert!(!r.fact_lines.iter().any(|l| l.starts_with("struct-invariant R: head")), "{:?}", r.fact_lines);
}

/// PLANTED: a second constructor builds `R` with a head outside the bound.
#[test]
fn a_bad_constructor_removes_the_invariant() {
    let r = case("ind_ctor", &ring("    pub fn wild() -> R { R { head: 100, tail: 0 } }\n"));
    assert!(!proven(&r, "gap"), "head <= 127 lets tail + 8 - head underflow");
}

/// PLANTED: a constructor from a runtime value (no constant to bound).
#[test]
fn a_constructor_from_a_runtime_value_removes_the_invariant() {
    let r = case("ind_rt", &ring("    pub fn from(h: usize) -> R { R { head: h, tail: 0 } }\n"));
    assert!(!proven(&r, "gap"));
}

/// PLANTED: a `pub` field can be written from anywhere.
#[test]
fn a_public_field_has_no_invariant() {
    let src = ring("").replace("pub struct R { head: usize, tail: usize }", "pub struct R { pub head: usize, tail: usize }");
    let r = case("ind_pub", &src);
    assert!(!proven(&r, "gap"));
    assert!(!r.fact_lines.iter().any(|l| l.starts_with("struct-invariant R: head")), "{:?}", r.fact_lines);
}

/// V-567's target, driven by name: extract the file's cfgs and call `derive_file_facts` ITSELF,
/// the way `loops::classify_unit_in` does, and hand back what it derived. `case` only sees the
/// verdicts downstream of it, so a `derive_file_facts` that over-claimed could hide behind a
/// later stage refusing the same function.
fn derived(tag: &str, body: &str) -> crate::xcall::FileFacts {
    let dir = std::env::temp_dir().join(format!("synthyrion_sinv_df_{}_{}", tag, std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join(format!("{tag}.rs"));
    let src = format!("#![forbid(unsafe_code)]\n#![allow(dead_code)]\n{body}\n");
    std::fs::write(&f, &src).unwrap();
    let extracted = synthyrion_vmir::invoke::extract_file(&f);
    let _ = std::fs::remove_dir_all(&dir);
    let cfgs = match extracted {
        synthyrion_vmir::invoke::Extraction::Ok { cfgs, .. } => cfgs,
        _ => panic!("{tag}: the fixture must compile standalone"),
    };
    let graphs: crate::xcall::Judged = cfgs.iter().map(|c| crate::loops::judged_graph(c, true).ok()).collect();
    crate::sinv::derive_file_facts(&src, &cfgs, &graphs, true, synthyrion_vcompile::Bound::default(), synthyrion_vcompile::Target::host())
}

/// PLANTED: a `&mut` to the field itself can write it behind the checker's back.
#[test]
fn a_reference_to_a_field_removes_the_invariant() {
    let poke = "    pub fn poke(&mut self) -> &mut usize { &mut self.head }\n";
    let r = case("ind_ref", &ring(poke));
    assert!(!proven(&r, "gap"));
    // The same question put to `derive_file_facts` directly, with its control: the identical ring
    // without `poke` derives a counted struct invariant, and with `poke` it derives NONE.
    let control = derived("df_ref_control", &ring(""));
    let has_head = |f: &crate::xcall::FileFacts| f.lines.iter().any(|l| l.starts_with("struct-invariant R: head"));
    assert!(has_head(&control), "the control ring must derive the `head` invariant: {:?}", control.lines);
    let planted = derived("df_ref_plant", &ring(poke));
    assert!(!has_head(&planted), "a `&mut` to `head` must remove the `head` invariant: {:?}", planted.lines);
    assert!(planted.struct_invariants < control.struct_invariants, "and the counted premises must shrink with it");
}

/// A file that allows `unsafe` gets no struct invariant (the premise the whole argument rests on).
#[test]
fn a_file_without_the_unsafe_forbid_gets_no_invariant() {
    let dir = std::env::temp_dir().join(format!("synthyrion_sinv_unsafe_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join("u.rs");
    std::fs::write(&f, format!("#![allow(dead_code)]\n{}\n", ring(""))).unwrap();
    let r = classify_file(&f).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!proven(&r, "gap"));
}

/// The real target: `synthyrion_usb::ohci::Ring`.
#[test]
#[ignore = "compiles the USB host driver source standalone; that driver is not part of the export"]
fn the_real_ohci_ring_gets_its_invariant() {
    let f = crate::census::crates_dir().join("synthyrion_usb").join("src").join("ohci.rs");
    let r = classify_file(&f).expect("ohci.rs compiles standalone");
    eprintln!("FACTS {:?}", r.fact_lines);
    assert!(r.fact_lines.iter().any(|l| l.starts_with("struct-invariant Ring: head <= 7")), "{:?}", r.fact_lines);
    assert!(proven(&r, "complete") && proven(&r, "in_flight"), "{:?}", r.functions.iter().filter(|(n, _)| n.ends_with("complete") || n.ends_with("in_flight")).collect::<Vec<_>>());
}

/// A SHARED reference to a field (derived `Debug` / `PartialEq` take them) cannot write it, so it does not
/// disqualify the invariant.
#[test]
fn a_shared_reference_to_a_field_keeps_the_invariant() {
    let r = case("ind_shared", &ring("    pub fn peek(&self) -> &usize { &self.head }
"));
    assert!(proven(&r, "gap"), "{:?}", r.functions);
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests for [`crate::xcall`]: every new proof capability beside a planted counter-example that goes RED.

use super::*;
use crate::loops::{classify_file, FnResult};

fn case(tag: &str, body: &str) -> crate::loops::McFileReport {
    let dir = std::env::temp_dir().join(format!("synthyrion_xcall_{}_{}", tag, std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join(format!("{tag}.rs"));
    std::fs::write(&f, format!("#![forbid(unsafe_code)]\n#![allow(dead_code)]\n{body}\n")).unwrap();
    let r = classify_file(&f);
    let _ = std::fs::remove_dir_all(&dir);
    r.unwrap_or_else(|e| panic!("{tag}: {e}"))
}

fn proven(r: &crate::loops::McFileReport, name: &str) -> bool {
    let (_, v) = r.functions.iter().find(|(n, _)| n == name).unwrap_or_else(|| panic!("no function {name}"));
    matches!(v, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. })
}

const IDX9: &str = "pub fn idx(v: u64) -> usize { (v.wrapping_shr(12) & 0x1FF) as usize }\n";

/// A callee's proven result bound discharges the caller's bounds check -- and the caller is NOT proven
/// without it.
#[test]
fn a_proven_result_bound_discharges_the_callers_index_check() {
    let r = case("post_ok", &format!("{IDX9}pub fn get(t: &[u64; 512], v: u64) -> u64 {{ t[idx(v)] }}"));
    assert!(proven(&r, "idx"));
    assert!(proven(&r, "get"), "{:?}", r.functions);
    assert!(r.fact_dependent.iter().any(|n| n == "get"), "get must be reported as USING a fact: {:?}", r.fact_dependent);
    assert!(r.fact_lines.iter().any(|l| l.starts_with("summary idx: field 0 <= 511")), "{:?}", r.fact_lines);
}

/// PLANTED: the callee's mask is 0x3FF (1023), so the summary is only `<= 1023` and the 512-entry index CAN
/// go out of bounds. The caller must be REPORTED.
#[test]
fn a_callee_whose_bound_is_too_weak_leaves_the_caller_reported() {
    let r = case(
        "post_red",
        "pub fn idx(v: u64) -> usize { (v.wrapping_shr(12) & 0x3FF) as usize }\npub fn get(t: &[u64; 512], v: u64) -> u64 { t[idx(v)] }",
    );
    assert!(proven(&r, "idx"));
    assert!(!proven(&r, "get"), "an index up to 1023 into 512 entries must stay a candidate panic");
    assert!(r.fact_lines.iter().any(|l| l.starts_with("summary idx: field 0 <= 1023")), "{:?}", r.fact_lines);
}

/// PLANTED: a callee with NO bound (returns its argument) yields no summary, and the caller is reported.
#[test]
fn an_unbounded_callee_yields_no_summary() {
    let r = case("post_none", "pub fn idx(v: u64) -> usize { v as usize }\npub fn get(t: &[u64; 512], v: u64) -> u64 { t[idx(v)] }");
    assert!(!proven(&r, "get"));
    assert!(!r.fact_lines.iter().any(|l| l.starts_with("summary idx")), "{:?}", r.fact_lines);
}

/// A tuple result carries a bound per field; a field the callee does NOT bound stays free.
#[test]
fn a_tuple_result_is_bounded_field_by_field() {
    let src = "pub fn two(v: u64) -> (usize, usize) { ((v & 0x1FF) as usize, (v >> 3) as usize) }\n\
               pub fn xc_front_field(t: &[u64; 512], v: u64) -> u64 { let (a, _b) = two(v); t[a] }\n\
               pub fn second(t: &[u64; 512], v: u64) -> u64 { let (_a, b) = two(v); t[b] }";
    let r = case("tuple", src);
    assert!(proven(&r, "xc_front_field"), "{:?}", r.functions);
    assert!(!proven(&r, "second"), "the unbounded second field must stay a candidate panic");
}

/// A private function's parameter precondition is discharged at EVERY call site.
#[test]
fn a_private_parameter_bound_is_proven_at_every_call_site() {
    let src = format!(
        "{IDX9}fn at(t: &[u64; 512], i: usize) -> u64 {{ t[i] }}\n\
         pub fn a(t: &[u64; 512], v: u64) -> u64 {{ at(t, idx(v)) }}\n\
         pub fn b(t: &[u64; 512], v: u64) -> u64 {{ at(t, idx(v >> 5)) }}"
    );
    let r = case("pre_ok", &src);
    assert!(proven(&r, "at"), "{:?}", r.functions);
    assert!(r.fact_lines.iter().any(|l| l.starts_with("precondition at param 1 <= 511 (all 2 call site(s) proven)")), "{:?}", r.fact_lines);
}

/// PLANTED: ONE caller passes an unbounded index. The precondition must not exist and `at` is reported.
#[test]
fn one_unbounded_call_site_removes_the_precondition() {
    let src = format!(
        "{IDX9}fn at(t: &[u64; 512], i: usize) -> u64 {{ t[i] }}\n\
         pub fn a(t: &[u64; 512], v: u64) -> u64 {{ at(t, idx(v)) }}\n\
         pub fn bad(t: &[u64; 512], v: u64) -> u64 {{ at(t, v as usize) }}"
    );
    let r = case("pre_red", &src);
    assert!(!proven(&r, "at"));
    assert!(!r.fact_lines.iter().any(|l| l.starts_with("precondition at")), "{:?}", r.fact_lines);
}

/// PLANTED: a `pub` function can be called from anywhere, so no precondition is derived for it.
#[test]
fn a_public_function_gets_no_precondition() {
    let src = format!("{IDX9}pub fn at(t: &[u64; 512], i: usize) -> u64 {{ t[i] }}\npub fn a(t: &[u64; 512], v: u64) -> u64 {{ at(t, idx(v)) }}");
    let r = case("pre_pub", &src);
    assert!(!proven(&r, "at"));
}

/// PLANTED: the private function's address is taken (a call the checker cannot see), so the textual use
/// count no longer equals the MIR's call-site count and no precondition is derived.
#[test]
fn a_function_pointer_use_removes_the_precondition() {
    let src = format!(
        "{IDX9}fn at(t: &[u64; 512], i: usize) -> u64 {{ t[i] }}\n\
         pub fn a(t: &[u64; 512], v: u64) -> u64 {{ at(t, idx(v)) }}\n\
         pub fn ptr() -> fn(&[u64; 512], usize) -> u64 {{ at }}"
    );
    let r = case("pre_ptr", &src);
    assert!(!proven(&r, "at"));
}

/// PLANTED: a recursive private function gets no precondition (the argument would be circular), even though
/// its only external call site passes a bounded index.
#[test]
fn a_recursive_function_gets_no_precondition() {
    let src = format!(
        "{IDX9}fn rec(t: &[u64; 512], i: usize, n: u8) -> u64 {{ if n == 0 {{ t[i] }} else {{ rec(t, i + 1, n - 1) }} }}\n\
         pub fn a(t: &[u64; 512], v: u64) -> u64 {{ rec(t, idx(v), 3) }}"
    );
    let r = case("pre_rec", &src);
    assert!(!proven(&r, "rec"));
    assert!(!r.fact_lines.iter().any(|l| l.starts_with("precondition rec")), "{:?}", r.fact_lines);
}

/// A call whose text merely ENDS like an in-file method (`Vec::get` beside `Slot::get`) never takes its
/// facts: keys match exactly.
#[test]
fn keys_match_the_whole_call_text() {
    let src = "pub struct Slot(pub u64);\n\
               impl Slot { pub fn get(&self) -> usize { (self.0 & 0x7) as usize } }\n\
               pub fn xc_slot_value(v: &Vec<u64>, i: usize) -> u64 { *v.get(i).unwrap_or(&0) }";
    let r = case("keys", src);
    assert!(r.fact_dependent.is_empty(), "{:?}", r.fact_dependent);
}

#[test]
fn the_textual_use_gate_counts_names_not_strings_or_comments() {
    let src = "fn f(x: usize) {}\n// f is private\nfn g() { f(1); let _s = \"f(2)\"; }\n";
    assert!(private_and_closed(src, "f", 1));
    assert!(!private_and_closed(src, "f", 2));
    assert!(!private_and_closed("pub fn f() {}\nfn g() { f(); }\n", "f", 1), "pub is never private");
    assert!(!private_and_closed("mod extra;\nfn f() {}\nfn g() { f(); }\n", "f", 1), "an external module could call it");
    assert!(!private_and_closed("fn f() {}\nfn g() { let p = f; p(); }\n", "f", 0), "a use that is not a call");
}

/// `4 * x` (literal first, as rustc writes it) is the circuit `x * 4`: a `u8` times 4 cannot overflow a
/// `usize`, and a full `u64` times 4 can -- the encoder must tell them apart.
#[test]
fn a_literal_first_product_is_the_same_circuit() {
    let r = case(
        "litfirst",
        "pub fn ok(p: u8) -> usize { 0x50 + 4 * (p as usize) }\npub fn bad(p: u64) -> u64 { 4 * p }",
    );
    assert!(proven(&r, "ok"), "{:?}", r.functions);
    assert!(!proven(&r, "bad"), "a u64 times 4 overflows");
}

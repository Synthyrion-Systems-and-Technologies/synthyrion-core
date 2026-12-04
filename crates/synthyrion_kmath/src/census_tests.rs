// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
use super::*;

/// **THE ROW.** Every function in the census scope is classified by the table, every Checked state is the
/// measured one, every citation resolves to a register row, and the totals line is the counted one.
#[test]
#[ignore = "measures the kernel-math census against the Forge's document and validator register, and builds the microkernel's MIR; neither is in the standalone export"]
fn the_kernel_math_census_classifies_every_function() {
    let m = measure_census(&census_scope()).expect("the census scope measures");
    let doc = std::fs::read_to_string(census_doc()).expect("docs/kmath/KERNEL_MATH_CENSUS.md");
    let plan = std::fs::read_to_string(register()).expect("the validator register");
    let notes = measure_premise_notes(&census_scope()).expect("the drop premises measure");
    let mut problems = verdict(&m, &doc, &register_ids(&plan));
    problems.extend(premise_verdict(&m, &notes, &doc));
    let rows = parse_doc(&doc);
    eprintln!("{}", totals_line(&m, &rows));
    if !problems.is_empty() {
        eprintln!("DRAFT TABLE (measured now):\n{}", draft_table_with(&m, &notes));
        if let Ok(rep) = undischarged_drop_report(&census_scope()) {
            eprintln!("DROP TYPES STILL REFUSED (type: functions):");
            for (ty, fns) in &rep {
                eprintln!("  {} fn(s)  {ty}   e.g. {}", fns.len(), fns.iter().take(3).cloned().collect::<Vec<_>>().join(" | "));
            }
        }
    }
    assert!(problems.is_empty(), "{} census problem(s):\n{}", problems.len(), problems.join("\n"));
    // The callee-panic axis: what PROVEN does not cover, measured and stated.
    let cp = measure_callee_panics(&census_scope()).expect("callee panics measure");
    let axis = callee_verdict(&cp, &doc);
    if !axis.is_empty() {
        eprintln!("DRAFT AXIS:\n{}", callee_lines(&cp).join("\n"));
        for (k, sites) in &cp {
            eprintln!("   {k:?}: {sites:?}");
        }
    }
    assert!(axis.is_empty(), "{} callee-panic problem(s):\n{}", axis.len(), axis.join("\n"));
    // The struct-invariant premises, each proven inductive and counted.
    let inv = measure_invariants(&census_scope()).expect("struct invariants measure");
    let inv_problems = invariant_verdict(&inv, &doc);
    if !inv_problems.is_empty() {
        eprintln!("DRAFT PREMISES:\n{}", inv.join("\n"));
    }
    assert!(inv_problems.is_empty(), "{} struct-invariant problem(s):\n{}", inv_problems.len(), inv_problems.join("\n"));
    // The kernel trusted base as a denominator (KERNEL-MATH-6): every crate of the build closure of ring 0, with its census status.
    let rows = crate::tcb::tcb_table(&m);
    let tcb_problems = crate::tcb::tcb_verdict(&rows, &doc);
    if !tcb_problems.is_empty() {
        eprintln!("DRAFT TCB:\n{}", crate::tcb::tcb_lines(&rows).join("\n"));
    }
    assert!(tcb_problems.is_empty(), "{} tcb problem(s):\n{}", tcb_problems.len(), tcb_problems.join("\n"));
    // HEAP-POINTER-HALF-1: the allocator premise is MEASURED in this run; the two computations of it (classification of `synthyrion_heap`, and the rows of the measurement) agree.
    let facts = heap_facts_measured().expect("the allocator premise measures");
    assert_eq!(allocator_premise(&facts), allocator_premise_measured());
    let heap_rows: Vec<&CensusState> = m.iter().filter(|((k, _), v)| k == ALLOCATOR_CRATE && !matches!(v, CensusState::Listed)).map(|(_, v)| v).collect();
    assert_eq!(facts.in_scope, !heap_rows.is_empty(), "synthyrion_heap is in scope exactly when it has measured rows");
    if facts.in_scope {
        assert_eq!(facts.rows_proven == facts.rows, heap_rows.iter().all(|v| matches!(v, CensusState::Proven | CensusState::ProvenByInduction)), "the rows say the same as the classification");
    }
    // Not an empty pass: the scope really was measured.
    assert!(m.values().filter(|v| !matches!(v, CensusState::Listed)).count() >= 200, "too few Checked functions measured");
    // KERNEL-MATH-6: the microkernel moved from Listed to measured (crate mode), so the Listed set is the remaining declared files only.
    assert!(m.values().filter(|v| matches!(v, CensusState::Listed)).count() >= 20, "too few Listed functions scanned");
    assert!(m.iter().filter(|((k, _), v)| k == "microkernel" && !matches!(v, CensusState::Listed)).count() >= 150, "the microkernel crate unit was not measured");
}

fn fixture() -> BTreeMap<(String, String), CensusState> {
    let mut m = BTreeMap::new();
    m.insert(("k".to_string(), "a".to_string()), CensusState::Proven);
    m.insert(("k".to_string(), "b".to_string()), CensusState::Blocked(vec!["bb1: assert _3 where it = Lt(..)".into()]));
    m.insert(("l".to_string(), "c".to_string()), CensusState::Listed);
    m
}

fn ids() -> BTreeSet<String> {
    ["V-1".to_string(), "V-2".to_string()].into_iter().collect()
}

const CLEAN: &str = "| k | `a` | PROVEN | |\n| k | `b` | BLOCKED | a bounds check |\n| l | `c` | COVERED | V-2 |\nTOTALS: functions=3 proven=1 proven-induction=0 blocked=1 covered=1 not-dep-free=0\n";

#[test]
fn a_complete_true_table_passes() {
    assert_eq!(verdict(&fixture(), CLEAN, &ids()), Vec::<String>::new());
}

/// A function added to the code and not to the table is the failure this gate exists for.
#[test]
fn a_new_function_without_a_row_fails() {
    let mut m = fixture();
    m.insert(("k".to_string(), "new_one".to_string()), CensusState::Proven);
    let p = verdict(&m, CLEAN, &ids());
    assert!(p.iter().any(|x| x.contains("UNCLASSIFIED k::new_one")), "{p:?}");
}

/// A PROVEN claim the checker does not reproduce is a finding -- and so is a stale BLOCKED row.
#[test]
fn a_stated_state_that_is_not_the_measured_one_fails() {
    let lie = CLEAN.replace("| k | `b` | BLOCKED | a bounds check |", "| k | `b` | PROVEN | |");
    let p = verdict(&fixture(), &lie, &ids());
    assert!(p.iter().any(|x| x.contains("k::b is stated PROVEN but MEASURED BLOCKED")), "{p:?}");
    let stale = CLEAN.replace("| k | `a` | PROVEN | |", "| k | `a` | BLOCKED | was blocked |");
    let p = verdict(&fixture(), &stale, &ids());
    assert!(p.iter().any(|x| x.contains("k::a is stated BLOCKED but MEASURED PROVEN")), "{p:?}");
}

#[test]
fn a_citation_of_a_missing_row_and_a_row_for_a_vanished_function_fail() {
    let bad = CLEAN.replace("| l | `c` | COVERED | V-2 |", "| l | `c` | COVERED | V-999 |");
    let p = verdict(&fixture(), &bad, &ids());
    assert!(p.iter().any(|x| x.contains("cites V-999")), "{p:?}");
    let none = CLEAN.replace("| l | `c` | COVERED | V-2 |", "| l | `c` | COVERED | the tests |");
    assert!(verdict(&fixture(), &none, &ids()).iter().any(|x| x.contains("cites no row")));
    let extra = format!("{CLEAN}| k | `gone` | PROVEN | |\n");
    assert!(verdict(&fixture(), &extra, &ids()).iter().any(|x| x.contains("STALE row k::gone")));
    let listed_proven = CLEAN.replace("| l | `c` | COVERED | V-2 |", "| l | `c` | PROVEN | |");
    assert!(verdict(&fixture(), &listed_proven, &ids()).iter().any(|x| x.contains("does not compile standalone")));
}

#[test]
fn a_wrong_totals_line_fails() {
    let bad = CLEAN.replace("proven=1", "proven=2");
    let p = verdict(&fixture(), &bad, &ids());
    assert!(p.iter().any(|x| x.contains("totals line")), "{p:?}");
}

#[test]
fn impl_names_are_resolved_without_line_numbers() {
    let src = "struct S;\nimpl S {\n    fn f() {}\n}\n#[derive(Clone, PartialEq)]\npub enum E { A }\nimpl<T: Copy> Tr for W<T> {}\n";
    assert_eq!(readable_name("<impl at x.rs:2:1: 2:7>::f", src), "S::f");
    assert_eq!(readable_name("<impl at x.rs:5:17: 5:26>::eq", src), "<E as PartialEq>::eq");
    assert_eq!(readable_name("<impl at x.rs:7:1: 7:26>::g", src), "<W as Tr>::g");
    assert_eq!(readable_name("plain", src), "plain");
}

#[test]
fn the_source_scan_skips_test_modules_and_comments() {
    let src = "pub fn a() {}\n// fn not_me() {}\nconst fn b() {}\n#[cfg(test)]\n// note\nmod tests {\n    fn t() { if true { } }\n}\npub(crate) fn c(x: u8) {}\nfn d<T>() {}\n";
    assert_eq!(source_fns(src).unwrap(), ["a", "b", "c", "d"]);
    assert!(source_fns("#[cfg(test)]\nmod t {\n fn x() {\n").is_err(), "an unclosed test module is an error");
}

/// The axis recognises the panicking callees a PROVEN function hides, and nothing else.
#[test]
fn the_callee_panic_list_names_index_expect_unwrap_and_not_a_plain_call() {
    for hit in [
        "<BTreeMap<u64, [u64; 512]> as Index<&u64>>::index",
        "<Vec<u64> as Index<usize>>::index",
        "<Vec<u64> as IndexMut<usize>>::index_mut",
        "Option::<&mut [u64; 512]>::expect",
        "Option::<u64>::unwrap",
        "Result::<u8, ()>::unwrap",
    ] {
        assert!(callee_panic_kind(hit).is_some(), "{hit}");
    }
    // KERNEL-MATH-5: the widened list.
    for hit in [
        "Vec::<u8>::swap_remove",
        "VecDeque::<u8>::remove",
        "core::slice::<impl [u8]>::split_at_mut",
        "core::slice::<impl [u8]>::copy_within::<std::ops::Range<usize>>",
        "RefCell::<u8>::borrow_mut",
        "core::num::<impl u32>::pow",
        "core::num::<impl i64>::abs",
        "core::num::<impl u64>::next_power_of_two",
        "String::insert",
    ] {
        assert!(callee_panic_kind(hit).is_some(), "{hit}");
    }
    for miss in ["pte_present", "AddressSpace::alloc_table", "BTreeMap::<u64, [u64; 512]>::get_mut::<u64>", "Vec::<u64>::len", "Option::<u64>::is_some"] {
        assert!(callee_panic_kind(miss).is_none(), "{miss}");
    }
}

/// A document that omits, adds or miscounts an axis line is refused.
#[test]
fn the_callee_axis_is_a_gate() {
    let mut m = BTreeMap::new();
    m.insert(("k".to_string(), "f".to_string()), vec!["bb1: x".to_string(), "bb2: y".to_string()]);
    let good = callee_lines(&m).join("\n");
    assert!(callee_verdict(&m, &good).is_empty());
    assert!(!callee_verdict(&m, "nothing").is_empty(), "an axis the document does not state");
    assert!(!callee_verdict(&m, &good.replace("` 2", "` 1")).is_empty(), "a miscounted function");
    assert!(!callee_verdict(&BTreeMap::new(), &good).is_empty(), "a stated site that is not measured");
}

/// The premise a PROVEN row rests on is a measured, gated fact: a row that omits it, states a different one or invents one is refused.
#[test]
fn the_drop_premise_note_is_a_gate() {
    let mut m = BTreeMap::new();
    m.insert(("k".to_string(), "a".to_string()), CensusState::Proven);
    m.insert(("k".to_string(), "b".to_string()), CensusState::Proven);
    let mut notes = BTreeMap::new();
    notes.insert(("k".to_string(), "a".to_string()), "premise: P1".to_string());
    assert!(premise_verdict(&m, &notes, "| k | `a` | PROVEN | premise: P1 |\n| k | `b` | PROVEN | |\n").is_empty());
    assert!(!premise_verdict(&m, &notes, "| k | `a` | PROVEN | |\n| k | `b` | PROVEN | |\n").is_empty(), "the premise is omitted");
    assert!(!premise_verdict(&m, &notes, "| k | `a` | PROVEN | premise: P2 |\n| k | `b` | PROVEN | |\n").is_empty(), "a different premise");
    assert!(!premise_verdict(&m, &notes, "| k | `a` | PROVEN | premise: P1 |\n| k | `b` | PROVEN | premise: P1 |\n").is_empty(), "an invented premise");
    // the draft carries the note, so census_rows writes it into the document with the upgrade
    assert!(draft_table_with(&m, &notes).contains("| k | `a` | PROVEN | premise: P1 |"));
}

/// The pointer half's tests are DETECTED in the tree, not assumed; remove one and the premise falls (plant (b)).
#[test]
fn the_pointer_half_tests_are_detected_and_their_removal_is_seen() {
    let base = std::env::temp_dir().join(format!("synthyrion_hal_probe_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(base.join("src")).unwrap();
    std::fs::create_dir_all(base.join("tests")).unwrap();
    let mapping = "#[cfg(test)]
mod t {
    #[test]
    fn offset_address_mapping_round_trips_at_both_ends() {}
}
";
    let isr = "#[test]
fn isr_path_never_calls_alloc_scan() {}
";
    std::fs::write(base.join("src").join("kalloc.rs"), mapping).unwrap();
    std::fs::write(base.join("tests").join("isr_scan.rs"), isr).unwrap();
    assert_eq!(pointer_half_tests(&base), (true, true), "control: both present");
    // PLANT (b): remove the mapping test
    std::fs::write(base.join("src").join("kalloc.rs"), "pub fn kalloc() {}
").unwrap();
    assert_eq!(pointer_half_tests(&base), (false, true), "the mapping test removed");
    // a mapping-named test in a file that is not kalloc does not count; a commented-out one does not count
    std::fs::write(base.join("src").join("other.rs"), mapping).unwrap();
    std::fs::write(base.join("src").join("kalloc.rs"), "// #[test]
// fn x_both_ends() {}
").unwrap();
    assert_eq!(pointer_half_tests(&base), (false, true));
    // PLANT: remove the ISR scan
    std::fs::write(base.join("src").join("kalloc.rs"), mapping).unwrap();
    std::fs::remove_file(base.join("tests").join("isr_scan.rs")).unwrap();
    assert_eq!(pointer_half_tests(&base), (true, false), "the ISR scan removed");
    let _ = std::fs::remove_dir_all(&base);
    // today's tree, whichever way it stands, is reported as the pair it is
    let _ = pointer_half_tests(&crates_dir().join("synthyrion_hal"));
}

/// MEASUREMENT, not a gate (ignored; run alone with `-- --ignored p4_measurement --nocapture`): what P4 WOULD flip. P4 stays off (`P4_OWNER_RULING` is `None`); this forces it on for
/// one measurement and prints the draft table, whose rows are compared with the default draft by the lane that reports it. Nothing it prints is applied anywhere.
#[test]
#[ignore]
fn p4_measurement_prints_the_rows_it_would_flip() {
    let (m, notes) = crate::dropfree::with_p4(true, || {
        let m = measure_census(&census_scope()).expect("the census scope measures");
        let notes = measure_premise_notes(&census_scope()).expect("the drop premises measure");
        (m, notes)
    });
    eprintln!("P4 DRAFT TABLE (measured with P4 forced on):\n{}", draft_table_with(&m, &notes));
    eprintln!("P4 DROP TYPES STILL REFUSED:");
    if let Ok(rep) = crate::dropfree::with_p4(true, || undischarged_drop_report(&census_scope())) {
        for (ty, fns) in &rep {
            eprintln!("  {} fn(s)  {ty}   e.g. {}", fns.len(), fns.iter().take(3).cloned().collect::<Vec<_>>().join(" | "));
        }
    }
}

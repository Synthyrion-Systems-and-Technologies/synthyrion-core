// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE LOOP BINDER (F29, WCET-LOOP-BINDING-1 step 2).** A loop row's `max_iters` is a declared number; `wcet_loop_bindings.tsv` says what holds it to the loop's code. Most rows were ASSUMED:
//! nothing read the loop. This reads the MIR of the loop (the typed `synthyrion_vmir::Cfg`) and PROVES the row for two shapes, and refuses everything else with a reason:
//!
//! * **counter**: `while i < K { ...; i += c }`. The header compares a local counter `i` with a constant `K` (a literal, or the one named capacity the row's own expression is); the counter is
//!   written exactly once inside the loop, by `i = i + c` with a literal `c >= 1` (a checked add, `AddWithOverflow(copy i, const c)`), nowhere else in the function, and is never borrowed; every path
//!   around the loop passes through that increment (removing it leaves no cycle through the header); one arm of the comparison leaves the loop. Then the iterations number at most `K`
//!   (the counter is unsigned, so it starts at 0 or above, rises by at least 1 each pass, and the loop stops when it reaches `K`). `K <= max_iters` is required.
//! * **range**: `for _ in a..K`. The iterator local is made once, from `IntoIterator::into_iter` of a `Range { start, end: K }` literal built once, is only ever borrowed `&mut` for `Range::next`,
//!   and the `None` arm of that `next` leaves the loop. Then the iterations number at most `K - a <= K`. `K <= max_iters` is required.
//!
//! A loop that contains another loop is REFUSED: the row is the multiplier on every block of the SCC, so it must cover the inner loop's executions too (e.g. 16 x 8 = 128), and this proves one loop's own iterations.
//! The bound proved is on the iterations of the loop BODY; the header's test runs once more on exit, and whether the analyser's multiplier charges that last test is the analyser's existing convention, unchanged and not examined here.
//!
//! WHAT IS NOT PROVEN, said so the strength statement can say it: the bound is on iterations of THIS loop per entry (a nested loop's entries are the outer loop's business); an `i = i.saturating_add(1)` counter is
//! REFUSED because the call's constant argument is invisible in the typed Call (a `saturating_add(0)` would look the same); a bound that is a local, a formula or a named capacity other than the row's own
//! expression is REFUSED. The binder reads the MIR of the library build, as the rest of the analyser does.

use synthyrion_vmir::{Block, Cfg, Terminator};
use std::collections::BTreeSet;

/// The result for one loop row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Proved, by this shape.
    Proved(&'static str),
    /// Not proved, and why.
    Refused(String),
}

fn refuse<T>(why: impl Into<String>) -> Result<T, String> {
    Err(why.into())
}

/// Verdict for the loop whose header is `header` in `cfg`, against a row of `row_max` iterations written `row_expr`.
pub fn verdict(cfg: &Cfg, header: u32, row_max: u64, row_expr: &str) -> Verdict {
    #[cfg(feature = "plant_wcet_binder_accepts_all")]
    {
        let _ = (cfg, header, row_max, row_expr);
        Verdict::Proved("plant: accepts everything")
    }
    #[cfg(not(feature = "plant_wcet_binder_accepts_all"))]
    {
        let Some(h) = cfg.block(header) else { return Verdict::Refused(format!("no block bb{header}")) };
        let body = loop_body(cfg, header);
        if has_inner_cycle(cfg, header, &body) {
            return Verdict::Refused("the loop contains an inner loop: a row counts every execution of the SCC's blocks (the inner loop's too), and this binder proves only the loop's own iterations".into());
        }
        let by_counter = prove_counter(cfg, h, &body, row_max, row_expr);
        let by_range = prove_range(cfg, h, &body, row_max, row_expr);
        match (by_counter, by_range) {
            (Ok(()), _) => Verdict::Proved("counter"),
            (_, Ok(())) => Verdict::Proved("range"),
            (Err(a), Err(b)) => Verdict::Refused(format!("counter shape: {a}; range shape: {b}")),
        }
    }
}

/// The blocks of the loop: those reachable from `header` that can reach `header` again.
fn loop_body(cfg: &Cfg, header: u32) -> BTreeSet<u32> {
    let succ = |b: u32| cfg.block(b).map(|x| x.terminator.successors()).unwrap_or_default();
    let mut fwd = BTreeSet::new();
    let mut st = vec![header];
    while let Some(b) = st.pop() {
        if fwd.insert(b) {
            st.extend(succ(b));
        }
    }
    let mut body = BTreeSet::new();
    for &b in &fwd {
        let mut seen = BTreeSet::new();
        let mut s = succ(b);
        let mut reaches = false;
        while let Some(x) = s.pop() {
            if x == header {
                reaches = true;
                break;
            }
            if fwd.contains(&x) && seen.insert(x) {
                s.extend(succ(x));
            }
        }
        if reaches {
            body.insert(b);
        }
    }
    body.insert(header);
    body
}

/// Whether the loop body, with the header removed, still holds a cycle (a nested loop, or a second loop sharing the header's SCC).
fn has_inner_cycle(cfg: &Cfg, header: u32, body: &BTreeSet<u32>) -> bool {
    let succ = |b: u32| cfg.block(b).map(|x| x.terminator.successors()).unwrap_or_default();
    for &start in body.iter().filter(|b| **b != header) {
        let mut seen = BTreeSet::new();
        let mut st: Vec<u32> = succ(start).into_iter().filter(|b| body.contains(b) && *b != header).collect();
        while let Some(b) = st.pop() {
            if b == start {
                return true;
            }
            if seen.insert(b) {
                st.extend(succ(b).into_iter().filter(|x| body.contains(x) && *x != header));
            }
        }
    }
    false
}

/// `K` of a `const ...` operand: a literal, or the name the row's own expression is.
fn const_value(op: &str, row_max: u64, row_expr: &str) -> Result<u64, String> {
    let t = op.trim().strip_prefix("const ").ok_or_else(|| format!("`{op}` is not a constant"))?.trim();
    let split = t.find(|c: char| !c.is_ascii_digit()).unwrap_or(t.len());
    let (num, rest) = t.split_at(split);
    let typed = rest.is_empty() || (rest.starts_with('_') && rest[1..].chars().all(|c| c.is_ascii_alphanumeric()));
    if !num.is_empty() && typed {
        return num.parse::<u64>().map_err(|_| format!("`{t}` is not a number"));
    }
    let name = t.rsplit("::").next().unwrap_or(t).trim();
    if name == row_expr.trim() {
        return Ok(row_max);
    }
    refuse(format!("the bound `{t}` is neither a literal nor the row's own capacity `{row_expr}`"))
}

fn whole_assigns(cfg: &Cfg, l: u32) -> Vec<(u32, usize)> {
    let mut v = Vec::new();
    for b in &cfg.blocks {
        for (i, s) in b.statements.iter().enumerate() {
            if s.place == Some(l) || (s.place_base == Some(l) && s.place.is_none()) {
                v.push((b.id, i));
            }
        }
        if let Terminator::Call { dest: Some(d), .. } = &b.terminator {
            if *d == l {
                v.push((b.id, usize::MAX));
            }
        }
    }
    v
}

/// Whether the local is mentioned in `text` as the token `_N` (not a prefix of a longer number).
fn mentions(text: &str, l: u32) -> bool {
    let key = format!("_{l}");
    let mut from = 0;
    while let Some(i) = text[from..].find(&key) {
        let at = from + i;
        let after = text[at + key.len()..].chars().next();
        let before = text[..at].chars().last();
        if !after.is_some_and(|c| c.is_ascii_digit()) && !before.is_some_and(|c| c.is_ascii_alphanumeric()) {
            return true;
        }
        from = at + key.len();
    }
    false
}

fn borrowed(cfg: &Cfg, l: u32) -> bool {
    let (m, r) = (format!("&mut _{l}"), format!("&_{l}"));
    cfg.blocks.iter().any(|b| {
        b.statements.iter().any(|s| {
            let t = &s.rvalue;
            let hit = |p: &str| t.match_indices(p).any(|(i, _)| !t[i + p.len()..].chars().next().is_some_and(|c| c.is_ascii_digit()));
            hit(&m) || hit(&r)
        })
    })
}

fn cycle_without(cfg: &Cfg, header: u32, body: &BTreeSet<u32>, cut: u32) -> bool {
    // from the header's successors, staying in the loop and avoiding `cut`, can control return to the header?
    let succ = |b: u32| cfg.block(b).map(|x| x.terminator.successors()).unwrap_or_default();
    let mut seen = BTreeSet::new();
    let mut st: Vec<u32> = succ(header).into_iter().filter(|b| body.contains(b) && *b != cut).collect();
    while let Some(b) = st.pop() {
        if b == header {
            return true;
        }
        if seen.insert(b) {
            st.extend(succ(b).into_iter().filter(|x| body.contains(x) && *x != cut));
        }
    }
    false
}

fn args_of(rv: &str, head: &str) -> Option<Vec<String>> {
    let rest = rv.trim().strip_prefix(head)?.strip_prefix('(')?;
    let inner = rest.strip_suffix(')')?;
    Some(inner.split(", ").map(|x| x.trim().to_string()).collect())
}

fn local_of(op: &str) -> Option<u32> {
    let t = op.trim().strip_prefix("copy ").or_else(|| op.trim().strip_prefix("move "))?.trim();
    t.strip_prefix('_')?.parse().ok()
}

fn prove_counter(cfg: &Cfg, h: &Block, body: &BTreeSet<u32>, row_max: u64, row_expr: &str) -> Result<(), String> {
    let Terminator::SwitchInt { on, targets, otherwise, .. } = &h.terminator else { return refuse("the header does not end in a comparison") };
    // the comparison, in the header
    let cmp = h.statements.iter().rev().find(|s| s.place == Some(*on)).ok_or("the header's condition is not computed in the header")?;
    let a = args_of(&cmp.rvalue, "Lt").ok_or_else(|| format!("the condition is `{}`, not `Lt(counter, constant)`", cmp.rvalue))?;
    if a.len() != 2 {
        return refuse("Lt with the wrong arity");
    }
    let k = const_value(&a[1], row_max, row_expr)?;
    if k > row_max {
        return refuse(format!("the loop runs up to {k} times, the row says {row_max}"));
    }
    // the counter: the local compared, through at most one copy/move in the header
    let first = local_of(&a[0]).ok_or("the compared operand is not a local")?;
    let counter = match h.statements.iter().rev().find(|s| s.place == Some(first)) {
        Some(s) => local_of(&s.rvalue).unwrap_or(first),
        None => first,
    };
    if borrowed(cfg, counter) {
        return refuse(format!("_{counter} is borrowed"));
    }
    // exactly one write to the counter inside the loop, and it is an increment by a literal >= 1
    let writes: Vec<(u32, usize)> = whole_assigns(cfg, counter).into_iter().filter(|(b, _)| body.contains(b)).collect();
    if writes.len() != 1 || writes[0].1 == usize::MAX {
        return refuse(format!("_{counter} is written {} times inside the loop (exactly one increment is required)", writes.len()));
    }
    let (wb, wi) = writes[0];
    let ws = &cfg.block(wb).ok_or("write block missing")?.statements[wi];
    let tmp = {
        let t = ws.rvalue.trim().strip_prefix("move (_").ok_or_else(|| format!("the write is `{}`, not `move (_t.0)` of a checked add", ws.rvalue))?;
        let n: String = t.chars().take_while(|c| c.is_ascii_digit()).collect();
        n.parse::<u32>().map_err(|_| "unreadable temporary".to_string())?
    };
    let adds = whole_assigns(cfg, tmp);
    if adds.len() != 1 || adds[0].1 == usize::MAX {
        return refuse(format!("the temporary _{tmp} is not assigned once"));
    }
    let add = &cfg.block(adds[0].0).ok_or("add block missing")?.statements[adds[0].1];
    let ar = args_of(&add.rvalue, "AddWithOverflow").ok_or_else(|| format!("the increment is `{}`, not a checked add", add.rvalue))?;
    if ar.len() != 2 || local_of(&ar[0]) != Some(counter) {
        return refuse("the increment does not add to the counter");
    }
    let step = const_value(&ar[1], 0, "").map_err(|_| "the increment is not a literal".to_string())?;
    if step < 1 {
        return refuse("the increment is 0");
    }
    // every path around the loop passes through the block that writes the counter
    if cycle_without(cfg, h.id, body, wb) {
        return refuse("a path around the loop skips the increment");
    }
    // one arm leaves the loop
    let exits = targets.iter().map(|(_, b)| *b).chain(std::iter::once(*otherwise)).filter(|b| !body.contains(b)).count();
    if exits == 0 {
        return refuse("no arm of the comparison leaves the loop");
    }
    Ok(())
}

fn prove_range(cfg: &Cfg, h: &Block, body: &BTreeSet<u32>, row_max: u64, row_expr: &str) -> Result<(), String> {
    let Terminator::Call { func, args, target: Some(next_bb), .. } = &h.terminator else { return refuse("the header is not a call") };
    if !(func.contains("Range<") && func.ends_with("as Iterator>::next")) || func.contains("RangeInclusive") {
        return refuse(format!("the header calls `{func}`, not `Range::next`"));
    }
    let r = args.first().copied().flatten().ok_or("next has no iterator argument")?;
    // r = &mut iter, assigned in the header
    let rs = h.statements.iter().rev().find(|s| s.place == Some(r)).ok_or("the iterator reference is not made in the header")?;
    let iter = rs.rvalue.trim().strip_prefix("&mut _").and_then(|t| t.parse::<u32>().ok()).ok_or_else(|| format!("`{}` is not `&mut _iter`", rs.rvalue))?;
    // the iterator: assigned once, from the into_iter result; only borrowed for next
    let w = whole_assigns(cfg, iter);
    if w.len() != 1 || w[0].1 == usize::MAX {
        return refuse(format!("the iterator _{iter} is not assigned exactly once"));
    }
    let s = &cfg.block(w[0].0).ok_or("block")?.statements[w[0].1];
    let src = local_of(&s.rvalue).ok_or_else(|| format!("the iterator is `{}`, not a move of the into_iter result", s.rvalue))?;
    let ii = cfg.blocks.iter().find_map(|b| match &b.terminator {
        Terminator::Call { func, args, dest: Some(d), .. } if *d == src && func.contains("Range<") && func.ends_with("as IntoIterator>::into_iter") => Some(args.first().copied().flatten()),
        _ => None,
    });
    let range_local = ii.flatten().ok_or("the iterator does not come from `Range::into_iter`")?;
    let rw = whole_assigns(cfg, range_local);
    if rw.len() != 1 || rw[0].1 == usize::MAX {
        return refuse("the range literal is not built exactly once");
    }
    let lit = &cfg.block(rw[0].0).ok_or("block")?.statements[rw[0].1].rvalue;
    let end = lit.split("end: ").nth(1).ok_or_else(|| format!("`{lit}` is not a Range literal"))?.trim().trim_end_matches('}').trim();
    let mut k = const_value(end, row_max, row_expr)?;
    // a literal start lowers the count: `16..80` runs 64 times, not 80
    if let Some(st) = lit.split("start: ").nth(1).and_then(|t| t.split(',').next()) {
        if let Ok(a) = const_value(st.trim(), 0, "") {
            k = k.saturating_sub(a);
        }
    }
    if k > row_max {
        return refuse(format!("the loop runs up to {k} times, the row says {row_max}"));
    }
    // the iterator is mentioned only by its one assignment and `&mut` borrows made for `next`
    let mut uses = 0usize;
    for b in &cfg.blocks {
        for st in &b.statements {
            if mentions(&st.rvalue, iter) {
                if st.rvalue.trim() == format!("&mut _{iter}") {
                    uses += 1;
                } else {
                    return refuse(format!("the iterator _{iter} is used in `{}`", st.rvalue));
                }
            }
        }
        if let Terminator::Call { args, .. } = &b.terminator {
            if args.iter().any(|a| *a == Some(iter)) {
                return refuse("the iterator itself is passed to a call");
            }
        }
    }
    if uses != 1 {
        return refuse(format!("the iterator is borrowed {uses} times (exactly one `&mut` for the one `next` is required)"));
    }
    // the None arm leaves the loop
    let nb = cfg.block(*next_bb).ok_or("next target missing")?;
    let Terminator::SwitchInt { targets, .. } = &nb.terminator else { return refuse("after next there is no match on the Option") };
    let none_arm = targets.iter().find(|(v, _)| *v == 0).map(|(_, b)| *b).ok_or("no None arm")?;
    if body.contains(&none_arm) {
        return refuse("the None arm stays in the loop");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn counter(init: &str, cond: &str, step: &str, skip: bool) -> String {
        // bb1 header; bb2 the body (optionally with a `continue` edge that skips the increment); bb3 the increment
        let body = if skip { "switchInt(move _6) -> [0: bb3, otherwise: bb1];" } else { "goto -> bb3;" };
        format!(
            "fn f(_1: usize) -> () {{\nlet mut _0: ();\nlet mut _2: usize;\nlet mut _3: bool;\nlet mut _4: usize;\nlet mut _5: (usize, bool);\nlet mut _6: bool;\n\nbb0: {{\n    _2 = {init};\n    goto -> bb1;\n}}\n\nbb1: {{\n    _4 = copy _2;\n    _3 = {cond};\n    switchInt(move _3) -> [0: bb4, otherwise: bb2];\n}}\n\nbb2: {{\n    _6 = Eq(copy _1, const 0_usize);\n    {body}\n}}\n\nbb3: {{\n    _5 = AddWithOverflow(copy _2, {step});\n    assert(!move (_5.1: bool), \"overflow\", copy _2, {step}) -> [success: bb5, unwind continue];\n}}\n\nbb5: {{\n    _2 = move (_5.0: usize);\n    goto -> bb1;\n}}\n\nbb4: {{\n    return;\n}}\n}}\n"
        )
    }
    fn verdict_of(src: &str, header: u32, max: u64, expr: &str) -> Verdict {
        let cfgs = synthyrion_vmir::parse(src);
        assert_eq!(cfgs.len(), 1, "one function in the fixture");
        verdict(&cfgs[0], header, max, expr)
    }
    fn refused(v: &Verdict) -> bool {
        matches!(v, Verdict::Refused(_))
    }

    #[test]
    fn a_counter_that_rises_by_one_to_a_literal_is_proved() {
        let v = verdict_of(&counter("const 0_usize", "Lt(move _4, const 8_usize)", "const 1_usize", false), 1, 8, "8");
        assert_eq!(v, Verdict::Proved("counter"), "{v:?}");
    }

    #[test]
    fn a_counter_whose_constant_exceeds_the_row_is_refused() {
        let v = verdict_of(&counter("const 0_usize", "Lt(move _4, const 9_usize)", "const 1_usize", false), 1, 8, "8");
        assert!(refused(&v), "9 iterations against a row of 8 must be refused: {v:?}");
    }

    #[test]
    fn a_counter_that_is_not_advanced_is_refused() {
        let v = verdict_of(&counter("const 0_usize", "Lt(move _4, const 8_usize)", "const 0_usize", false), 1, 8, "8");
        assert!(refused(&v), "a step of 0 never ends the loop: {v:?}");
    }

    #[test]
    fn a_path_around_the_loop_that_skips_the_increment_is_refused() {
        let v = verdict_of(&counter("const 0_usize", "Lt(move _4, const 8_usize)", "const 1_usize", true), 1, 8, "8");
        assert!(refused(&v), "a `continue` before the increment can loop forever: {v:?}");
    }

    #[test]
    fn a_range_with_a_literal_start_runs_end_minus_start_times() {
        // 16..80 is 64 iterations: a row of 64 holds it, a row of 63 does not
        assert_eq!(verdict_of(&range_from("const 16_usize", "const 80_usize", false), 2, 64, "64"), Verdict::Proved("range"));
        assert!(refused(&verdict_of(&range_from("const 16_usize", "const 80_usize", false), 2, 63, "63")), "64 iterations against a row of 63");
        assert!(refused(&verdict_of(&range_from("copy _1", "const 80_usize", false), 2, 64, "64")), "a start that is not a literal gives no reduction: 80 against 64");
    }

    #[test]
    fn a_loop_that_holds_another_loop_is_refused() {
        // the body block bb2 branches back to itself: an inner loop inside the counted one
        let src = counter("const 0_usize", "Lt(move _4, const 8_usize)", "const 1_usize", false).replace("goto -> bb3;\n}\n\nbb3:", "switchInt(move _6) -> [0: bb3, otherwise: bb2];\n}\n\nbb3:");
        assert!(src.contains("otherwise: bb2];\n}\n\nbb3:"), "the fixture edit applied");
        let v = verdict_of(&src, 1, 8, "8");
        assert!(refused(&v), "an inner loop makes the row a product the binder does not prove: {v:?}");
    }

    #[test]
    fn a_named_capacity_is_accepted_only_when_it_is_the_rows_own_expression() {
        let src = counter("const 0_usize", "Lt(move _4, const MAX_THINGS)", "const 1_usize", false);
        assert_eq!(verdict_of(&src, 1, 256, "MAX_THINGS"), Verdict::Proved("counter"));
        assert!(refused(&verdict_of(&src, 1, 256, "OTHER_CAP")), "a name that is not the row's expression cannot be valued");
    }

    fn range(end: &str, extra_use: bool) -> String {
        range_from("const 0_usize", end, extra_use)
    }

    fn range_from(start: &str, end: &str, extra_use: bool) -> String {
        let more = if extra_use { "    _13 = &mut _9;\n" } else { "" };
        format!(
            "fn g(_1: usize) -> () {{\nlet mut _0: ();\nlet mut _7: std::ops::Range<usize>;\nlet mut _8: std::ops::Range<usize>;\nlet mut _9: std::ops::Range<usize>;\nlet mut _10: std::option::Option<usize>;\nlet mut _11: &mut std::ops::Range<usize>;\nlet mut _12: isize;\nlet mut _13: &mut std::ops::Range<usize>;\n\nbb0: {{\n    _8 = std::ops::Range::<usize> {{ start: {start}, end: {end} }};\n    _7 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _8) -> [return: bb1, unwind continue];\n}}\n\nbb1: {{\n    _9 = move _7;\n    goto -> bb2;\n}}\n\nbb2: {{\n    _11 = &mut _9;\n{more}    _10 = <std::ops::Range<usize> as Iterator>::next(copy _11) -> [return: bb3, unwind continue];\n}}\n\nbb3: {{\n    _12 = discriminant(_10);\n    switchInt(move _12) -> [0: bb5, 1: bb4, otherwise: bb6];\n}}\n\nbb4: {{\n    goto -> bb2;\n}}\n\nbb5: {{\n    return;\n}}\n\nbb6: {{\n    unreachable;\n}}\n}}\n"
        )
    }

    #[test]
    fn a_range_to_a_literal_is_proved_and_one_to_a_local_or_past_the_row_is_refused() {
        assert_eq!(verdict_of(&range("const 8_usize", false), 2, 8, "8"), Verdict::Proved("range"));
        assert!(refused(&verdict_of(&range("copy _1", false), 2, 8, "8")), "the end is a runtime value");
        assert!(refused(&verdict_of(&range("const 9_usize", false), 2, 8, "8")), "9 against a row of 8");
        assert!(refused(&verdict_of(&range("const 8_usize", true), 2, 8, "8")), "an iterator borrowed a second time may be advanced elsewhere");
    }
}

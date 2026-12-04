// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **AN ASSERT'S CONDITION, WITH WHICH VALUE MEANS "OK"** (KERNEL-MATH-4, C10, 2026-10-10).
//!
//! # The gap this closes
//!
//! rustc writes every compiler-inserted check as `assert(<cond>, "msg", ..) -> [success: bbN, ..]`, and
//! `<cond>` carries a polarity: `assert(!move (_6.1: bool), ..)` passes when the overflow flag is FALSE,
//! `assert(move _9, ..)` passes when the bounds test `_9 = Lt(..)` is TRUE. The front end used to keep
//! only a plain positive local, so the data encoder (`synthyrion_vcompile`) could not tell which way a check had
//! to go and treated every reachable assert as a panic. [`Terminator::Assert`]'s `check` now carries the
//! condition as an [`Operand`] -- a projection of a checked-arithmetic pair included, read by the SAME
//! operand parser every statement uses -- and the expected value; anything unreadable is `None`, and the
//! assert stays a panic site whenever reached.
//!
//! # Named literal constants
//!
//! [`resolve_literal_consts`]: rustc writes a module constant once as `const FRAME_SIZE: u64 = const
//! 4096_u64;` and each use as the bare path `const FRAME_SIZE`, which the operand parser can only call
//! opaque -- so a divide-by-zero check on a nonzero constant could never be discharged. Only a declaration
//! of exactly that one-line shape is used (a constant with a body, a non-integer, or a path not declared in
//! the dump stays opaque), and a use is replaced only where the whole path ends at a delimiter, so `const
//! FRAME_SIZE_X` is never touched. The value is the program's own literal; nothing is assumed.
//!
//! The `assert` and `drop` terminator parsers live here too, moved VERBATIM out of `lib.rs` (which was
//! over its `regress` R2 ceiling) so the polarity is read in the one place the assert is.

use super::*;

/// **Named constants whose value the SAME dump states as one integer literal, substituted at every use**
/// (KERNEL-MATH-4, C10).
///
/// rustc writes a module constant once as `const FRAME_SIZE: u64 = const 4096_u64;` and every use as the
/// bare path `const FRAME_SIZE`, which the operand parser can only call opaque -- so a divide-by-zero
/// check `Eq(const FRAME_SIZE, const 0_u64)` on a nonzero constant could never be discharged. Only a
/// declaration of exactly that one-line shape is used (a constant with a body, a non-integer, or a
/// path not declared in this dump stays opaque), and a use is replaced only where the whole path is
/// followed by a delimiter, so `const FRAME_SIZE_X` is never touched. The value is the program's own
/// literal: nothing is assumed.
pub fn resolve_literal_consts(mir: &str) -> String {
    let mut table: Vec<(String, String)> = Vec::new();
    for line in mir.lines() {
        let Some(rest) = line.strip_prefix("const ") else { continue };
        let Some(colon) = rest.find(": ") else { continue };
        let name = &rest[..colon];
        let Some(eq) = rest.find(" = const ") else { continue };
        let Some(lit) = rest[eq + 9..].strip_suffix(';') else { continue };
        let lit_ok = !lit.is_empty()
            && lit.split('_').next().is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()))
            && INT_SUFFIXES_FOR_CONSTS.iter().any(|s| lit.ends_with(s));
        if !name.is_empty() && !name.contains(' ') && lit_ok {
            table.push((alloc::format!("const {name}"), alloc::format!("const {lit}")));
        }
    }
    if table.is_empty() {
        return mir.to_string();
    }
    let mut out = String::with_capacity(mir.len());
    for line in mir.split_inclusive('\n') {
        if line.starts_with("const ") {
            out.push_str(line);
            continue;
        }
        let mut l = line.to_string();
        for (from, to) in &table {
            let mut acc = String::with_capacity(l.len());
            let mut rest = l.as_str();
            while let Some(i) = rest.find(from.as_str()) {
                let after = &rest[i + from.len()..];
                let delimited = after.chars().next().is_none_or(|c| matches!(c, ',' | ')' | ';' | ' ' | ']' | '\n' | '\r'));
                acc.push_str(&rest[..i]);
                acc.push_str(if delimited { to } else { from });
                rest = after;
            }
            acc.push_str(rest);
            l = acc;
        }
        out.push_str(&l);
    }
    out
}

/// The integer suffixes a substitutable constant's literal may carry.
const INT_SUFFIXES_FOR_CONSTS: [&str; 12] =
    ["_u8", "_u16", "_u32", "_u64", "_u128", "_usize", "_i8", "_i16", "_i32", "_i64", "_i128", "_isize"];

/// Terminators.
///
/// Only the forms actually seen are handled. Everything else becomes `Unmodelled` carrying the source
/// text, so the gap is visible rather than inferred from a CFG that looks smaller than it should.
/// `assert(<cond>, "msg", args..) -> [success: bbN, unwind: bbM]` or `.. unwind continue]`.
///
/// Returns `None` when the success target cannot be read — an assert whose continuation is unknown
/// must NOT become a silent divergence, so it falls through to `Unmodelled` and marks the CFG
/// untrustworthy rather than truncating it invisibly.
pub(crate) fn parse_assert(line: &str) -> Option<Terminator> {
    let arrow = line.find("-> [")?;
    let targets = &line[arrow + 4..];
    let success = targets
        .split("success:")
        .nth(1)
        .and_then(parse_first_bb)?;
    // `unwind continue` leaves the function: an absent edge, not a missing one.
    let unwind = targets
        .split("unwind")
        .nth(1)
        .filter(|s| s.trim_start().starts_with(':'))
        .and_then(parse_first_bb);
    // The condition, only when it is a plain local. Anything else is honestly None.
    let cond = line
        .strip_prefix("assert(")
        .and_then(|r| r.split(',').next())
        .map(|c| c.trim().trim_start_matches("move ").trim_start_matches("copy ").trim())
        .and_then(|c| c.strip_prefix('_'))
        .and_then(|c| c.parse::<Local>().ok());
    // The condition with its polarity. `!` is rustc's spelling of "expected = false"; the operand is
    // read by the SAME operand parser every statement goes through, and anything it does not
    // recognise leaves `check` empty rather than guessed.
    let check = line.strip_prefix("assert(").and_then(|r| r.split(',').next()).and_then(|c| {
        let c = c.trim();
        let (expected, op) = match c.strip_prefix('!') {
            Some(rest) => (false, rest.trim()),
            None => (true, c),
        };
        match rvalue::parse_operand(op) {
            Operand::Unmodelled(_) => None,
            o => Some((o, expected)),
        }
    });
    Some(Terminator::Assert { cond, success, unwind, check })
}

/// `drop(_20) -> [return: bb46, unwind terminate(cleanup)]` or `.. unwind: bbN]`.
pub(crate) fn parse_drop(line: &str) -> Option<Terminator> {
    let arrow = line.find("-> [")?;
    let targets = &line[arrow + 4..];
    let target = targets.split("return:").nth(1).and_then(parse_first_bb)?;
    // `unwind terminate(..)` and `unwind continue` name no block HERE; only `unwind: bbN` does.
    let unwind = targets
        .split("unwind")
        .nth(1)
        .filter(|s| s.trim_start().starts_with(':'))
        .and_then(parse_first_bb);
    let place = line
        .strip_prefix("drop(")
        .and_then(|r| r.split(')').next())
        .map(|c| c.trim().trim_start_matches("move ").trim_start_matches("copy ").trim())
        .and_then(|c| c.strip_prefix('_'))
        .and_then(|c| c.parse::<Local>().ok());
    Some(Terminator::Drop { place, target, unwind })
}

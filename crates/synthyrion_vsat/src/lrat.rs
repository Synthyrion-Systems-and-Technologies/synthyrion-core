// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **An LRAT checker: verifies a SAT solver's UNSAT certificate, with hints, and shares no code with any solver.**
//! (VALIDATOR-PARITY end-run unit 2, 2026-10-22; the structural step after [`crate::drup`].)
//!
//! # Why this exists, and why `drup` is not enough
//!
//! [`crate::drup`] checks a refutation by reverse unit propagation and **rescans the whole clause database to a
//! fixed point for every lemma**. That is right for a trusted base you can read in one sitting, and wrong for a
//! proof from an *external* solver (CaDiCaL, kissat, any of them emit LRAT), whose lemmas are thousands of times
//! more numerous. LRAT adds the one thing that makes checking linear: each lemma is accompanied by its **hints**,
//! the ids of the clauses that become unit, in the order they do, ending at the clause that is falsified. The
//! checker no longer *searches* for the propagation; it *replays* it, and rejects the lemma if the replay does
//! not go exactly as claimed. The solver is untrusted; this file is the trusted part.
//!
//! # The format (text LRAT, the cadical / drat-trim `--lrat` convention)
//!
//! Input clauses carry the ids `1..=n` in the order given. Then, one per line:
//!
//! ```text
//! <id> <lit>* 0 <hint>* 0        add clause <id> = the literals; the hints are clause ids
//! <id> d <id>* 0                 delete clauses (the leading <id> is the last added id, and is not checked)
//! ```
//!
//! Literals are DIMACS integers (`k` is variable `k-1` positive, `-k` negative; `0` ends the list).
//!
//! # What is checked, per added clause `C` (the whole definition)
//!
//! 1. `id` is **strictly greater** than every id used so far (ids are never reused: a reused id would let a hint
//!    name a clause other than the one the solver meant).
//! 2. Assume every literal of `C` false. (A literal and its negation both in `C` makes that contradictory on its
//!    own: a tautology is accepted, and is harmless.)
//! 3. Walk the hints **in order**. Each hint must name a clause that exists and has not been deleted, and that
//!    under the current assignment is either **unit** (exactly one distinct unassigned literal and no true one:
//!    that literal is assigned true) or **falsified** (no true literal, no unassigned: a conflict).
//! 4. The first conflict must be reached **at the last hint**. A hint that is already satisfied, or has two or
//!    more open literals, is a REJECTION, not skipped: a certificate that names a clause that does nothing is
//!    either wrong or hiding something, and neither is accepted.
//!
//! A proof is accepted when an added clause with **no literals** passes the above (or the input already contains
//! the empty clause). A proof that never derives the empty clause is [`LratError::NoRefutation`].
//!
//! # Deliberately not supported, and refused rather than ignored
//!
//! * **RAT / extended resolution.** A negative hint is how LRAT says "this lemma is only RAT". Accepting it
//!   without the RAT side conditions would be accepting a weaker proof under a stronger name, so it is
//!   [`LratError::RatNotSupported`]. Every UNSAT answer in this tree is RUP.
//! * **Deleting a clause that is not there.** `drat-trim` warns and carries on. Here it is
//!   [`LratError::DeleteUnknown`]: a certificate whose bookkeeping is wrong is not trusted for its logic.
//!
//! # Not covered
//!
//! As in `drup`: this proves the formula handed to it unsatisfiable. That the formula encodes the program
//! property is the encoding crates' job (`synthyrion_vcompile`).

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::Lit;

/// Why a certificate was rejected. Every variant is a REJECTION.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LratError {
    /// The text is not LRAT. `line` is 1-based.
    Parse { line: usize },
    /// An input clause (`step == None`) or a proof step names a variable at or beyond `num_vars`.
    VariableOutOfRange { step: Option<usize> },
    /// Step `step` adds an id that is not greater than every id so far.
    IdNotIncreasing { step: usize },
    /// A hint names an id that was never added, or was deleted.
    UnknownHint { step: usize, id: u64 },
    /// A hint clause is neither unit nor falsified at that point of the replay (it is satisfied, or still open).
    HintNotUnit { step: usize, id: u64 },
    /// Hints ran out without reaching a conflict: the claimed propagation does not refute the assumption.
    NoConflict { step: usize },
    /// A conflict was reached before the last hint.
    HintsAfterConflict { step: usize },
    /// A negative hint (RAT). Not supported; see the module doc.
    RatNotSupported { step: usize },
    /// A deletion names an id that does not exist.
    DeleteUnknown { step: usize, id: u64 },
    /// Every step checked, but no clause with no literals was ever derived: it is not a refutation.
    NoRefutation,
}

/// What a successful check did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LratStats {
    /// Clauses added and verified.
    pub additions: usize,
    /// Clauses deleted.
    pub deletions: usize,
    /// Hint clauses replayed (the unit of work: linear in the certificate).
    pub hint_visits: u64,
}

/// One line of an LRAT proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Add { id: u64, lits: Vec<Lit>, hints: Vec<i64> },
    Delete { ids: Vec<u64> },
}

fn dimacs_lit(x: i64) -> Lit {
    // `x != 0` is the caller's invariant. Variable k-1.
    Lit::new((x.unsigned_abs() - 1) as u32, x > 0)
}

/// Parse text LRAT into steps. Blank lines and `c` comment lines are skipped.
// synthyrion-mediation: argued -- this body only splits text into whitespace tokens, parses each with `str::parse::<i64>` (a malformed token returns `Err(Parse)` and stops), and pushes plain `Step` values into a `Vec`: it spawns no process or thread, performs no I/O, takes no callback and contains no `unsafe`. Its output is inert data that `check_lrat_steps` re-verifies line by line, so attacker-chosen bytes can at worst make the certificate fail to check.
pub fn parse_lrat(text: &str) -> Result<Vec<Step>, LratError> {
    let mut steps = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let ln = i + 1;
        let t = line.trim();
        if t.is_empty() || t.starts_with('c') {
            continue;
        }
        let mut tok = t.split_whitespace();
        let id: u64 = tok.next().and_then(|x| x.parse().ok()).ok_or(LratError::Parse { line: ln })?;
        let first = tok.next().ok_or(LratError::Parse { line: ln })?;
        if first == "d" {
            let mut ids = Vec::new();
            let mut closed = false;
            for x in tok {
                let v: u64 = x.parse().map_err(|_| LratError::Parse { line: ln })?;
                if closed {
                    return Err(LratError::Parse { line: ln });
                }
                if v == 0 {
                    closed = true;
                } else {
                    ids.push(v);
                }
            }
            if !closed {
                return Err(LratError::Parse { line: ln });
            }
            steps.push(Step::Delete { ids });
            continue;
        }
        let mut lits = Vec::new();
        let mut hints = Vec::new();
        let mut phase = 0u8; // 0 literals, 1 hints, 2 done
        let mut cur: Option<&str> = Some(first);
        let mut rest = tok;
        while let Some(x) = cur {
            let v: i64 = x.parse().map_err(|_| LratError::Parse { line: ln })?;
            match phase {
                0 if v == 0 => phase = 1,
                0 => lits.push(dimacs_lit(v)),
                1 if v == 0 => phase = 2,
                1 => hints.push(v),
                _ => return Err(LratError::Parse { line: ln }),
            }
            cur = rest.next();
        }
        if phase != 2 {
            return Err(LratError::Parse { line: ln });
        }
        steps.push(Step::Add { id, lits, hints });
    }
    Ok(steps)
}

/// Parse DIMACS CNF into `(num_vars, clauses)`. Clauses may span lines; `c` and `p` lines are read as comments / header.
// synthyrion-mediation: argued -- this body only splits text into whitespace tokens, parses each with `str::parse::<i64>` (a malformed token returns `Err(Parse)` and stops), and pushes plain clause literals into a `Vec<Vec<Lit>>`: it spawns no process or thread, performs no I/O, takes no callback and contains no `unsafe`. Its output is inert data that the checker treats as the formula under test, so attacker-chosen bytes can at worst change which formula is checked.
pub fn parse_dimacs(text: &str) -> Result<(usize, Vec<Vec<Lit>>), LratError> {
    let mut num_vars = 0usize;
    let mut clauses: Vec<Vec<Lit>> = Vec::new();
    let mut cur: Vec<Lit> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let t = line.trim();
        if t.is_empty() || t.starts_with('c') {
            continue;
        }
        if t.starts_with('p') {
            let mut w = t.split_whitespace();
            let _ = (w.next(), w.next());
            num_vars = w.next().and_then(|x| x.parse().ok()).ok_or(LratError::Parse { line: i + 1 })?;
            continue;
        }
        for x in t.split_whitespace() {
            let v: i64 = x.parse().map_err(|_| LratError::Parse { line: i + 1 })?;
            if v == 0 {
                clauses.push(core::mem::take(&mut cur));
            } else {
                cur.push(dimacs_lit(v));
            }
        }
    }
    if !cur.is_empty() {
        return Err(LratError::Parse { line: text.lines().count() });
    }
    Ok((num_vars, clauses))
}

/// Truth of `l` under `val` (`0` open, `1` true, `-1` false).
fn truth(val: &[i8], l: Lit) -> i8 {
    let x = val[l.var() as usize];
    if l.wants() {
        x
    } else {
        -x
    }
}

/// Assign `l` true. `Err(())` when that contradicts the assignment.
fn set_true(val: &mut [i8], touched: &mut Vec<u32>, l: Lit) -> Result<(), ()> {
    let want = if l.wants() { 1 } else { -1 };
    let slot = &mut val[l.var() as usize];
    if *slot == -want {
        return Err(());
    }
    if *slot == 0 {
        touched.push(l.var());
    }
    *slot = want;
    Ok(())
}

/// Check an LRAT certificate (already parsed) against `clauses`, which take ids `1..=clauses.len()`.
pub fn check_lrat_steps(num_vars: usize, clauses: &[Vec<Lit>], steps: &[Step]) -> Result<LratStats, LratError> {
    if clauses.iter().flatten().any(|l| l.var() as usize >= num_vars) {
        return Err(LratError::VariableOutOfRange { step: None });
    }
    let mut db: BTreeMap<u64, Vec<Lit>> = BTreeMap::new();
    for (i, c) in clauses.iter().enumerate() {
        db.insert(i as u64 + 1, c.clone());
    }
    let mut max_id = clauses.len() as u64;
    let mut refuted = clauses.iter().any(|c| c.is_empty());
    let mut stats = LratStats { additions: 0, deletions: 0, hint_visits: 0 };
    let mut val = alloc::vec![0i8; num_vars];
    let mut touched: Vec<u32> = Vec::new();

    for (si, step) in steps.iter().enumerate() {
        match step {
            Step::Delete { ids } => {
                for id in ids {
                    if db.remove(id).is_none() {
                        return Err(LratError::DeleteUnknown { step: si, id: *id });
                    }
                    stats.deletions += 1;
                }
            }
            Step::Add { id, lits, hints } => {
                if lits.iter().any(|l| l.var() as usize >= num_vars) {
                    return Err(LratError::VariableOutOfRange { step: Some(si) });
                }
                if *id <= max_id {
                    return Err(LratError::IdNotIncreasing { step: si });
                }
                if hints.iter().any(|h| *h <= 0) {
                    return Err(LratError::RatNotSupported { step: si });
                }
                // Reset the assignment cheaply, then assume the lemma false.
                for v in touched.drain(..) {
                    val[v as usize] = 0;
                }
                let mut tautology = false;
                for l in lits {
                    if set_true(&mut val, &mut touched, l.negate()).is_err() {
                        tautology = true;
                        break;
                    }
                }
                if !tautology {
                    let mut conflict = false;
                    for h in hints.iter() {
                        if conflict {
                            return Err(LratError::HintsAfterConflict { step: si });
                        }
                        let hid = *h as u64;
                        let Some(c) = db.get(&hid) else {
                            return Err(LratError::UnknownHint { step: si, id: hid });
                        };
                        stats.hint_visits += 1;
                        let mut open: Vec<Lit> = Vec::new();
                        let mut satisfied = false;
                        for &l in c {
                            match truth(&val, l) {
                                1 => {
                                    satisfied = true;
                                    break;
                                }
                                // The same literal twice in one clause is ONE open literal.
                                0 if !open.contains(&l) => open.push(l),
                                _ => {}
                            }
                        }
                        if satisfied {
                            return Err(LratError::HintNotUnit { step: si, id: hid });
                        }
                        match open.as_slice() {
                            // Falsified. If more hints follow, the next iteration reports HintsAfterConflict.
                            [] => conflict = true,
                            [u] => {
                                // `u` is open, so assigning it cannot contradict.
                                let _ = set_true(&mut val, &mut touched, *u);
                            }
                            _ => return Err(LratError::HintNotUnit { step: si, id: hid }),
                        }
                    }
                    if !conflict {
                        return Err(LratError::NoConflict { step: si });
                    }
                }
                db.insert(*id, lits.clone());
                max_id = *id;
                stats.additions += 1;
                if lits.is_empty() {
                    refuted = true;
                }
            }
        }
    }
    if refuted {
        Ok(stats)
    } else {
        Err(LratError::NoRefutation)
    }
}

/// Check text LRAT against `clauses` (ids `1..=clauses.len()`).
pub fn check_lrat(num_vars: usize, clauses: &[Vec<Lit>], proof: &str) -> Result<LratStats, LratError> {
    check_lrat_steps(num_vars, clauses, &parse_lrat(proof)?)
}

#[cfg(test)]
#[path = "lrat_tests.rs"]
mod tests;

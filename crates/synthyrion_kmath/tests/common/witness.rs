// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! COUNTER-EXAMPLES AND CONCRETE PLAYBACK (lane VALPARITY-15, 2026-10-15; Kani-parity capability 6).
//!
//! **The gap this closes.** When real Kani finds a failing check it hands back the INPUT that fails it, and
//! `cargo kani --concrete-playback` turns that input into a unit test that panics when run. Our checker answered
//! `CANDIDATE` ("a panic block may be reachable") and nothing else: no input, and no way to tell a real bug from an
//! artefact of what the encoding does not model. On the 45-program corpus that was every UNSAFE fixture
//! (`docs/audit/KANI_PARITY_2026-10-14.md`, capability 6).
//!
//! **What it does.** For every block of a function that may panic, it builds the SAME data encoding the panic-freedom
//! query uses (`synthyrion_vcompile::path::lower_with_data`: control clauses + value constraints + the failure literal of an
//! encoded `assert`), asks `synthyrion_vsat` for a satisfying assignment, and reads the function's parameters back out of the
//! model through `DataLowering::inputs` (their bit-vectors, LSB first). Up to `max_per_block` distinct inputs are
//! drawn per block (each new query blocks the inputs already returned). The caller then REPLAYS each input on the real
//! compiled function; only a replay that panics makes a confirmed counter-example.
//!
//! **Why replay is the arbiter.** The encoding over-approximates (an unmodelled call result is free, a `Vec` length is
//! free), so a model can describe an execution the program cannot perform. Kani's answer is exact within its bound; ours
//! becomes exact only after a replay. A model that does not replay is reported SPURIOUS, by name, never as a bug: that
//! report is the work list for the encoding. And a replay that panics on a function the checker called PROVEN convicts a
//! FALSE PROOF by execution, independently of the checker that made it.
//!
//! **Limits, stated.** No witness is attempted where the data layer refuses (a CFG with a loop, an unwind bound hit,
//! a parameter without a bit-vector), nor for a panic that happens inside a callee (`o.unwrap()` panics in `unwrap`,
//! whose body is not in this CFG). Those are reported `NoWitness` with the reason.
//!
//! LOCATION: beside `xproc.rs` under `tests/common/`, for the same reason (lane kmath6 holds `synthyrion_kmath/src/lib.rs`).
use synthyrion_vcompile::path::lower_with_data;
use synthyrion_vcompile::{Bound, Target};
use synthyrion_vmir::{BlockId, Cfg, Local, Terminator};
use synthyrion_vsat::{Answer, Lit, Model, Solver};

/// One input the solver says reaches a panic block, read back from the model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    /// The panic block the model reaches.
    pub block: BlockId,
    /// What kind of panic site it is (`assert`, `diverge`, `call-diverges`, `drop`).
    pub site: &'static str,
    /// One value per parameter, in parameter order: the raw bits (LSB-first decode), zero-extended.
    pub args: Vec<u128>,
    /// False when some parameter had no bit-vector; its value is then 0 and was never constrained.
    pub complete: bool,
}

/// The search result for one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Search {
    /// Models found, in panic-block order (asserts and diverging sites first, drops last).
    Models(Vec<Witness>),
    /// No model, with why: every panic block UNSAT, or the data layer refused, or the solver gave up.
    NoWitness(String),
}

fn site(t: &Terminator) -> &'static str {
    match t {
        Terminator::Assert { .. } => "assert",
        Terminator::Diverge(_) => "diverge",
        Terminator::Call { target: None, .. } => "call-diverges",
        Terminator::Drop { .. } => "drop",
        _ => "other",
    }
}

/// The value a literal has in a model.
pub fn lit_value(m: &Model, l: Lit) -> bool {
    m.get(l.var()) == l.wants()
}

/// Decode an LSB-first bit list from a model.
pub fn decode(m: &Model, bits: &[Lit]) -> u128 {
    bits.iter().enumerate().fold(0u128, |acc, (i, l)| if lit_value(m, *l) { acc | (1u128 << i) } else { acc })
}

/// Search counter-example inputs for every panic block of `cfg` (at most `max_per_block` distinct inputs each).
pub fn search(cfg: &Cfg, max_per_block: usize) -> Search {
    if !cfg.is_trustworthy() {
        return Search::NoWitness(format!("CFG has {} unparsed item(s)", cfg.unparsed.len()));
    }
    let dl = match lower_with_data(cfg, Bound::default(), Target::host()) {
        Ok(d) => d,
        Err(e) => return Search::NoWitness(format!("lowering failed: {e}")),
    };
    if !dl.coverage.applicable {
        return Search::NoWitness(format!(
            "data layer refused: {}",
            dl.coverage.refusal.clone().unwrap_or_else(|| "not applicable".into())
        ));
    }
    if !dl.is_sound() {
        return Search::NoWitness("unwind bound exceeded".into());
    }
    // Parameters in order; a parameter with no bit-vector stays 0 and marks the witness incomplete.
    let params: Vec<(Local, Option<Vec<Lit>>)> = cfg
        .params
        .iter()
        .map(|p| (*p, dl.inputs.iter().find(|(l, _)| l == p).map(|(_, bv)| bv.bits().to_vec())))
        .collect();
    let complete = params.iter().all(|(_, b)| b.is_some());
    let input_bits: Vec<Lit> = params.iter().filter_map(|(_, b)| b.clone()).flatten().collect();

    let mut blocks: Vec<(BlockId, &'static str)> =
        cfg.divergent_blocks().into_iter().filter_map(|b| cfg.block(b).map(|blk| (b, site(&blk.terminator)))).collect();
    if blocks.is_empty() {
        return Search::NoWitness("no panic block in this function's own CFG (a panic inside a callee is not here)".into());
    }
    blocks.sort_by_key(|(_, s)| (*s == "drop") as u8);

    let mut found = Vec::new();
    let mut gave_up = Vec::new();
    for (b, kind) in blocks {
        let Some(rv) = dl.var_for(b) else { continue };
        let mut s = Solver::new(dl.num_vars);
        for c in &dl.clauses {
            s.add_clause(c);
        }
        s.add_clause(&[Lit::positive(rv)]);
        if kind == "assert" {
            if let Some((_, fail)) = dl.assert_fail.iter().find(|(blk, _)| *blk == b) {
                s.add_clause(&[*fail]);
            }
        }
        for _ in 0..max_per_block {
            match s.solve() {
                Answer::Sat(m) => {
                    let args = params.iter().map(|(_, bits)| bits.as_deref().map_or(0, |bs| decode(&m, bs))).collect();
                    found.push(Witness { block: b, site: kind, args, complete });
                    // Block exactly this input so the next model differs in at least one input bit.
                    if input_bits.is_empty() {
                        break;
                    }
                    let block_clause: Vec<Lit> =
                        input_bits.iter().map(|l| if lit_value(&m, *l) { l.negate() } else { *l }).collect();
                    s.add_clause(&block_clause);
                }
                Answer::Unsat => break,
                Answer::Unknown { reason, decisions } => {
                    gave_up.push(format!("bb{b}: solver gave up after {decisions} decisions ({reason})"));
                    break;
                }
            }
        }
    }
    if found.is_empty() {
        if gave_up.is_empty() {
            Search::NoWitness("every panic block is unreachable under the data encoding".into())
        } else {
            Search::NoWitness(gave_up.join("; "))
        }
    } else {
        Search::Models(found)
    }
}

#[cfg(test)]
mod witness_tests {
    use super::*;
    use synthyrion_vsat::Var;

    #[test]
    fn decode_reads_lsb_first_and_honours_negated_literals() {
        // Model: v0=true, v1=false, v2=true.
        let mut s = Solver::new(3);
        s.add_clause(&[Lit::positive(0)]);
        s.add_clause(&[Lit::negative(1)]);
        s.add_clause(&[Lit::positive(2)]);
        let Answer::Sat(m) = s.solve() else { panic!("sat expected") };
        let v = |i: Var| Lit::positive(i);
        assert_eq!(decode(&m, &[v(0), v(1), v(2)]), 0b101);
        // A negated literal reads the complement: bit0 = !v0 = 0, bit1 = !v1 = 1.
        assert_eq!(decode(&m, &[Lit::negative(0), Lit::negative(1)]), 0b10);
        assert_eq!(decode(&m, &[]), 0);
    }
}

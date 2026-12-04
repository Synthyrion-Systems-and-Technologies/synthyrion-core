// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — MIR extraction and CFG construction. **Part 1 of 4** in the first-party model checker.
//!
//! ```text
//!   1. synthyrion_vmir      Rust MIR  ->  a CFG we can reason about       <- this crate
//!   2. synthyrion_vsat      SAT/SMT core
//!   3. synthyrion_vcompile  CFG -> SSA -> path constraints -> clauses
//!   4. synthyrion_prover    the driver: harness in, verdict + counterexample out
//! ```
//!
//! # Text, not `rustc_private`
//!
//! Kani binds `rustc_private` and gets exact structures at the cost of pinning a nightly and breaking
//! on compiler internals. This parses `rustc --emit=mir` output instead.
//!
//! rustc says of that output, at the top of every file it produces:
//!
//! > *WARNING: This output format is intended for human consumers only and is subject to change
//! > without notice.*
//!
//! Taking that seriously is the whole design. A parser that assumed the format was stable would fail
//! silently on the next toolchain — producing an empty or partial CFG, which the prover would
//! faithfully report as "no paths, nothing to refute", i.e. **proven**. A format change would become a
//! false proof.
//!
//! So every parse reports what it did NOT understand ([`Cfg::unparsed`]), nothing is silently
//! dropped, and [`Cfg::is_trustworthy`] is what a caller must check before treating a result as
//! evidence. The parser is allowed to be incomplete. It is not allowed to be quietly incomplete.
//!
//! # The parser has no dependencies and needs no toolchain
//!
//! Invoking rustc lives behind the `std` feature; the parser is `no_std` and takes a `&str`. That
//! split matters because the parser holds all the logic and is the part that must be provable —
//! tying it to a subprocess would make it untestable without an installed compiler and unusable in a
//! constrained context.
//!
//! Reuses the invocation pattern already in `synthyrion_editor`, which shells out to rustc for diagnostics
//! (`--emit metadata`). This is the same call with `--emit mir`.

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::string::{String, ToString};
use alloc::vec::Vec;

#[cfg(feature = "std")]
pub mod invoke;

/// The memory model: which places can be proven to be DIFFERENT storage, and which cannot.
pub mod memory;
pub mod rvalue;
// KERNEL-MATH-4 (C10): an assert's condition WITH its polarity, named literal constants, and the
// assert/drop terminator parsers they belong beside (moved here verbatim to keep this file in its R2 ceiling).
pub mod assert_cond;
use assert_cond::{parse_assert, parse_drop};
pub use assert_cond::resolve_literal_consts;
/// **V-170.** Undefined behaviour, found by EXECUTING the MIR along the path an input drives.
///
/// The one thing to know before calling it: an empty result is a PROOF, not a shrug. Every gap the
/// interpreter could not see puts an [`ub::Ub::Unproven`] in the vector, so `NotFound` and
/// `ProvedAbsent` are different values — use [`ub::verdict`], never `is_empty()`.
pub mod ub;

pub use ub::{ub_interp, Ub, UbVerdict};

pub use rvalue::{BinOp, CastKind, ConstValue, IntTy, Operand, Place, Rvalue, RvalueCounts, UnOp};

/// A basic block identifier, as written in MIR (`bb0`, `bb1`, ...).
pub type BlockId = u32;

/// A local, as written in MIR (`_0`, `_1`, ...). `_0` is the return place.
pub type Local = u32;

/// How a `switchInt`'s discriminant place was WRITTEN, and therefore what may be claimed about it.
///
/// # The two questions one field used to answer at once
///
/// Until 2026-08-21 [`Terminator::SwitchInt`] held only `on: Local`, and [`parse_switch`] gave up
/// entirely when the discriminant was not a bare local. rustc writes `switchInt(copy (_5.0: bool))`
/// and `switchInt(copy (*_1)[_7])` constantly, so the terminator was LOST: the line landed in
/// [`Cfg::unparsed`], the block kept the default `Unmodelled` terminator, and
/// [`Terminator::successors`] returned nothing at all. **Measured over this tree's 305 MIR dumps:
/// 184 blocks in 57 crates, each with real arms the graph did not have.**
///
/// The obvious repair — take the base local and carry on — was refused, and the refusal was right.
/// `(*_1)[_7]` READS TWO LOCALS. Crediting only `_1` under-counts the read of `_7`, and
/// `synthyrion_flow` would then see `_7` written and never read and report a **fabricated orphan write**
/// — a false finding from the checker whose entire job is not producing those.
///
/// So the claim is split rather than the type widened. `on` still holds exactly one local, and this
/// says which of the two claims about it survives:
///
/// | written | `on` is the VALUE | `on` names EVERY local read |
/// |---|---|---|
/// | `switchInt(move _2)` | yes | yes |
/// | `switchInt(copy (_5.0: bool))` | **no** — the value is a PART of `_5` | yes — the place mentions `_5` and nothing else |
/// | `switchInt(copy (*_1)[_7])` | **no** | **no** — `_7` is read and cannot be held |
///
/// Both projected forms therefore leave [`Cfg::data_is_trustworthy`] false, exactly as they did
/// when they did not parse at all; only the third leaves the READ set unaccounted, and only that
/// one keeps a function out of `synthyrion_flow`. Measured on the same corpus: **159 of the 184 mention
/// one local, 25 mention two.**
///
/// # Why this is not "widen `on` to a set"
///
/// That was the alternative and it was not taken. A set of locals in the terminator would make
/// every consumer that reads `on` as a value silently pick one of them. This says instead: *I know
/// where this branches, and here is precisely what I cannot account for.* Nothing is claimed that
/// is not known, so nothing downstream can be fabricated from it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SwitchOn {
    /// `switchInt(move _2)` — `on` IS the value branched on and IS the only local read.
    PlainLocal,
    /// `switchInt(copy (_5.0: bool))` — a projection mentioning exactly ONE local.
    ///
    /// `on` is that local, so every read is accounted for; the value branched on is a PART of it
    /// and is not `on`'s value.
    Projected,
    /// `switchInt(copy (*_1)[_7])` — a projection mentioning TWO OR MORE distinct locals.
    ///
    /// `on` is the base. Neither claim holds: the value is not `on`'s value, and at least one
    /// local this place reads is not named anywhere in the terminator.
    ProjectedMultiLocal,
}

impl SwitchOn {
    /// Whether `on`'s own value is the value being branched on.
    ///
    /// False for every projection. A caller encoding the branch condition — `synthyrion_vcompile`,
    /// `synthyrion_vlift` — must refuse here rather than constrain `on`, or it encodes a different
    /// program than the one it was asked about.
    pub fn is_the_value(self) -> bool {
        matches!(self, SwitchOn::PlainLocal)
    }

    /// Whether `on` names EVERY local the discriminant place reads.
    ///
    /// False only for [`SwitchOn::ProjectedMultiLocal`]. A dataflow analysis that credits `on` as
    /// a read when this is false has UNDER-COUNTED a read, and an under-counted read is how a
    /// variable that is genuinely consulted comes to be reported as written-and-never-read.
    pub fn reads_accounted(self) -> bool {
        !matches!(self, SwitchOn::ProjectedMultiLocal)
    }
}

/// How control leaves a block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Terminator {
    /// Unconditional jump.
    Goto(BlockId),
    /// Branch on a value. `targets` are (value, block); `otherwise` is the fallthrough.
    ///
    /// The pair a model checker needs: each arm is a path with a distinct constraint on the
    /// discriminant.
    ///
    /// # `on` alone answers only one of the two questions asked here — see [`SwitchOn`]
    ///
    /// `on` is ONE local. A projected discriminant place (`(_5.0: bool)`, `(*_1)[_7]`) is not one
    /// local's value and may not be one local's READ either, so `on_place` states which of the two
    /// claims survives. A consumer that ignores it and reads `on` as the value, or as the whole
    /// read set, will be wrong on 184 blocks of this tree (measured 2026-08-21).
    SwitchInt {
        /// The local switched on when [`SwitchOn::PlainLocal`]; otherwise the discriminant place's
        /// BASE local — the innermost `_N` the place is built from.
        on: Local,
        /// What `on` may be claimed to be. **Check this before using `on` as a value or as a read
        /// set.**
        on_place: SwitchOn,
        targets: Vec<(i128, BlockId)>,
        otherwise: BlockId,
    },
    /// Function return.
    Return,
    /// Panic, abort, or unreachable — a block from which no normal path continues.
    ///
    /// Load-bearing for verification: reaching one of these IS the property being checked, so it
    /// cannot be folded into "no successors" alongside `Return`.
    Diverge(&'static str),
    /// A call. `target` is where control resumes; `None` means the call diverges.
    ///
    /// `args` is positional — `args[i]` is `Some(local)` when argument `i` is a local, `None` when
    /// it is a constant. Positions must be kept: in `foo(const N, move _2)`, `_2` is the SECOND
    /// parameter, and a dataflow edge drawn to the first would connect the wrong variables while
    /// looking perfectly plausible.
    Call {
        func: String,
        /// Argument `i`, when it is a local.
        args: Vec<Option<Local>>,
        /// The local the return value is written to, when it is a plain local.
        dest: Option<Local>,
        target: Option<BlockId>,
    },
    /// A runtime check. **Continues on success and only diverges on failure.**
    ///
    /// Modelled as its own variant rather than folded into `Diverge`, and that was not a style
    /// choice. Until 2026-08-13 `assert(` parsed as `Diverge`, which has no successors — so on real
    /// MIR the graph was severed at the first bounds check, and debug builds emit one at every
    /// index. Measured on `synthyrion_baseenc`: `base64_decode` 40 of 45 blocks unreachable,
    /// `hex_decode` 21 of 26, and **0 of 2 decoder CFGs usable as evidence**. Everything built on
    /// this crate had only ever been exercised on hand-written MIR.
    ///
    /// The two cheap repairs were both refused. `Goto(success)` restores reachability by DROPPING
    /// the failure path, and a graph with fewer paths is easier to prove — the exact vacuity this
    /// suite exists to refuse. Re-using `SwitchInt` needs a condition local, and rustc writes
    /// conditions like `!move (_6.1: bool)` that are not one.
    ///
    /// `unwind` is `None` for `unwind continue`, which leaves the function rather than reaching a
    /// block here — an absent edge, not a missing one.
    Assert {
        /// The condition, when it is a plain local. `None` for a compound expression; the CFG shape
        /// does not depend on it, and inventing a local would be worse than admitting there is none.
        cond: Option<Local>,
        success: BlockId,
        unwind: Option<BlockId>,
        /// The condition and the value it must have for execution to continue -- see [`assert_cond`].
        check: Option<(Operand, bool)>,
    },
    /// Running a value's destructor. Continues to `target`; a `Drop` impl may panic.
    ///
    /// Same shape as [`Terminator::Assert`] and added for the same reason: it has a NORMAL
    /// continuation, and `drop(_20) -> [return: bb46, unwind terminate(cleanup)]` was previously
    /// unparsed, which marked every real CFG untrustworthy.
    ///
    /// `unwind` is `None` for `unwind terminate(..)` and `unwind continue`, neither of which names
    /// a block in this function.
    Drop {
        /// The place dropped, when it is a plain local.
        place: Option<Local>,
        target: BlockId,
        unwind: Option<BlockId>,
    },
    /// Recognised as a terminator, but not one this parser models yet.
    ///
    /// Named rather than dropped. An unmodelled terminator that vanished would silently truncate the
    /// CFG, and a truncated CFG has fewer paths to refute — which reads as a stronger proof.
    Unmodelled(String),
}

impl Terminator {
    /// Blocks control may reach from here.
    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            Terminator::Goto(b) => alloc::vec![*b],
            Terminator::SwitchInt { targets, otherwise, .. } => {
                let mut v: Vec<BlockId> = targets.iter().map(|(_, b)| *b).collect();
                v.push(*otherwise);
                v
            }
            Terminator::Call { target: Some(b), .. } => alloc::vec![*b],
            // BOTH edges. Returning only `success` would restore reachability while quietly
            // deleting the failure path, which is the repair this variant exists to avoid.
            Terminator::Assert { success, unwind, .. } => match unwind {
                Some(u) => alloc::vec![*success, *u],
                None => alloc::vec![*success],
            },
            Terminator::Drop { target, unwind, .. } => match unwind {
                Some(u) => alloc::vec![*target, *u],
                None => alloc::vec![*target],
            },
            _ => Vec::new(),
        }
    }

    /// Whether control CANNOT continue normally from here.
    ///
    /// An `Assert` is deliberately NOT this: it has a success edge, and treating it as unconditional
    /// divergence is exactly the defect that severed every real CFG at its first bounds check.
    pub fn is_divergent(&self) -> bool {
        matches!(self, Terminator::Diverge(_))
    }

    /// Whether a panic can occur here — the question a panic-freedom proof is actually asking.
    ///
    /// **Separate from [`is_divergent`] on purpose, and the separation is load-bearing.** They were
    /// briefly the same predicate, and `synthyrion_prover`'s own test caught what that costs: slice
    /// indexing compiles to a bounds check that panics, so if an assert stops counting as a panic
    /// site, the checker will happily certify `v[i]` as panic-free — and *"every proof it ever
    /// produced would be worthless"*.
    ///
    /// So: reachability follows [`successors`] (both edges), and panic-freedom follows this (an
    /// assert IS a panic site). Conflating them breaks one or the other, and each direction breaks
    /// it silently.
    /// `Drop` is included DELIBERATELY and conservatively: a user `Drop` impl may panic, and this
    /// parser cannot see whether the dropped type has one. Over-reporting panic sites can only make
    /// a proof harder to obtain; under-reporting produces a FALSE proof. When those are the two
    /// error directions, there is only one defensible choice.
    ///
    /// # `Call { target: None, .. }` — added 2026-09-03, and the reason it was missing
    ///
    /// A real, explicit `panic!()`/`unreachable!()`/`assert!()`/`std::process::abort` in user source
    /// does NOT lower to [`Terminator::Diverge`] or [`Terminator::Assert`] — those two cover
    /// compiler-INSERTED checks (bounds, overflow, div-by-zero) and the hand-written MIR shorthand
    /// this crate's own fixtures use. A real `panic!()` lowers to an ordinary
    /// [`Terminator::Call`] to a diverging function (`std::rt::panic_fmt` and friends), and rustc's
    /// own MIR pretty-printer marks that with the one signal it has: no `return:` edge in the
    /// terminator's `-> [...]` list, which parses here to `target: None`. Before this arm, such a
    /// block was invisible to `may_panic()` — not merely mis-scored, ABSENT from
    /// `Cfg::divergent_blocks`, the prover's own target list — so `synthyrion_vcompile::panic_free` had
    /// no target to ask about and reported PROVEN panic-free for any function whose only panic path
    /// was an explicit one. Confirmed against real `rustc --emit=mir` output before being fixed:
    /// see `a_diverging_call_with_no_return_edge_is_a_panic_site` and its paired negative control
    /// `a_call_with_a_return_edge_is_not_a_panic_site` (an ordinary returning call, which MUST stay
    /// `false` or the prover could certify nothing that calls anything).
    pub fn may_panic(&self) -> bool {
        matches!(
            self,
            Terminator::Diverge(_)
                | Terminator::Assert { .. }
                | Terminator::Drop { .. }
                | Terminator::Call { target: None, .. }
        )
    }
}

/// One local's declaration, assembled from two different MIR lines.
///
/// `let mut _3: bool;` supplies the type; `debug y => _3;` supplies the human name. Neither line
/// carries control flow, but together they are what turns `_3` in a report back into the variable
/// the author actually wrote — a flowmap over anonymous locals answers no one's question.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Decl {
    pub local: Local,
    /// Declared type, from `let`.
    pub ty: Option<String>,
    /// Source-level name, from `debug`.
    pub name: Option<String>,
}

/// One statement inside a block, kept as written **and** as a typed tree.
///
/// The original text is the record; [`Statement::rv`] is the interpretation. Both are kept, because
/// an interpretation with no source to check it against cannot be audited — and rustc states the
/// MIR format changes without notice, so being wrong is a matter of when.
///
/// # Why the tree lives here after all
///
/// This struct used to say the rvalue was "deliberately not parsed into an expression tree yet",
/// because `synthyrion_vcompile` would do the lowering and "guessing at it here would mean two places
/// understand MIR syntax and one of them would be wrong first". That reasoning was right and its
/// conclusion is unchanged: there is still exactly ONE place that understands MIR syntax, and it is
/// this crate. What changed is which crate that is. `synthyrion_vcompile::bv` bit-blasts machine
/// integers and needs operands, operators and widths; a `String` cannot be handed to it. Parsing
/// here keeps the count at one. Parsing there would have made it two.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    /// The local assigned, if this is a WHOLE-local assignment.
    ///
    /// Deliberately `None` for a projected place like `(_3.0: u32) = ...` — a prover that treated
    /// a field write as overwriting the whole local would discard constraints that still hold.
    pub place: Option<Local>,
    /// The base local of the place, for ANY assignment — including projections.
    ///
    /// `(_3.0: u32) = ...` has `place: None` but `place_base: Some(3)`: the write to `_3` is real
    /// even though it is partial. Dataflow needs this; without it a struct field with a writer and
    /// no reader — the exact defect class the flowmap exists to catch — is invisible, because the
    /// write itself was dropped at parse time.
    pub place_base: Option<Local>,
    /// The assigned place as WRITTEN, before any interpretation — `_3`, `(_3.0: u32)`, `(*_2)`.
    ///
    /// Added for `synthyrion_vlift`'s memory model, which needs to tell a whole-local write from a write
    /// through a projection *and* know which projection. `place`/`place_base` deliberately collapse
    /// that distinction (a projected write is `place: None`), and re-deriving the text from those two
    /// is impossible — the information is simply gone. Kept verbatim for the same reason `rvalue` is:
    /// a second place that re-parses MIR syntax is a second place that falls behind.
    pub place_text: String,
    /// The right-hand side, verbatim.
    pub rvalue: String,
    /// The right-hand side as a typed tree, parsed from [`Statement::rvalue`].
    ///
    /// Never absent and never approximated: an rvalue this parser does not model becomes
    /// [`Rvalue::Unmodelled`] carrying its text. See [`Cfg::data_is_trustworthy`].
    pub rv: Rvalue,
}

/// A basic block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub id: BlockId,
    pub statements: Vec<Statement>,
    pub terminator: Terminator,
}

/// One function's control-flow graph.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Cfg {
    pub name: String,
    pub params: Vec<Local>,
    pub blocks: Vec<Block>,
    /// Every local's declaration — type from `let`, name from `debug` — merged by local.
    pub decls: Vec<Decl>,
    /// Lines the parser did not understand.
    ///
    /// The honesty channel, and the reason this crate can be trusted while being incomplete. rustc
    /// states the MIR format changes without notice, so the question is never "did we parse it all"
    /// but "do we know what we missed".
    pub unparsed: Vec<String>,
}

impl Cfg {
    pub fn block(&self, id: BlockId) -> Option<&Block> {
        self.blocks.iter().find(|b| b.id == id)
    }

    pub fn entry(&self) -> Option<&Block> {
        self.block(0)
    }

    /// The subset of [`Cfg::unparsed`] that could have hidden a PATH.
    ///
    /// # Why this exists — a measurement, not a taste
    ///
    /// MEASURED over this tree's whole MIR corpus on 2026-08-21 (304 crate dumps, 22,513 CFGs):
    /// **1,975 CFGs were untrustworthy, and 1,945 of them for `unparsed` alone. Of the 2,750
    /// unparsed LINES, 2,207 — 80.2% — were a single shape: `debug NAME => <projection>;`.**
    /// rustc emits one of those at the top of every closure body for each captured upvar
    /// (`debug text => (*(_1.0: &std::string::String));`), and [`parse_debug`] deliberately
    /// refuses to name a local from it, because `text` aliases `_1.0` and not `_1` — "a name
    /// attached to the wrong variable is worse than a variable with no name".
    ///
    /// That refusal is right. Treating the line as a reason to distrust the CONTROL FLOW is not.
    /// **226 of this tree's 304 call graphs were incomplete, and 153 of them — 68% — solely
    /// because a closure captured a variable by field.**
    ///
    /// # Why this is not a relaxation of the honesty rule
    ///
    /// Nothing is dropped. The line stays in [`Cfg::unparsed`] verbatim and still counts there, so
    /// "we don't know what this is" and "this is nothing" remain distinguishable — the property the
    /// parser's whole design rests on. What changes is only which QUESTION the line bears on, and
    /// this crate already draws that line explicitly: [`Cfg::is_trustworthy`] answers *"is the
    /// CONTROL FLOW complete"* and [`Cfg::data_is_trustworthy`] answers *"are the VALUES known"*,
    /// two gates on purpose and not one. A `debug` annotation is a third thing again — a
    /// source-level NAME — and it is the only content it has. It appears in the declaration region
    /// at nesting depth 1, never inside a block, so it can carry no terminator and no successor; it
    /// introduces no local, no place and no rvalue, so it can carry no dataflow. The identical line
    /// inside a `scope { … }` is ALREADY skipped without poisoning anything (see [`parse`]'s
    /// declaration arm, which calls it "nameable later, not a lost path now") — so the same line
    /// decided the trust question two different ways depending on whether rustc happened to have
    /// opened a lexical scope around it. This makes the two readers agree.
    ///
    /// # The predicate is deliberately narrow
    ///
    /// Only `debug <name> => <target>;` is exempted, and only with the `=>` present. No MIR
    /// statement kind is spelled `debug …`, so the prefix cannot collide with a block line. A
    /// truncated dump still poisons: "input ended before the function closed", "bbN has no
    /// terminator" and every unrecognised terminator are different text and are all still counted
    /// here.
    pub fn unparsed_control_flow(&self) -> Vec<&str> {
        self.unparsed
            .iter()
            .map(|s| s.as_str())
            .filter(|s| !is_debuginfo_annotation(s))
            .collect()
    }

    /// Whether this CFG may be treated as evidence.
    ///
    /// **A caller must check this before proving anything over the graph.** An incomplete CFG has
    /// fewer paths, and fewer paths are easier to refute — so a parse failure would present itself as
    /// a stronger proof. That is the exact shape of vacuity the whole suite is built to refuse.
    /// # Two conditions added after the tier-4 proofs refuted the original
    ///
    /// The first version checked only that nothing was unparsed, that blocks existed, and that there was
    /// an entry. Both `proof_p4` and `proof_p6` refuted it, and they are the same defect twice:
    ///
    /// * **A dangling edge** — a terminator naming a block that is not in the graph. The parser recorded
    ///   a jump whose destination it never parsed, usually from a truncated dump. The program has a path
    ///   the graph does not.
    /// * **An `Unmodelled` terminator** — no successors, *by construction*, because there was nothing to
    ///   name. The graph therefore ends exactly where comprehension ended, and every block beyond it is
    ///   absent.
    ///
    /// Neither crashes and neither produces a wrong answer. They produce a graph with FEWER PATHS than
    /// the program, and fewer paths are easier to refute — so a truncated CFG presents itself as a
    /// **stronger** proof than an intact one. Nothing downstream re-derives the graph, so nothing
    /// downstream can catch it. That is why both belong here rather than in a separate advisory check a
    /// caller might not run.
    /// # A third condition NARROWED, 2026-08-21, with the corpus measured before and after
    ///
    /// This asked `self.unparsed.is_empty()` and now asks [`Cfg::unparsed_control_flow`] to be
    /// empty — the same set minus `debug` annotations, which cannot hide a path. Read that
    /// method's doc for the measurement and the argument; the count is 226 incomplete graphs
    /// before and 73 after, with the whole difference attributable to closure upvar debuginfo.
    /// The two conditions ADDED above are untouched: a dangling edge and an `Unmodelled`
    /// terminator each still refuse on their own.
    pub fn is_trustworthy(&self) -> bool {
        self.unparsed_control_flow().is_empty()
            && !self.blocks.is_empty()
            && self.entry().is_some()
            && self.edges_resolve()
            && !self
                .blocks
                .iter()
                .any(|b| matches!(b.terminator, Terminator::Unmodelled(_)))
    }

    /// Blocks unreachable from the entry.
    ///
    /// Either dead code, or a jump the parser failed to record. Both are worth surfacing, and the
    /// second is a parser bug wearing the costume of an optimisation.
    pub fn unreachable_blocks(&self) -> Vec<BlockId> {
        let Some(entry) = self.entry() else {
            return self.blocks.iter().map(|b| b.id).collect();
        };
        let mut seen = alloc::vec![entry.id];
        let mut queue = alloc::vec![entry.id];
        while let Some(id) = queue.pop() {
            if let Some(b) = self.block(id) {
                for s in b.terminator.successors() {
                    if !seen.contains(&s) {
                        seen.push(s);
                        queue.push(s);
                    }
                }
            }
        }
        self.blocks.iter().map(|b| b.id).filter(|b| !seen.contains(b)).collect()
    }

    /// Blocks that end in a panic, abort, or unreachable.
    ///
    /// The prover's targets: "can control reach any of these" is the panic-freedom question.
    pub fn divergent_blocks(&self) -> Vec<BlockId> {
        // `may_panic`, not `is_divergent`: an assert continues on success but CAN panic, and a
        // panic-freedom proof must see it. Filtering on `is_divergent` here let a bounds check
        // vanish from the panic sites while remaining in the graph.
        self.blocks.iter().filter(|b| b.terminator.may_panic()).map(|b| b.id).collect()
    }

    /// The declared type of a local, as a machine integer type.
    ///
    /// [`IntTy::Unknown`] when the local has no declaration, has no `let` type, or has a type that
    /// is not a machine integer. **Never a default.** `synthyrion_vcompile::bv` refuses a width mismatch
    /// by design — that refusal is only worth something if the widths reaching it are the program's
    /// own, and a silently-assumed `i32` would encode a different program than the one asked about.
    ///
    /// Note `usize`/`isize` answer [`IntTy::is_signed`] and NOT [`IntTy::bits`]: the width is a
    /// property of the target and is nowhere in the dump. A caller needing a width must refuse.
    pub fn local_ty(&self, local: Local) -> IntTy {
        match self.decls.iter().find(|d| d.local == local).and_then(|d| d.ty.as_deref()) {
            Some(t) => IntTy::parse(t),
            None => IntTy::Unknown,
        }
    }

    /// How many rvalues of each kind this CFG holds.
    pub fn rvalue_counts(&self) -> RvalueCounts {
        let mut c = RvalueCounts::default();
        for b in &self.blocks {
            for s in &b.statements {
                c.add(&s.rv);
            }
        }
        c
    }

    /// The text of every rvalue whose shape this parser did not recognise.
    ///
    /// The DATA half's honesty channel, and the exact analogue of [`Cfg::unparsed`]. A count alone
    /// cannot be acted on — "31 unmodelled" says there is work, the lines say what the work IS.
    pub fn unmodelled_rvalues(&self) -> Vec<&str> {
        self.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| match &s.rv {
                Rvalue::Unmodelled(t) => Some(t.as_str()),
                _ => None,
            })
            .collect()
    }

    /// Whether this CFG's VALUES may be treated as evidence.
    ///
    /// **A caller must check this before encoding data, exactly as it must check
    /// [`Cfg::is_trustworthy`] before proving anything over the graph.**
    ///
    /// # Two gates, deliberately, and not one
    ///
    /// [`Cfg::is_trustworthy`] answers "is the CONTROL FLOW complete". `synthyrion_prover` and
    /// `synthyrion_verify` already stand on that meaning, and every proof they have produced is about it.
    /// Folding rvalue coverage into it would change the answer to a question those proofs already
    /// asked — a green CFG would go red for a reason that has nothing to do with its paths, and an
    /// existing proof would be invalidated by a measurement of something else.
    ///
    /// So this is a SECOND gate with the same shape and the same discipline: it is false whenever
    /// anything went unmodelled, because a program whose values are partly unknown is not one whose
    /// values can be reasoned about — and an encoding that silently skipped the parts it could not
    /// read would constrain fewer paths, which reads as a stronger proof.
    ///
    /// It requires [`Cfg::is_trustworthy`] too: values are meaningless on a graph whose paths are
    /// wrong, so the data gate is strictly the stronger of the two and can never be passed alone.
    /// # A third condition ADDED, 2026-08-21, with the corpus measured before and after
    ///
    /// A `switchInt` on a projected place used not to parse at all, so its CFG failed
    /// [`Cfg::is_trustworthy`] and this gate was false for that reason. [`parse_switch`] now
    /// recovers the terminator and its successors, which makes the control-flow gate TRUE — and
    /// without this condition the data gate would flip to true along with it, on 184 blocks whose
    /// discriminant VALUE this parser still cannot name. That is not a repair, it is the same
    /// vacuity moved: the graph would claim values it never read.
    ///
    /// So the recovered blocks are held out HERE, by exactly the claim that is missing. The gate's
    /// answer on every one of them is unchanged from before the parser fix; only the REASON is now
    /// stated, and [`Cfg::switches_on_a_projection`] names the blocks.
    pub fn data_is_trustworthy(&self) -> bool {
        let c = self.rvalue_counts();
        self.is_trustworthy()
            && c.unmodelled == 0
            && c.modelled_untyped == 0
            && self.switches_on_a_projection().is_empty()
    }

    /// Blocks whose `switchInt` branches on a place whose VALUE this parser cannot name.
    ///
    /// The `on` local of such a block is the place's BASE, not the thing compared against the arm
    /// values, so a data encoding must refuse the switch rather than constrain `on`. This is what
    /// [`Cfg::data_is_trustworthy`] refuses on, reported per BLOCK because that is where the fact
    /// lives — the gate can only be per-CFG, and a whole function reported opaque for one branch
    /// is an upper bound reading as an exact one.
    pub fn switches_on_a_projection(&self) -> Vec<BlockId> {
        self.blocks
            .iter()
            .filter(|b| {
                matches!(&b.terminator, Terminator::SwitchInt { on_place, .. } if !on_place.is_the_value())
            })
            .map(|b| b.id)
            .collect()
    }

    /// Blocks whose `switchInt` READS a local the terminator does not name.
    ///
    /// A strict subset of [`Cfg::switches_on_a_projection`]: `(*_1)[_7]` reads `_1` and `_7`, and
    /// `on` can hold one of them. **This is the set a dataflow analysis must exclude a function
    /// for** — crediting `on` alone under-counts a read, and an under-counted read turns a
    /// genuinely-consulted variable into a fabricated orphan write. `synthyrion_flow::from_cfgs` refuses
    /// any function with a block in here for that reason.
    ///
    /// Reported rather than silently skipped: an exclusion nobody can see is how an upper bound
    /// comes to read as an exact one.
    pub fn switches_with_unaccounted_reads(&self) -> Vec<BlockId> {
        self.blocks
            .iter()
            .filter(|b| {
                matches!(&b.terminator, Terminator::SwitchInt { on_place, .. } if !on_place.reads_accounted())
            })
            .map(|b| b.id)
            .collect()
    }

    /// Whether every successor named by a terminator actually exists.
    ///
    /// A dangling edge means the parser recorded a jump to a block it never parsed, and a graph with
    /// dangling edges cannot be soundly explored.
    pub fn edges_resolve(&self) -> bool {
        self.blocks
            .iter()
            .flat_map(|b| b.terminator.successors())
            .all(|s| self.block(s).is_some())
    }
}

/// Parse every function in a MIR dump.
///
/// Tolerant by design and loud about it: anything unrecognised lands in [`Cfg::unparsed`] rather than
/// being skipped, because the failure mode of a silent skip is a false proof.
pub fn parse(mir: &str) -> Vec<Cfg> {
    let resolved = resolve_literal_consts(mir);
    let mir = resolved.as_str();
    let mut out = Vec::new();
    let mut current: Option<Cfg> = None;
    let mut block: Option<Block> = None;
    let mut depth = 0i32;
    // Lexical `scope N { ... }` nesting inside a function body. Real rustc output wraps `debug`
    // lines in multi-line scope blocks, and without this counter the scope's closing `}` reads as
    // the END OF THE FUNCTION — every basic block after it is silently dropped. Found while
    // building synthyrion_flow: the original fixture had no scopes, so the tests never saw it.
    let mut scope_depth = 0u32;

    for raw in mir.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with("//") {
            continue;
        }

        // ── function header: `fn name(_1: T, ...) -> T {` ───────────────────────────────────────
        if depth == 0 && line.starts_with("fn ") {
            let name = line[3..]
                .split('(')
                .next()
                .unwrap_or("")
                .trim()
                .to_string();
            let typed = parse_params(line);
            let params: Vec<Local> = typed.iter().map(|(l, _)| *l).collect();
            // Parameter types are declared nowhere else; seed decls from the signature so the
            // header's `debug` lines can add the names on top.
            let decls = typed
                .into_iter()
                .map(|(local, ty)| Decl { local, ty: Some(ty), name: None })
                .collect();
            current = Some(Cfg { name, params, blocks: Vec::new(), decls, unparsed: Vec::new() });
            depth = 1;
            scope_depth = 0;
            continue;
        }

        if let Some(cfg) = current.as_mut() {
            // ── block header: `bb3: {` ──────────────────────────────────────────────────────────
            if let Some(id) = parse_block_header(line) {
                // A block already open means the previous one had no terminator the parser knew.
                // Recorded, never discarded: a block with no exit removes every path through it.
                if let Some(b) = block.take() {
                    cfg.unparsed.push(alloc::format!("bb{} closed without a known terminator", b.id));
                    cfg.blocks.push(b);
                }
                block = Some(Block { id, statements: Vec::new(), terminator: Terminator::Unmodelled(String::new()) });
                depth = 2;
                continue;
            }

            // ── end of a lexical scope — NOT the end of the function ────────────────────────────
            if line == "}" && depth == 1 && scope_depth > 0 {
                scope_depth -= 1;
                continue;
            }

            // ── end of a block, then end of the function ────────────────────────────────────────
            if line == "}" {
                if depth == 2 {
                    if let Some(b) = block.take() {
                        // A block whose terminator was never set has NO EXIT, which removes every
                        // path through it. Caught by this crate's own test: the check existed only on
                        // the "next block header appeared" path, so a block closing at `}` was pushed
                        // with the default terminator and read as perfectly trustworthy.
                        if matches!(&b.terminator, Terminator::Unmodelled(t) if t.is_empty()) {
                            cfg.unparsed.push(alloc::format!(
                                "bb{} has no terminator — every path through it would be lost", b.id));
                        }
                        cfg.blocks.push(b);
                    }
                    depth = 1;
                } else {
                    out.push(current.take().expect("checked by the enclosing if-let"));
                    depth = 0;
                }
                continue;
            }

            // ── declarations, which carry no control flow ──────────────────────────────────────
            //
            // `let` and `debug` are kept (they name the locals a flowmap reports on); `scope` only
            // adjusts nesting. Skipping anything ELSE here is sound for the CFG — no line in this
            // region carries control flow, so no path can be truncated by it — but it is still
            // recorded, because "we don't know what this is" and "this is nothing" must not be
            // indistinguishable.
            if depth == 1 {
                if let Some(d) = parse_let(line) {
                    record_decl(cfg, d);
                    continue;
                }
                if let Some(d) = parse_debug(line) {
                    record_decl(cfg, d);
                    continue;
                }
                if line.starts_with("scope ") {
                    let opens = line.matches('{').count();
                    let closes = line.matches('}').count();
                    scope_depth = (scope_depth + opens as u32).saturating_sub(closes as u32);
                    continue;
                }
                if scope_depth > 0 {
                    // Inside a scope: only declarations live here, and both forms were tried above.
                    // A `debug` targeting a projection or constant lands here — nameable later, not
                    // a lost path now.
                    continue;
                }
                cfg.unparsed.push(raw.to_string());
                continue;
            }

            // ── inside a block ─────────────────────────────────────────────────────────────────
            if let Some(b) = block.as_mut() {
                if let Some(t) = parse_terminator(line) {
                    b.terminator = t;
                    continue;
                }
                if let Some(s) = parse_statement(line) {
                    b.statements.push(s);
                    continue;
                }
                // Anything else is recorded against the function, not thrown away.
                cfg.unparsed.push(raw.to_string());
            }
        }
    }

    // A function still open at EOF means a truncated dump.
    if let Some(mut cfg) = current.take() {
        if let Some(b) = block.take() {
            cfg.blocks.push(b);
        }
        cfg.unparsed.push("input ended before the function closed".to_string());
        out.push(cfg);
    }
    out
}

/// `fn clamp(_1: i32, _2: Foo<A, B>) -> i32 {` -> `[(1, "i32"), (2, "Foo<A, B>")]`
///
/// Parameter types live ONLY here — MIR emits no `let` for parameters — so dropping them would
/// leave every function's interface untyped in the variable table. The split is nesting-aware
/// because generic parameter types carry commas of their own.
///
/// # The closing paren is MATCHED, not the last one on the line
///
/// This used to take `rfind(')')`, and on any function whose RETURN type contains a paren — which is
/// every `-> ()` and every `-> (A, B)`, i.e. thousands of functions in this tree — the "closing"
/// paren it found belonged to the return type. `assert_fields_are_eq(_1: &Finding) -> ()` yielded the
/// parameter type `&Finding) -> (`.
///
/// It never crashed and never lost a parameter, which is why it survived: the type string was simply
/// WRONG, `ScalarTy::parse` rejected it as it rejects any struct, and the function was refused for a
/// reason that read as correct. It surfaced only when the refusal histogram was broken down by exact
/// type string and `&Finding) -> (` appeared ten times. A malformed type that is refused looks
/// identical to a real type that is refused — until the day the real type becomes supported, and then
/// the malformed one is a silently wrong model of a parameter.
fn parse_params(line: &str) -> Vec<(Local, String)> {
    let Some(open) = line.find('(') else { return Vec::new() };
    let Some(close) = match_paren(line, open) else { return Vec::new() };
    let inner = &line[open + 1..close];
    let mut out = Vec::new();
    let mut nest = 0i32;
    let mut start = 0usize;
    let mut push = |piece: &str| {
        let piece = piece.trim();
        let Some((name, ty)) = piece.split_once(':') else { return };
        if let Some(local) = name.trim().strip_prefix('_').and_then(|s| s.parse::<Local>().ok()) {
            out.push((local, ty.trim().to_string()));
        }
    };
    let bytes = inner.as_bytes();
    for (i, c) in inner.char_indices() {
        match c {
            '(' | '[' | '{' | '<' => nest += 1,
            // The `>` of an ARROW closes nothing. `fn(u32) -> u32` as a parameter type drove `nest`
            // to -1 here, and every later top-level comma was then invisible — so a fn-pointer
            // parameter swallowed every parameter after it into its own type string.
            '>' if i > 0 && bytes[i - 1] == b'-' => {}
            ')' | ']' | '}' | '>' => nest -= 1,
            ',' if nest == 0 => {
                push(&inner[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    push(&inner[start..]);
    out
}

/// The index of the `)` matching the `(` at `open`, or `None` when it is unbalanced.
///
/// Only round parens are counted. Angle brackets are deliberately NOT tracked: `Foo<A, B>` carries no
/// parens, and `<` also appears as a comparison in rvalues, so counting it would unbalance more than
/// it balanced.
fn match_paren(s: &str, open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, c) in s.char_indices().skip_while(|(i, _)| *i < open) {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// `let mut _3: bool;` -> a Decl carrying the type.
fn parse_let(line: &str) -> Option<Decl> {
    let rest = line.strip_prefix("let ")?.trim_start_matches("mut ").trim();
    let rest = rest.trim_end_matches(';');
    let colon = rest.find(':')?;
    let local = rest[..colon].trim().strip_prefix('_')?.parse::<Local>().ok()?;
    let ty = rest[colon + 1..].trim();
    Some(Decl { local, ty: Some(ty.to_string()), name: None })
}

/// `debug y => _3;` -> a Decl carrying the name.
///
/// `debug` can also target constants and projections (`debug z => const 5`); those return `None`
/// here rather than a mangled local — a name attached to the wrong variable is worse than a
/// variable with no name.
/// Whether an unparsed line is a `debug` DEBUGINFO ANNOTATION rather than lost program text.
///
/// The exemption [`Cfg::unparsed_control_flow`] rests on, kept as a named predicate so the rule is
/// stated once and can be tested directly. Both halves are load-bearing: the `debug ` prefix, which
/// no MIR statement kind shares, and the `=>`, without which the line is not the annotation form
/// and is not exempted.
fn is_debuginfo_annotation(line: &str) -> bool {
    let t = line.trim();
    t.starts_with("debug ") && t.contains("=>")
}

fn parse_debug(line: &str) -> Option<Decl> {
    let rest = line.strip_prefix("debug ")?;
    let (name, target) = rest.split_once("=>")?;
    let target = target.trim().trim_end_matches(';');
    let local = target.strip_prefix('_')?.parse::<Local>().ok()?;
    Some(Decl { local, ty: None, name: Some(name.trim().to_string()) })
}

/// Merge a Decl into the function's list — `let` and `debug` arrive as separate lines for the same
/// local, and two half-filled entries would make every consumer do this merge itself.
fn record_decl(cfg: &mut Cfg, d: Decl) {
    if let Some(existing) = cfg.decls.iter_mut().find(|e| e.local == d.local) {
        if d.ty.is_some() {
            existing.ty = d.ty;
        }
        if d.name.is_some() {
            existing.name = d.name;
        }
    } else {
        cfg.decls.push(d);
    }
}

/// `bb3: {` -> `Some(3)`
fn parse_block_header(line: &str) -> Option<BlockId> {
    let rest = line.strip_prefix("bb")?;
    if !rest.contains('{') {
        return None;
    }
    // `bb45 (cleanup): {` -- rustc annotates blocks that run during UNWINDING. Splitting on ':' and
    // parsing the whole left side yielded "45 (cleanup)", which fails, so the entire block was
    // dropped as unparsed. Cleanup blocks are precisely the unwind targets an `assert` or `drop`
    // names, so losing them left dangling edges into blocks that were never recorded.
    let digits: alloc::string::String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() {
        return None;
    }
    digits.parse().ok()
}

/// `_2 = Lt(copy _1, const 0_i32);` -> a statement
fn parse_statement(line: &str) -> Option<Statement> {
    let line = line.trim_end_matches(';');
    // Storage markers and no-ops carry no data flow.
    //
    // `ConstEvalCounter` joined this list on 2026-08-21 after a corpus measurement: it is rustc's
    // per-iteration tick that stops const-eval looping forever, it assigns nothing and reads
    // nothing, and it appeared 125 times across the tree as an UNPARSED line — each one poisoning
    // its whole CFG. It is the second-largest single shape in the residue after `debug`
    // annotations, and modelling it (rather than exempting it) is what the parser should do with a
    // statement kind it now understands: 73 incomplete graphs became 57.
    if line.starts_with("StorageLive")
        || line.starts_with("StorageDead")
        || line == "nop"
        || line == "ConstEvalCounter"
    {
        return Some(Statement {
            place: None,
            place_base: None,
            place_text: String::new(),
            rvalue: line.to_string(),
            rv: Rvalue::parse(line),
        });
    }
    let eq = line.find(" = ")?;
    let lhs = line[..eq].trim();
    let rhs = line[eq + 3..].trim();
    let place = lhs.strip_prefix('_').and_then(|s| s.parse::<Local>().ok());
    // A projected place (`(_3.0: u32)`, `(*_2)`) is not a whole-local write, but its base local IS
    // written — partially. `place` stays None for the prover; `place_base` carries the base for
    // dataflow.
    let place_base = place.or_else(|| first_local_in(lhs));
    Some(Statement {
        place,
        place_base,
        place_text: lhs.to_string(),
        rvalue: rhs.to_string(),
        rv: Rvalue::parse(rhs),
    })
}

fn parse_terminator(line: &str) -> Option<Terminator> {
    let line = line.trim_end_matches(';');

    if line == "return" {
        return Some(Terminator::Return);
    }
    // BEFORE the divergence table, which would otherwise claim `assert(` — the defect this fixes.
    if line.starts_with("assert(") {
        return parse_assert(line);
    }
    if line.starts_with("drop(") {
        return parse_drop(line);
    }
    for (kw, why) in [
        ("unreachable", "unreachable"),
        // Continues unwinding out of the function: control leaves abnormally and reaches no block
        // HERE, which is exactly `Diverge`. It terminates every cleanup block rustc emits, so
        // without it each one closed "with no terminator" and poisoned the whole CFG.
        ("resume", "resume"),
        ("terminate", "terminate"),
        ("abort", "abort"),
        ("panic", "panic"),
    ] {
        if line.starts_with(kw) {
            return Some(Terminator::Diverge(why));
        }
    }
    if let Some(rest) = line.strip_prefix("goto -> ") {
        return parse_bb(rest).map(Terminator::Goto);
    }
    if line.starts_with("switchInt(") {
        return parse_switch(line);
    }
    if line.contains(" = ") && line.contains("->") && line.contains('(') {
        // `_4 = foo(const 1_u32, move _2) -> [return: bb3, unwind continue];`
        let eq = line.find(" = ").expect("guarded by the contains above");
        let dest = line[..eq].trim().strip_prefix('_').and_then(|s| s.parse::<Local>().ok());
        // THE TERMINATOR'S ARROW IS THE LAST ONE on the line. A callee's own text can contain arrows (a fn-pointer type argument: `Option::<&X>::map::<bool, for<'a> fn(&'a X) -> bool {f}>`), and
        // an argument can be a string constant containing ` -> `; splitting at the FIRST arrow cut such a callee in half and lost its `return:` edge, so an ordinary call read as a call that
        // never returns ("diverging call", 19 rows of the kernel-math census, 2026-10-25). The text after the call's last `)` is `-> [return: bbN, unwind ..]` / `-> unwind continue`.
        let arrow = line.rfind("->").expect("guarded by the contains above");
        // A line whose LAST arrow lies before its first ` = ` (an arrow inside a callee-less text, e.g. a `-> T` in a type before the destination assignment) is not a call terminator of the form modelled here: it is `Unmodelled`, never a slice panic (the census draft panicked with "byte range starts at 85 but ends at 74" on such a line, 2026-10-30).
        let Some(call_part) = line.get(eq + 3..arrow).map(str::trim) else {
            return Some(Terminator::Unmodelled(line.to_string()));
        };
        let (func, args) = parse_call(call_part);
        let target = parse_first_bb(&line[arrow + 2..]);
        return Some(Terminator::Call { func, args, dest, target });
    }
    // Looks like a terminator (has an arrow) but is not a form we model.
    if line.contains("->") {
        return Some(Terminator::Unmodelled(line.to_string()));
    }
    None
}

/// `foo(const 1_u32, move _2)` -> (`"foo"`, `[None, Some(2)]`).
///
/// The argument list is the LAST balanced paren group — a function's path can itself contain
/// parens (`<fn(u32) as F>::call`), so taking the first `(` would split the name in half. Argument
/// positions are preserved: a constant occupies its slot as `None`, because collapsing it would
/// shift every later local one parameter to the left and connect the wrong variables.
fn parse_call(call: &str) -> (String, Vec<Option<Local>>) {
    let call = call.trim();
    let Some(close) = call.rfind(')') else { return (call.to_string(), Vec::new()) };
    // Walk backwards to the '(' matching the final ')'.
    let mut depth = 0i32;
    let mut open = None;
    for (i, c) in call[..=close].char_indices().rev() {
        match c {
            ')' => depth += 1,
            '(' => {
                depth -= 1;
                if depth == 0 {
                    open = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(open) = open else { return (call.to_string(), Vec::new()) };
    let func = call[..open].trim().to_string();
    let inner = &call[open + 1..close];
    if inner.trim().is_empty() {
        return (func, Vec::new());
    }
    // Split on top-level commas only — an aggregate constant like `const [1, 2]` is ONE argument.
    let mut args = Vec::new();
    let mut nest = 0i32;
    let mut start = 0usize;
    for (i, c) in inner.char_indices() {
        match c {
            '(' | '[' | '{' | '<' => nest += 1,
            ')' | ']' | '}' | '>' => nest -= 1,
            ',' if nest == 0 => {
                args.push(first_local_in(&inner[start..i]));
                start = i + 1;
            }
            _ => {}
        }
    }
    args.push(first_local_in(&inner[start..]));
    (func, args)
}

/// Every `_N` local token in a fragment, in order of appearance, duplicates kept.
///
/// A local is `_` followed by digits where the preceding character is not alphanumeric — the guard
/// that keeps the `_u32` in `const 1_u32` from being read as local 32.
///
/// Public because `synthyrion_flow` needs the same scan for rvalue reads. One crate understands MIR
/// token syntax; a second copy of this rule would drift from the first and the drift would show up
/// as phantom dataflow edges.
pub fn locals_in(s: &str) -> Vec<Local> {
    let mut out = Vec::new();
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'_'
            && (i == 0 || !(b[i - 1] as char).is_alphanumeric())
            && i + 1 < b.len()
            && b[i + 1].is_ascii_digit()
        {
            let mut j = i + 1;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            if let Ok(n) = s[i + 1..j].parse::<Local>() {
                out.push(n);
            }
            i = j;
            continue;
        }
        i += 1;
    }
    out
}

/// The first `_N` local token in a fragment, if any.
fn first_local_in(s: &str) -> Option<Local> {
    locals_in(s).first().copied()
}

/// `switchInt(move _2) -> [0: bb2, otherwise: bb1]`
///
/// # The discriminant group is MATCHED, and the arms are read after it
///
/// This used to take `split('(').nth(1)` and `split(')').next()` — the text between the FIRST open
/// paren and the FIRST close paren — then `rsplit('_')` on it. On `switchInt(copy (_5.0: bool))`
/// that yields `"copy "`, which parses as no local at all, and the whole terminator was returned as
/// `None`: the line went to [`Cfg::unparsed`], the block kept its default `Unmodelled` terminator,
/// and the block's real arms left the graph. See [`SwitchOn`] for the corpus measurement.
///
/// The arm list moved for the same reason and it is not cosmetic. `split('[')` took the FIRST
/// bracket on the line, and an indexed projection brings its own: on
/// `switchInt(copy (*_1)[_7]) -> [0: bb2, otherwise: bb1]` the "arms" would have been `_7`, giving
/// no `otherwise` and so `None` again — a second, independent way for the same line to lose its
/// successors. Reading from after the matched `)` cannot be confused by a projection's brackets.
///
/// # What is claimed, and what is refused
///
/// `on` is the place's base local; [`SwitchOn`] states whether that base is the VALUE and whether
/// it names every local READ. A place mentioning no local at all is still `None` — there is no
/// base to name, and inventing one would be worse than admitting the line was not understood.
/// `pub` (not `pub(crate)`) so `tests/proofs.rs` — a separate compilation unit that sees only this
/// crate's public API — can drive it directly rather than only through [`parse`].
pub fn parse_switch(line: &str) -> Option<Terminator> {
    let open = line.find('(')?;
    let close = match_paren(line, open)?;
    let place = line[open + 1..close]
        .trim()
        .trim_start_matches("move ")
        .trim_start_matches("copy ")
        .trim();

    // The base is the FIRST local in the text: MIR builds a projection outward from its base, so
    // `_1` in `(*_1)[_7]` and `_5` in `((_5 as Some).0: char)` are both leftmost.
    let on = *locals_in(place).first()?;
    let mut distinct = locals_in(place);
    distinct.sort_unstable();
    distinct.dedup();
    let is_bare_local = place
        .strip_prefix('_')
        .is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()));
    let on_place = if is_bare_local {
        SwitchOn::PlainLocal
    } else if distinct.len() == 1 {
        SwitchOn::Projected
    } else {
        SwitchOn::ProjectedMultiLocal
    };

    let arms = line[close + 1..].split('[').nth(1)?.split(']').next()?;
    let mut targets = Vec::new();
    let mut otherwise = None;
    for arm in arms.split(',') {
        let mut parts = arm.split(':');
        let key = parts.next()?.trim();
        let dest = parts.next()?.trim();
        let Some(bb) = parse_bb(dest) else { continue };
        if key == "otherwise" {
            otherwise = Some(bb);
        } else if let Ok(v) = key.trim_end_matches("_i32").trim_end_matches("_u32").parse::<i128>() {
            targets.push((v, bb));
        }
    }
    // A switch with no default is not a switch we understand; reporting it as one would invent a
    // fallthrough that does not exist.
    Some(Terminator::SwitchInt { on, on_place, targets, otherwise: otherwise? })
}

fn parse_bb(s: &str) -> Option<BlockId> {
    s.trim().trim_end_matches(';').trim().strip_prefix("bb")?.trim().parse().ok()
}

fn parse_first_bb(s: &str) -> Option<BlockId> {
    s.split(['[', ',', ']'])
        .find_map(|p| p.split(':').next_back().and_then(parse_bb))
}


#[cfg(test)]
mod tests;

/// What `is_trustworthy` counts, and what it deliberately does not — see the module's own header
/// for the corpus measurement that motivated the narrowing.
#[cfg(test)]
mod trust_tests;

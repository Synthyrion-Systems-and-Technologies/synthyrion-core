// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — **path constraints**: the wire between [`crate::lower`]'s control flow and
//! [`crate::bv`]'s values.
//!
//! ```text
//!   crate::lower   "can control reach T?"                    over-approximate: SAT is a candidate
//!   crate::bv      "what values can an i32 hold here?"        exact, and unused by anything
//!   crate::path    lower + bv, joined at the switchInt        <- this module
//! ```
//!
//! [`crate::bv`] shipped at `46f497f1` with 778 lines of proven bit-blasting and **zero callers** —
//! the crate header said so in as many words: *"nothing in it calls `bv`"*. This module is the
//! call site. Nothing in [`crate::lower`] changed; the control-flow encoding it produces is used
//! here verbatim and the data clauses are ADDED to it.
//!
//! # What adding data can and cannot do, stated before anything else
//!
//! Every clause this module emits is an ADDITIONAL constraint on the same block variables
//! [`crate::lower`] already produced. Adding clauses can only REMOVE models. So:
//!
//! ```text
//!   was UNSAT (Unreachable)  ->  still UNSAT.        A proof cannot be lost.
//!   was SAT   (Possible)     ->  may become UNSAT.   A candidate can become a PROOF.
//!   was SAT                  ->  never becomes more than SAT.
//! ```
//!
//! **So the value delivered here is proofs, not bug reports.** A path that control flow alone
//! called `Possible` — "the graph has an edge sequence that gets there" — becomes `Unreachable`
//! when the VALUES on those edges contradict each other. `if x < 10 { if x >= 20 { unreachable!() } }`
//! is the whole story: two edges, both present in the graph, and no `x` takes both.
//!
//! It does NOT newly find bugs. Turning a SAT into "found a panic" needs the data encoding to be
//! COMPLETE for that path — every statement encoded, every branch constrained — and an encoding
//! that is complete for some functions and partial for others cannot be read as a counterexample
//! without knowing which. [`DataCoverage::complete`] computes exactly that, per function, and is
//! reported rather than assumed. Until a caller acts on it, `Possible` still means candidate.
//!
//! # The fragment, and why the boundary is where it is
//!
//! Data constraints are emitted ONLY for a CFG that is:
//!
//! * **acyclic.** `r_b` means "block `b` is reached at some point", not "on iteration `k`". A block
//!   inside a loop runs many times and its locals hold a DIFFERENT value each time, so pinning one
//!   value to one bitvector would refute a real execution — a FALSE PROOF, the one failure this
//!   pipeline exists to avoid. [`crate::detect_loops`] already finds the back edges; a CFG with any
//!   is encoded exactly as before, control flow only.
//! * **control-flow trustworthy**, which [`crate::lower`] already enforces and refuses without.
//!
//! and within such a CFG, per LOCAL:
//!
//! * **assigned at most once**, by a whole-local assignment, never through a projection, never by a
//!   call's destination — for the same reason as the loop rule: two assignments, two values, one
//!   bitvector.
//! * **never address-taken.** A single `&mut _5` anywhere means something can write `_5` without a
//!   statement saying so, and this module cannot see through a pointer. [`crate::bv`]'s own header
//!   says it has no memory model; this is that gap arriving where it matters.
//! * **fully determined width and signedness.** [`synthyrion_vmir::IntTy::bits`] returns `None` for
//!   `usize`/`isize` — the width is a property of the target and is nowhere in a MIR dump — and
//!   `None` for anything that is not a machine integer. A guessed width encodes a different
//!   program, so a local that does not answer both questions is left FREE.
//!
//!   **Since 2026-08-17 the CALLER may state the pointer width** by passing a [`crate::Target`].
//!   The parser still refuses to invent one; what changed is that the width can now arrive as an
//!   explicit premise, and [`DataCoverage::disclose`] prints it — stated or not — beside every
//!   verdict drawn from the encoding. [`Target::UNSTATED`] is the default and reproduces the old
//!   behaviour exactly, because a silent `64` would turn an honest refusal into a proof that is
//!   false on a 32-bit target across every `usize` at once.
//!
//! Every local outside that fragment gets no constraints at all, which is the same
//! over-approximation [`crate::lower`] already was. **Being outside the fragment costs precision
//! and never costs soundness** — that asymmetry is the whole reason the boundary can be drawn
//! conservatively without argument.
//!
//! # Edge variables, and why blocks were not enough
//!
//! `r_b` cannot carry a branch condition: `r_t` being true says a path reached `t`, not that it
//! came through the `switchInt` arm that constrains the discriminant. So this module allocates one
//! variable per CFG EDGE and hangs the constraint there:
//!
//! ```text
//!   e(b->t)  ->  r_b                    taking an edge means the source ran
//!   e(b->t)  ->  r_t                    and the target ran
//!   r_b      ->  e(b->s1) v e(b->s2)…   a reached block leaves by one of its edges
//!   r_t      ->  e(p1->t) v e(p2->t)…   a reached block was entered by one of its edges
//!   e(b->ti) ->  d == vi                THE ARM CONSTRAINT: this is the new information
//!   e(b->o)  ->  d != v1 ∧ d != v2 …    the otherwise arm, negated against every named value
//! ```
//!
//! In an acyclic CFG a block runs at most once, so at most one out-edge may be taken; that
//! pairwise exclusion is emitted too, and it is what makes two contradictory guards on one path
//! actually contradict.
//!
//! # Denominator as disclosure
//!
//! [`DataCoverage`] carries what was covered AND what was not, as populations rather than a score:
//! statements encoded out of statements present, switches constrained out of switches present,
//! locals modelled out of locals declared. A ratio alone would let the uncovered half disappear.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use synthyrion_vmir::{BinOp, BlockId, Cfg, ConstValue, Local, Operand, Rvalue};
use synthyrion_vsat::{Answer, Lit, Solver, Var};

use crate::bv::BitVec;
use crate::{lower, Bound, Lowering, Reachability, Target};

/// What the data encoding covered, and what it did not.
///
/// **A denominator is a disclosure, never a score.** Both halves of every pair are kept: a caller
/// that sees `statements_encoded` without `statements_total` cannot tell a complete encoding from
/// a mostly-empty one, and that is precisely the difference between a proof and a hope.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DataCoverage {
    /// **The target machine this encoding was built for.** A premise of every proof drawn from it,
    /// and printed by [`DataCoverage::disclose`] whether stated or not — a width assumption a reader
    /// cannot see is the overclaim, not the width itself.
    pub target: Target,
    /// Whether any data clause was emitted at all.
    pub applicable: bool,
    /// Why not, when `applicable` is false. Always populated in that case.
    pub refusal: Option<String>,
    /// Assignments present (markers excluded — a `StorageLive` carries no value).
    pub statements_total: usize,
    /// Assignments turned into clauses.
    pub statements_encoded: usize,
    /// `switchInt` terminators present.
    pub switches_total: usize,
    /// `switchInt` terminators whose arms became constraints on the discriminant.
    pub switches_constrained: usize,
    /// Locals the CFG declares.
    pub locals_total: usize,
    /// Locals that earned a bitvector — single-assignment, not address-taken, width known.
    pub locals_modelled: usize,
    /// Edge variables allocated.
    pub edges: usize,
    /// Data clauses emitted, over and above the control-flow encoding.
    pub data_clauses: usize,
    /// **Whether SAT could be read as a counterexample for this CFG.**
    ///
    /// True only when the encoding leaves NOTHING unmodelled: acyclic, every assignment encoded,
    /// every switch constrained, every terminator one whose data effect is fully known, and
    /// [`Cfg::data_is_trustworthy`] agreeing that the front end modelled every rvalue.
    ///
    /// Computed and REPORTED; deliberately not acted on here. Reading `Possible` as a bug is a
    /// decision a caller makes with this field in hand, not one this module makes for it.
    pub complete: bool,
    /// The reasons `complete` is false, named. An unexplained `false` cannot be worked on.
    pub incomplete_because: Vec<String>,
    /// **Whether there was anything to encode at all.**
    ///
    /// `complete` is trivially true for a function with no assignments and no branches — an
    /// accessor, a `Drop` glue stub — and 34 of the first 414 functions measured on this tree were
    /// complete for exactly that reason. Counting those as evidence that the data layer works would
    /// be a numerator with the wrong denominator underneath it, which is how a measurement stops
    /// being able to fail. A caller totalling `complete` must total this alongside it.
    pub had_anything_to_encode: bool,
    /// Why locals did NOT earn a bitvector, by cause. **A count alone cannot be acted on**; this is
    /// the list that says what the next piece of work IS.
    pub locals_refused: Refusals,
    /// Why assignments were not encoded, by cause.
    pub statements_refused: Refusals,
}

/// Why ONE rvalue was not encoded, carried from the site that refused it.
///
/// **Derived at the refusal, never re-derived afterwards.** The alternative — looking at the
/// `Rvalue` again and guessing which gate it would have hit — is how a bucket comes to be named
/// after a cause that is not actually the one that fired, which is the defect this whole split
/// exists to undo.
/// **PUBLIC since 2026-08-20**, so [`crate::bv_rvalue`] can hand a caller the reason rather than a
/// bare `None`. "31 refused" cannot be acted on; "`Div` — needs a divider and divide-by-zero as a
/// first-class verdict" can, and the caller is the only one in a position to decide what to do
/// about it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RvRefusal {
    /// An operand had no value; the operator was never reached.
    Operand,
    /// The destination is written more than once, so one bitvector cannot stand for it.
    NotSingleValued,
    /// `Mul` by a LITERAL. A shift-and-add of only the set bits of the literal — cheap.
    Mul,
    /// `Mul` of two runtime values. A full N×N array multiplier, quadratic in clauses.
    MulVariable,
    /// `Shl`/`Shr` by a LITERAL. A wire permutation — no gates at all.
    Shift,
    /// `Shl`/`Shr` by a runtime value. A barrel shifter: a mux tree, log N muxes deep.
    ShiftVariable,
    DivRem,
    /// A shift by a literal amount at or beyond the width. Decidable at encode time, so decided.
    ShiftOutOfRange,
    /// `MulWithOverflow` on a signed operand: the value is encodable, the signed flag is not.
    MulCheckedSigned,
    PtrOffset,
    /// Computes no machine integer at all.
    NotArithmetic,
    /// Two operands of different widths, or a `bv` width error. Already has its own bucket.
    WidthMismatch,
    /// The destination's TYPE is not a machine integer.
    NotAnInteger,
    /// The destination is `usize`/`isize` and the caller stated no target.
    PointerWidthUnstated,
    /// The destination is `u128`/`i128`.
    WiderThan64,
    /// The destination has its address taken somewhere in the function.
    AddressTaken,
}

impl RvRefusal {
    /// The bucket this refusal is counted in, by the name [`Refusals::ranked`] prints.
    ///
    /// **The same string, so a caller can match a returned refusal against a printed census without
    /// a second table to keep in step.** `every_refusal_lands_in_the_bucket_its_name_claims` walks
    /// every variant and requires exactly that, so the two spellings cannot drift apart quietly —
    /// which is how the merged buckets this module has already had to undo came about.
    pub fn name(self) -> &'static str {
        match self {
            RvRefusal::Operand => "rvalue-operand",
            RvRefusal::NotSingleValued => "multi-assigned",
            RvRefusal::Mul => "rvalue-mul",
            RvRefusal::MulVariable => "rvalue-mul-variable",
            RvRefusal::Shift => "rvalue-shift",
            RvRefusal::ShiftVariable => "rvalue-shift-variable",
            RvRefusal::DivRem => "rvalue-div-rem",
            RvRefusal::ShiftOutOfRange => "rvalue-shift-out-of-range",
            RvRefusal::MulCheckedSigned => "rvalue-mul-checked-signed",
            RvRefusal::PtrOffset => "rvalue-ptr-offset",
            RvRefusal::NotArithmetic => "rvalue-not-arithmetic",
            RvRefusal::WidthMismatch => "width-mismatch",
            RvRefusal::NotAnInteger => "not-an-integer",
            RvRefusal::PointerWidthUnstated => "pointer-width-unstated",
            RvRefusal::WiderThan64 => "wider-than-64",
            RvRefusal::AddressTaken => "address-taken",
        }
    }

    /// Every variant, for a test that must not be able to miss one.
    pub const ALL: &'static [RvRefusal] = &[
        RvRefusal::Operand,
        RvRefusal::NotSingleValued,
        RvRefusal::Mul,
        RvRefusal::MulVariable,
        RvRefusal::Shift,
        RvRefusal::ShiftVariable,
        RvRefusal::DivRem,
        RvRefusal::ShiftOutOfRange,
        RvRefusal::MulCheckedSigned,
        RvRefusal::PtrOffset,
        RvRefusal::NotArithmetic,
        RvRefusal::WidthMismatch,
        RvRefusal::NotAnInteger,
        RvRefusal::PointerWidthUnstated,
        RvRefusal::WiderThan64,
        RvRefusal::AddressTaken,
    ];

    fn tally(self, r: &mut Refusals) {
        match self {
            RvRefusal::Operand => r.rvalue_operand += 1,
            RvRefusal::NotSingleValued => r.multi_assigned += 1,
            RvRefusal::Mul => r.rvalue_mul += 1,
            RvRefusal::MulVariable => r.rvalue_mul_variable += 1,
            RvRefusal::Shift => r.rvalue_shift += 1,
            RvRefusal::ShiftVariable => r.rvalue_shift_variable += 1,
            RvRefusal::DivRem => r.rvalue_div_rem += 1,
            RvRefusal::ShiftOutOfRange => r.rvalue_shift_out_of_range += 1,
            RvRefusal::MulCheckedSigned => r.rvalue_mul_checked_signed += 1,
            RvRefusal::PtrOffset => r.rvalue_ptr_offset += 1,
            RvRefusal::NotArithmetic => r.rvalue_not_arithmetic += 1,
            RvRefusal::WidthMismatch => r.width_mismatch += 1,
            RvRefusal::NotAnInteger => r.not_an_integer += 1,
            RvRefusal::PointerWidthUnstated => r.pointer_width_unstated += 1,
            RvRefusal::WiderThan64 => r.wider_than_64 += 1,
            RvRefusal::AddressTaken => r.address_taken += 1,
        }
    }

    /// The refusal an operator gate produces.
    ///
    /// **`rhs_is_literal` splits each of `Mul` and the shifts in two, and the split is the whole
    /// costing question.** `x * 7` is a handful of adders and `x << 3` is a renaming of wires;
    /// `x * y` is an N×N array multiplier and `x << y` is a barrel shifter. Counting them together
    /// would give one number that cannot price either.
    fn for_op(op: BinOp, rhs_is_literal: bool) -> RvRefusal {
        match op {
            BinOp::Mul if rhs_is_literal => RvRefusal::Mul,
            BinOp::Mul => RvRefusal::MulVariable,
            BinOp::Shl | BinOp::Shr if rhs_is_literal => RvRefusal::Shift,
            BinOp::Shl | BinOp::Shr => RvRefusal::ShiftVariable,
            BinOp::Div | BinOp::Rem => RvRefusal::DivRem,
            BinOp::Offset => RvRefusal::PtrOffset,
            _ => RvRefusal::WidthMismatch,
        }
    }
}

/// **KERNEL-MATH-4 (C10): FACTS CARRIED ACROSS A CALL.** A call's result is otherwise one unconstrained
/// value. These are the two directions of an assume-guarantee argument, both supplied by a caller that has
/// PROVEN them (never by this module, and never assumed without a discharge):
///
/// * `results` -- a callee SUMMARY: "when `callee` returns, field `i` of its result is at most `k`",
///   proven from the callee's own body with [`probe_exceeds`].
/// * `param_max` -- a PRECONDITION on the function being checked: "parameter `l` is at most `k` on entry",
///   discharged by proving the same bound for that argument at EVERY call site.
///
/// The default is empty and reproduces the pre-facts behaviour exactly.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CallFacts {
    pub results: Vec<ResultFact>,
    pub param_max: Vec<(Local, u128)>,
    /// **A STRUCT INVARIANT, one bound per private field** (KERNEL-MATH-4): every READ of a field of the
    /// named type yields a value at most `max`. Supplied by a caller that proved it INDUCTIVE (every
    /// constructor establishes it, every write to the field preserves it).
    pub field_max: Vec<FieldFact>,
}

/// `field` of a value of type `ty` never exceeds `max` (see [`CallFacts::field_max`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldFact {
    pub ty: String,
    pub field: u32,
    pub max: u128,
}

/// One callee's proven result bounds, matched against a call terminator's `func` text EXACTLY.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResultFact {
    pub callee: String,
    /// `true` for a tuple result (one entry per field); `false` for an integer (exactly one entry).
    pub tuple: bool,
    /// Upper bound per field (`None` = unbounded).
    pub fields: Vec<Option<u128>>,
}

static NO_FACTS: CallFacts = CallFacts { results: Vec::new(), param_max: Vec::new(), field_max: Vec::new() };

/// Where [`probe_exceeds`] looks, and at which value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Probe {
    pub at: ProbeAt,
    /// `None` = the scalar local itself; `Some(i)` = field `i` of a tuple local.
    pub field: Option<usize>,
    /// The claim: the value is at most this.
    pub max: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeAt {
    /// The function's result (local `_0`) at every `Return`.
    Return,
    /// Argument `arg` of the call terminating `block`.
    CallArg { block: BlockId, arg: usize },
    /// The right-hand side of statement `stmt` of `block` (a write `((*_1).0: usize) = Rem(..)`).
    StmtRhs { block: BlockId, stmt: usize },
    /// The value of `local` when `block` is reached (KERNEL-MATH-6: a loop-carried version at a back edge or a loop entry).
    LocalAt { block: BlockId, local: Local },
}

/// One `switchInt` lifted out of its terminator: `(block, discriminant, arms, otherwise)`.
///
/// Collected before encoding because the arms are read while `self` is borrowed mutably to emit
/// clauses, and the borrow checker is right to object: a terminator read mid-emission could be
/// looking at a block whose encoding has already moved on.
type SwitchShape = (BlockId, Local, Vec<(i128, BlockId)>, BlockId);

/// Whether an operand is an integer LITERAL in the MIR — the fact that separates a cheap circuit
/// from an expensive one for `Mul`, `Shl` and `Shr`.
fn is_literal(o: &Operand) -> bool {
    literal_value(o).is_some()
}

/// The VALUE of an integer literal operand.
///
/// Taken as a number rather than as a [`BitVec`], which is the point: a shift amount is not an
/// operand of the shift circuit at all (it selects wires), and a constant multiplier selects which
/// partial products exist. Both are compile-time facts, and reading them as bitvectors would demand
/// a width match — `x: u64 << 3u32` has none — where the program has no conversion.
fn literal_value(o: &Operand) -> Option<i128> {
    match o {
        Operand::Const(ConstValue::Int { value, .. }) => Some(*value),
        _ => None,
    }
}

/// Refusal causes, counted. Every field is a population, and the sum is meant to be checked against
/// the total it was drawn from.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Refusals {
    /// `usize`/`isize` where the caller stated no [`crate::Target`] pointer width.
    ///
    /// **SPLIT out of a single `width-unknown` bucket on 2026-08-17.** That bucket held 3,175 of
    /// 4,883 refused locals and the commit that produced it called it "ONE cause: `usize`/`isize`".
    /// Measured after the split, it was three causes and this one was 307 of the 3,180 — under a
    /// tenth, not all of it. They are three entirely different pieces of work: this one needs a
    /// caller to state a premise, [`Refusals::wider_than_64`] needs a wider bitvector, and
    /// [`Refusals::not_an_integer`] needs a memory and aggregate model this crate does not have.
    pub pointer_width_unstated: usize,
    /// `u128`/`i128`. [`crate::bv::Width`] tops out at 64 bits, at any target.
    pub wider_than_64: usize,
    /// Not a machine integer at all — a reference, a struct, a tuple, `()`, a closure. Nothing here
    /// can be bit-blasted and no target width would change that. **The largest single cause on real
    /// MIR**, which the merged bucket hid behind a name that suggested a width would fix it.
    pub not_an_integer: usize,
    /// Assigned more than once, or written through a projection, or written by a call.
    pub multi_assigned: usize,
    /// `&_x` or `&mut _x` taken somewhere in the function.
    pub address_taken: usize,
    /// An operand this module could give no value: a local with no bitvector, a constant that does
    /// not fit its width, a projection that is not a checked-arithmetic field, an
    /// [`synthyrion_vmir::Operand::Unmodelled`], or an operand whose type is not a machine integer so its
    /// signedness is unknown.
    ///
    /// **Counted BEFORE the operator**, which is the whole point of the split: a `Mul` whose
    /// operands are already outside the fragment would not be encoded by a multiplier either, so
    /// attributing it to the missing multiplier would size that lever too large. The operator
    /// buckets below therefore mean "would be encoded if `bv` had this circuit" and nothing weaker.
    pub rvalue_operand: usize,
    /// `Mul`/`MulWithOverflow` by a LITERAL, operands available.
    pub rvalue_mul: usize,
    /// `Mul`/`MulWithOverflow` of two RUNTIME VALUES. A full array multiplier, quadratic in
    /// clauses — priced apart from the constant case because the two are not the same work.
    pub rvalue_mul_variable: usize,
    /// `Shl`/`Shr` by a LITERAL amount, operands available.
    pub rvalue_shift: usize,
    /// `Shl`/`Shr` by a RUNTIME amount. Needs a barrel shifter AND a ruling on an amount at or
    /// beyond the width, which Rust leaves undefined in release and panics on in debug.
    pub rvalue_shift_variable: usize,
    /// `Div` or `Rem`, operands available. Needs a divider AND divide-by-zero as a first-class
    /// verdict rather than a silent value.
    pub rvalue_div_rem: usize,
    /// A shift by a LITERAL amount at or beyond the operand's width.
    ///
    /// **Refused, never wrapped.** Rust leaves this undefined in release and PANICS on it in debug;
    /// picking either would encode a program the caller did not name. A literal amount makes the
    /// question decidable at encode time, so it is decided — and reported — rather than modelled.
    pub rvalue_shift_out_of_range: usize,
    /// `MulWithOverflow` on a SIGNED operand.
    ///
    /// The wrapping value is encodable — two's-complement low bits do not depend on signedness —
    /// but the SIGNED overflow flag needs the full 2N-bit product, which [`crate::bv`] cannot hold
    /// at the widths that matter. Deriving it a second, different way would put two encodings of
    /// overflow in one prover, so it is refused by name instead.
    pub rvalue_mul_checked_signed: usize,
    /// `Offset` — pointer arithmetic. Not integer arithmetic; needs the memory model C6 does not
    /// have, so no arithmetic circuit closes it.
    pub rvalue_ptr_offset: usize,
    /// The rvalue computes no machine integer at all: a `&_x`, a `discriminant`, an aggregate, a
    /// non-`IntToInt` cast, a `PtrMetadata`. **No operator circuit closes any of these** — they
    /// need the memory and aggregate model this crate does not have.
    pub rvalue_not_arithmetic: usize,
    /// The defining BLOCK is outside the control-flow encoding, so there is no literal to gate the
    /// assignment on.
    ///
    /// **NARROWED 2026-08-18.** This field also held every statement whose DESTINATION local earned
    /// no bitvector — 9,286 of 15,716 refused statements, 59%, under a name that described the
    /// symptom and named no work. Those now tally under the local refusal that actually fired
    /// ([`Refusals::not_an_integer`], [`Refusals::multi_assigned`], and the rest), which is the same
    /// correction applied to `width-unknown` at `ea75b6f3` and to `unencodable-rvalue` here.
    pub no_destination: usize,
    /// A projected assignment — `(_3.0: u32) = …`, `(*_2) = …`. Needs the memory model
    /// [`crate::bv`] does not have.
    pub projected_write: usize,
    /// The encoded value's width did not match the destination's. Refused rather than coerced.
    pub width_mismatch: usize,
    /// The whole CFG was refused because it has a cycle, so this local or statement was never even
    /// looked at.
    ///
    /// **Present so the accounting RECONCILES.** Without it, `locals_total` counts the cyclic
    /// functions' locals while no refusal bucket does, and the difference silently inflates the
    /// denominator — a population that appears in the "not covered" half of the disclosure without
    /// appearing in any reason. `modelled + refused == total` is checkable; a gap is not.
    pub cyclic_cfg: usize,
}

impl Refusals {
    pub fn total(&self) -> usize {
        self.pointer_width_unstated
            + self.wider_than_64
            + self.not_an_integer
            + self.multi_assigned
            + self.address_taken
            + self.rvalue_operand
            + self.rvalue_mul
            + self.rvalue_mul_variable
            + self.rvalue_shift
            + self.rvalue_shift_variable
            + self.rvalue_div_rem
            + self.rvalue_shift_out_of_range
            + self.rvalue_mul_checked_signed
            + self.rvalue_ptr_offset
            + self.rvalue_not_arithmetic
            + self.no_destination
            + self.projected_write
            + self.width_mismatch
            + self.cyclic_cfg
    }

    /// The non-zero causes, largest first. Empty when nothing was refused.
    pub fn ranked(&self) -> Vec<(&'static str, usize)> {
        let mut v = alloc::vec![
            ("pointer-width-unstated", self.pointer_width_unstated),
            ("wider-than-64", self.wider_than_64),
            ("not-an-integer", self.not_an_integer),
            ("multi-assigned", self.multi_assigned),
            ("address-taken", self.address_taken),
            ("rvalue-operand", self.rvalue_operand),
            ("rvalue-mul", self.rvalue_mul),
            ("rvalue-mul-variable", self.rvalue_mul_variable),
            ("rvalue-shift", self.rvalue_shift),
            ("rvalue-shift-variable", self.rvalue_shift_variable),
            ("rvalue-div-rem", self.rvalue_div_rem),
            ("rvalue-shift-out-of-range", self.rvalue_shift_out_of_range),
            ("rvalue-mul-checked-signed", self.rvalue_mul_checked_signed),
            ("rvalue-ptr-offset", self.rvalue_ptr_offset),
            ("rvalue-not-arithmetic", self.rvalue_not_arithmetic),
            ("no-destination", self.no_destination),
            ("projected-write", self.projected_write),
            ("width-mismatch", self.width_mismatch),
            ("cyclic-cfg", self.cyclic_cfg),
        ];
        v.retain(|(_, n)| *n > 0);
        v.sort_by_key(|e| core::cmp::Reverse(e.1));
        v
    }

    fn merge(&mut self, o: &Refusals) {
        self.pointer_width_unstated += o.pointer_width_unstated;
        self.wider_than_64 += o.wider_than_64;
        self.not_an_integer += o.not_an_integer;
        self.multi_assigned += o.multi_assigned;
        self.address_taken += o.address_taken;
        self.rvalue_operand += o.rvalue_operand;
        self.rvalue_mul += o.rvalue_mul;
        self.rvalue_mul_variable += o.rvalue_mul_variable;
        self.rvalue_shift += o.rvalue_shift;
        self.rvalue_shift_variable += o.rvalue_shift_variable;
        self.rvalue_div_rem += o.rvalue_div_rem;
        self.rvalue_shift_out_of_range += o.rvalue_shift_out_of_range;
        self.rvalue_mul_checked_signed += o.rvalue_mul_checked_signed;
        self.rvalue_ptr_offset += o.rvalue_ptr_offset;
        self.rvalue_not_arithmetic += o.rvalue_not_arithmetic;
        self.no_destination += o.no_destination;
        self.projected_write += o.projected_write;
        self.width_mismatch += o.width_mismatch;
        self.cyclic_cfg += o.cyclic_cfg;
    }

    /// Merge another tally into this one. For totalling across a whole run.
    pub fn absorb(&mut self, o: &Refusals) {
        self.merge(o);
    }
}

impl DataCoverage {
    /// One line, both halves of every population. The form a run should print.
    pub fn disclose(&self) -> String {
        if !self.applicable {
            return format!(
                "data lowering NOT APPLIED ({}) — control flow only, SAT is a candidate; {}",
                self.refusal.as_deref().unwrap_or("no reason recorded"),
                self.target.premise()
            );
        }
        let rank = |r: &Refusals| -> String {
            let v = r.ranked();
            if v.is_empty() {
                String::new()
            } else {
                let parts: Vec<String> =
                    v.iter().map(|(n, c)| format!("{n} {c}")).collect();
                format!(" [refused: {}]", parts.join(", "))
            }
        };
        format!(
            "data lowering: statements {}/{}{}, switches {}/{}, locals {}/{}{}, {} edge var(s), \
             {} data clause(s); complete={}{}{}; {}",
            self.statements_encoded,
            self.statements_total,
            rank(&self.statements_refused),
            self.switches_constrained,
            self.switches_total,
            self.locals_modelled,
            self.locals_total,
            rank(&self.locals_refused),
            self.edges,
            self.data_clauses,
            self.complete,
            if self.complete && !self.had_anything_to_encode {
                " (VACUOUSLY — nothing to encode)"
            } else {
                ""
            },
            if self.incomplete_because.is_empty() {
                String::new()
            } else {
                format!(" ({})", self.incomplete_because.join("; "))
            },
            self.target.premise()
        )
    }
}

/// A CFG lowered to control-flow clauses PLUS value constraints.
///
/// [`DataLowering::control`] is the untouched result of [`crate::lower`], kept whole rather than
/// merged away: everything already proven stands on that encoding, and a reader must be able to
/// see that it was not edited.
#[derive(Clone, Debug)]
pub struct DataLowering {
    /// The control-flow encoding, byte for byte what [`crate::lower`] produced.
    pub control: Lowering,
    /// Control clauses, edge clauses and data clauses, in one variable space.
    pub clauses: Vec<Vec<Lit>>,
    /// Total variables — what [`Solver::new`] wants.
    pub num_vars: usize,
    /// What was and was not encoded.
    pub coverage: DataCoverage,
    /// The function's parameters that earned a bitvector, for reading a model back as concrete
    /// inputs. Empty when data lowering did not apply.
    pub inputs: Vec<(Local, BitVec)>,
    /// **KERNEL-MATH-4 (C10): the FAILURE condition of every `assert` whose condition the encoder
    /// could evaluate** -- `(block, lit)` where `lit` is true exactly when the condition differs from
    /// the value the assert expects (the front end's `check`). An assert absent from this list is a
    /// panic site whenever it is reached, exactly as before; one present panics only when reached
    /// AND `lit` holds. Empty when data lowering did not apply.
    pub assert_fail: Vec<(BlockId, Lit)>,
    /// KERNEL-MATH-4: for a [`Probe`], `(block, lit)` where `lit` is true exactly when the probed value
    /// EXCEEDS the claimed maximum at that block. Empty when no probe was asked or it is not encodable.
    pub probe_gt: Vec<(BlockId, Lit)>,
}

impl DataLowering {
    /// The SAT variable standing for "block `b` is reached". Same numbering as [`crate::lower`].
    pub fn var_for(&self, b: BlockId) -> Option<Var> {
        self.control.var_for(b)
    }

    /// Whether a result from this lowering may be called a proof. Delegates to the control
    /// lowering: an exceeded unwind bound is fatal to a proof regardless of how much data was
    /// encoded.
    pub fn is_sound(&self) -> bool {
        self.control.is_sound()
    }
}

/// Lower a CFG into reachability clauses **with value constraints where the fragment allows**.
///
/// Never weaker than [`crate::lower`]: the control clauses are included unchanged, so anything that
/// encoding refutes this one refutes too. Outside the fragment it is exactly [`crate::lower`] plus
/// a recorded reason.
pub fn lower_with_data(cfg: &Cfg, bound: Bound, target: Target) -> Result<DataLowering, String> {
    lower_with_facts(cfg, bound, target, &NO_FACTS, None)
}

/// [`lower_with_data`] with [`CallFacts`] and an optional [`Probe`] (KERNEL-MATH-4, C10).
pub fn lower_with_facts(
    cfg: &Cfg,
    bound: Bound,
    target: Target,
    facts: &CallFacts,
    probe: Option<Probe>,
) -> Result<DataLowering, String> {
    let control = lower(cfg, bound)?;
    let mut clauses = control.clauses.clone();
    let mut cov = DataCoverage {
        target,
        statements_total: cfg.rvalue_counts().assignments(),
        switches_total: cfg
            .blocks
            .iter()
            .filter(|b| matches!(b.terminator, synthyrion_vmir::Terminator::SwitchInt { .. }))
            .count(),
        locals_total: cfg.decls.len(),
        ..DataCoverage::default()
    };

    // THE LOOP REFUSAL. `r_b` is "reached at some point", so a block in a cycle holds a different
    // value each iteration and one bitvector cannot stand for all of them. Encoding anyway would
    // refute a real execution, which is a false proof — the failure this pipeline is built to
    // refuse. Unrolling is the fix and it is not this change.
    //
    // AND THE TRUNCATED SEARCH, added 2026-08-20. `loops.is_empty()` is only evidence of an acyclic
    // CFG when the search that produced it FINISHED. [`crate::detect_loops`] could previously run
    // out of budget and return an empty list from a graph it had not finished reading, and this
    // condition would then have applied the data layer to a CFG that may contain a loop — the exact
    // false proof the paragraph above refuses. The fact is now reported separately by
    // [`Lowering::truncated`] and is refused here on its own.
    if !control.loops.is_empty() || control.truncated {
        cov.refusal = Some(if control.truncated {
            format!(
                "the loop search did not finish, so the {} loop(s) found so far are not the whole \
                 list and an empty one would not mean acyclic — refusing to pin a local that a \
                 cycle nobody read may rewrite on every iteration",
                control.loops.len()
            )
        } else {
            format!(
                "CFG has {} loop(s) at {:?} — a local in a cycle holds a different value each \
                 iteration, so one bitvector cannot represent it without refuting real executions",
                control.loops.len(),
                control.loops
            )
        });
        // Account for what was never looked at, so `modelled + refused == total` holds even here.
        // A population excluded wholesale and recorded nowhere is a denominator that grew without
        // an explanation.
        cov.locals_refused.cyclic_cfg = cov.locals_total;
        cov.statements_refused.cyclic_cfg = cov.statements_total;
        return Ok(DataLowering {
            num_vars: control.blocks.len(),
            control,
            clauses,
            coverage: cov,
            inputs: Vec::new(),
            assert_fail: Vec::new(),
            probe_gt: Vec::new(),
        });
    }

    let blocks = &control.blocks;
    let idx = |b: BlockId| blocks.iter().position(|x| *x == b).map(|i| i as Var);

    // ── edge variables ───────────────────────────────────────────────────────────────────────
    //
    // One per (block, successor). Numbered after the block variables so the two encoders never
    // alias: two encoders each numbering from 0 into one solver would silently put two unrelated
    // facts on one variable, which is a soundness bug with no symptom until a proof comes back
    // wrong.
    let mut edges: Vec<(BlockId, BlockId)> = Vec::new();
    for b in &cfg.blocks {
        for s in b.terminator.successors() {
            if idx(s).is_some() && idx(b.id).is_some() {
                edges.push((b.id, s));
            }
        }
    }
    let edge_base = blocks.len() as Var;
    let edge_var = |from: BlockId, to: BlockId| -> Option<Var> {
        edges
            .iter()
            .position(|(f, t)| *f == from && *t == to)
            .map(|i| edge_base + i as Var)
    };
    cov.edges = edges.len();

    let before_edge_clauses = clauses.len();
    // Where each block's "leaves by an edge" clause sits, so an encoded assert can weaken its own
    // (below): a block whose assert FAILS does not leave.
    let mut leave_clause: Vec<(BlockId, usize)> = Vec::new();
    for (f, t) in &edges {
        let e = edge_var(*f, *t).expect("just built");
        let fv = idx(*f).expect("edge source is a block");
        let tv = idx(*t).expect("edge target is a block");
        // Taking an edge means both endpoints ran.
        clauses.push(alloc::vec![Lit::negative(e), Lit::positive(fv)]);
        clauses.push(alloc::vec![Lit::negative(e), Lit::positive(tv)]);
    }
    for b in &cfg.blocks {
        let succ = b.terminator.successors();
        if succ.is_empty() {
            continue;
        }
        let Some(bvv) = idx(b.id) else { continue };
        // A reached block leaves by at least one of its edges.
        let mut c = alloc::vec![Lit::negative(bvv)];
        for s in &succ {
            if let Some(e) = edge_var(b.id, *s) {
                c.push(Lit::positive(e));
            }
        }
        leave_clause.push((b.id, clauses.len()));
        clauses.push(c);
        // ACYCLIC ONLY: a block runs at most once, so at most one out-edge is taken. This is the
        // clause that makes two guards on one path contradict rather than merely coexist. It is
        // emitted here and NOT in a cyclic CFG, where it would be false.
        //
        // Skipped above a threshold: pairwise exclusion is quadratic and a jump table with
        // hundreds of arms would dominate the formula. Skipping costs precision, never soundness.
        if succ.len() <= 64 {
            for i in 0..succ.len() {
                for j in (i + 1)..succ.len() {
                    if let (Some(a), Some(b2)) =
                        (edge_var(b.id, succ[i]), edge_var(b.id, succ[j]))
                    {
                        if a != b2 {
                            clauses.push(alloc::vec![Lit::negative(a), Lit::negative(b2)]);
                        }
                    }
                }
            }
        }
    }
    let entry = cfg.entry().expect("lower checked this").id;
    for b in &cfg.blocks {
        if b.id == entry {
            continue;
        }
        let Some(bvv) = idx(b.id) else { continue };
        // A reached block was entered by one of its in-edges.
        let mut c = alloc::vec![Lit::negative(bvv)];
        for p in &cfg.blocks {
            if p.terminator.successors().contains(&b.id) {
                if let Some(e) = edge_var(p.id, b.id) {
                    c.push(Lit::positive(e));
                }
            }
        }
        clauses.push(c);
    }
    let edge_clause_count = clauses.len() - before_edge_clauses;

    // ── values ───────────────────────────────────────────────────────────────────────────────
    let mut enc = Encoder::new(cfg, edge_base + edges.len() as Var, target, facts);
    enc.allocate_locals();
    cov.locals_modelled = enc.vals.len();

    let before_data = enc.bb.num_clauses();
    enc.encode_pairs();
    enc.apply_facts();
    enc.encode_tuples();
    enc.encode_statements(&idx);
    enc.encode_phis(&edge_var);
    enc.encode_switches(&edge_var);

    // ── assert conditions, with their polarity (KERNEL-MATH-4, C10) ──────────────────────────
    //
    // `assert(c, ..) -> [success: bbS, unwind: bbU]` continues to bbS only when `c == expected`, and
    // panics (unwinding to bbU, if named) only when `c != expected`. Encoded exactly that way:
    //   * the success edge implies `ok` and the unwind edge implies `fail` (`fail = !ok`);
    //   * the block's two FORWARD clauses -- control's "a reached block reaches a successor" and the
    //     edge layer's "a reached block leaves by an edge" -- are WEAKENED to "... or it failed",
    //     because an assert that fails does not continue. Weakening a clause can only admit more
    //     executions, never refute one, so this part cannot manufacture a proof; and without it the
    //     forward clauses would force the success edge and with it `ok`, which is how the first
    //     draft of this change proved `v[i]` safe (`synthyrion_prover`'s pipeline tests caught it);
    //   * the failure literal is returned for the panic query, which asks "reached AND failed".
    // A condition the encoder cannot evaluate to ONE bit (a refused local, a projection that is not
    // a checked pair's flag) emits nothing and the assert stays a panic site whenever reached -- the
    // old, weaker answer. So does one whose control forward clause cannot be found to weaken.
    let mut assert_fail: Vec<(BlockId, Lit)> = Vec::new();
    let asserts: Vec<(BlockId, BlockId, synthyrion_vmir::Operand, bool)> = cfg
        .blocks
        .iter()
        .filter_map(|b| match &b.terminator {
            synthyrion_vmir::Terminator::Assert { success, check: Some((op, expected)), .. } => {
                Some((b.id, *success, op.clone(), *expected))
            }
            _ => None,
        })
        .collect();
    for (bid, success, op, expected) in asserts {
        let Some(v) = enc.operand(&op) else { continue };
        if v.width().bits() != 1 {
            continue;
        }
        let Some(rb) = idx(bid) else { continue };
        let succ = cfg.block(bid).map(|b| b.terminator.successors()).unwrap_or_default();
        // Control's forward clause for this block, exactly as `crate::lower` built it.
        let mut fwd = alloc::vec![Lit::negative(rb)];
        for sc in &succ {
            if let Some(sv) = idx(*sc) {
                fwd.push(Lit::positive(sv));
            }
        }
        let Some(ci) = clauses[..before_edge_clauses].iter().position(|c| *c == fwd) else { continue };
        let Some(&(_, li)) = leave_clause.iter().find(|(b, _)| *b == bid) else { continue };
        let bit = v.bit(0);
        let ok = if expected { bit } else { bit.negate() };
        let fail = ok.negate();
        clauses[ci].push(fail);
        clauses[li].push(fail);
        for sc in &succ {
            if let Some(e) = edge_var(bid, *sc) {
                enc.bb.clause(&[Lit::negative(e), if *sc == success { ok } else { fail }]);
            }
        }
        assert_fail.push((bid, fail));
    }
    // ── the probe: does the value exceed its claimed maximum, at each place it is read? ─────────
    let mut probe_gt: Vec<(BlockId, Lit)> = Vec::new();
    if let Some(p) = probe {
        let mut sites: Vec<(BlockId, Option<BitVec>)> = Vec::new();
        match p.at {
            ProbeAt::Return => {
                for b in &cfg.blocks {
                    if matches!(b.terminator, synthyrion_vmir::Terminator::Return) {
                        sites.push((b.id, enc.probe_value(0, p.field)));
                    }
                }
            }
            ProbeAt::LocalAt { block, local } => {
                sites.push((block, enc.probe_value(local, None)));
            }
            ProbeAt::StmtRhs { block, stmt } => {
                let v = cfg
                    .block(block)
                    .and_then(|b| b.statements.get(stmt))
                    .and_then(|s| enc.encode_rvalue(&s.rv.clone()).ok());
                sites.push((block, v));
            }
            ProbeAt::CallArg { block, arg } => {
                let v = match cfg.block(block).map(|b| &b.terminator) {
                    Some(synthyrion_vmir::Terminator::Call { args, .. }) => {
                        args.get(arg).copied().flatten().and_then(|l| enc.probe_value(l, p.field))
                    }
                    _ => None,
                };
                sites.push((block, v));
            }
        }
        for (b, v) in sites {
            // An unencodable value leaves NO literal for the block: the query then cannot be answered
            // UNSAT, so a bound is never claimed over a value the encoder cannot see.
            let Some(v) = v else { continue };
            if p.max >= u128::from(v.width().mask()) {
                continue; // a trivially true claim is not a measurement
            }
            let Ok(c) = enc.bb.constant(p.max as u64, v.width()) else { continue };
            if let Ok(le) = enc.bb.ule(&v, &c) {
                probe_gt.push((b, le.negate()));
            }
        }
    }
    cov.statements_encoded = enc.statements_encoded;
    cov.switches_constrained = enc.switches_constrained;
    cov.locals_refused = enc.locals_refused.clone();
    cov.statements_refused = enc.statements_refused.clone();
    cov.had_anything_to_encode = cov.statements_total > 0 || cov.switches_total > 0;
    cov.data_clauses = enc.bb.num_clauses() - before_data + edge_clause_count;

    // ── completeness: may SAT ever be read as a counterexample here? ─────────────────────────
    let mut why: Vec<String> = Vec::new();
    if !cfg.data_is_trustworthy() {
        let c = cfg.rvalue_counts();
        why.push(format!(
            "front end left {} rvalue(s) unmodelled and {} modelled-but-untyped",
            c.unmodelled, c.modelled_untyped
        ));
    }
    if cov.statements_encoded != cov.statements_total {
        why.push(format!(
            "{} of {} assignment(s) not encoded",
            cov.statements_total - cov.statements_encoded,
            cov.statements_total
        ));
    }
    if cov.switches_constrained != cov.switches_total {
        why.push(format!(
            "{} of {} switch(es) unconstrained",
            cov.switches_total - cov.switches_constrained,
            cov.switches_total
        ));
    }
    let opaque: Vec<&'static str> = cfg
        .blocks
        .iter()
        .filter_map(|b| match &b.terminator {
            // Each of these has a data effect this module cannot see. A call writes its
            // destination out of nowhere; an assert whose condition was NOT encoded above (no
            // readable operand, or one outside the fragment) has no known polarity, so which way
            // its condition must go is unknown; a `Drop` may run arbitrary code.
            synthyrion_vmir::Terminator::Call { .. } => Some("call"),
            synthyrion_vmir::Terminator::Assert { .. } if !assert_fail.iter().any(|(a, _)| *a == b.id) => {
                Some("assert")
            }
            synthyrion_vmir::Terminator::Drop { .. } => Some("drop"),
            synthyrion_vmir::Terminator::Unmodelled(_) => Some("unmodelled terminator"),
            _ => None,
        })
        .collect();
    if !opaque.is_empty() {
        let mut kinds: Vec<&str> = opaque.clone();
        kinds.sort_unstable();
        kinds.dedup();
        why.push(format!(
            "{} terminator(s) with unmodelled data effect ({})",
            opaque.len(),
            kinds.join(", ")
        ));
    }
    cov.applicable = true;
    cov.complete = why.is_empty();
    cov.incomplete_because = why;

    let inputs: Vec<(Local, BitVec)> = cfg
        .params
        .iter()
        .filter_map(|p| enc.value(*p).map(|v| (*p, v.clone())))
        .collect();

    let num_vars = enc.bb.num_vars();
    clauses.extend(enc.bb.into_clauses());
    Ok(DataLowering { control, clauses, num_vars, coverage: cov, inputs, assert_fail, probe_gt })
}

/// Can control reach `target`, **with values considered**?
///
/// Same question and same verdict vocabulary as [`crate::can_reach`], and never a weaker answer:
/// the control clauses are all present, so every `Unreachable` that function returns this one
/// returns too. The difference is that a path whose guards contradict each other now comes back
/// UNSAT — a PROOF where control flow alone could only say `Possible`.
pub fn can_reach_with_data(cfg: &Cfg, block: BlockId, bound: Bound, target: Target) -> Reachability {
    reach_query(cfg, block, bound, target, false, &NO_FACTS)
}

/// Can block `block` be reached AND panic there? For every terminator but an encoded `assert` this
/// is exactly [`can_reach_with_data`]; for an `assert` whose condition the encoder evaluated
/// ([`DataLowering::assert_fail`]) the query also requires the condition to differ from the value
/// the assert expects -- the only executions on which it panics (KERNEL-MATH-4, C10).
pub fn can_panic_at_with_data(cfg: &Cfg, block: BlockId, bound: Bound, target: Target) -> Reachability {
    reach_query(cfg, block, bound, target, true, &NO_FACTS)
}

/// [`can_panic_at_with_data`] under [`CallFacts`].
pub fn can_panic_at_with_facts(cfg: &Cfg, block: BlockId, bound: Bound, target: Target, facts: &CallFacts) -> Reachability {
    reach_query(cfg, block, bound, target, true, facts)
}

/// **THE PROBE QUERY** (KERNEL-MATH-4, C10). Can the probed value EXCEED `probe.max` at the probed place,
/// on an execution that reaches it? `Unreachable` = NO: the bound is PROVEN (every execution that reaches
/// each site has the value at most `max`, relative to the same encoding and premises as a panic proof).
/// `Possible` = the solver found an execution that exceeds it (a candidate, never a claim). `Unknown` =
/// the value is outside the fragment, or no site could be encoded, or the solver gave up -- never a bound.
pub fn probe_exceeds(cfg: &Cfg, bound: Bound, target: Target, facts: &CallFacts, probe: Probe) -> Reachability {
    let dl = match lower_with_facts(cfg, bound, target, facts, Some(probe)) {
        Ok(l) => l,
        Err(e) => return Reachability::Unknown { reason: e },
    };
    if !dl.coverage.applicable {
        return Reachability::Unknown {
            reason: dl.coverage.refusal.clone().unwrap_or_else(|| "data lowering not applied".into()),
        };
    }
    let wanted = match probe.at {
        ProbeAt::Return => cfg.blocks.iter().filter(|b| matches!(b.terminator, synthyrion_vmir::Terminator::Return)).count(),
        ProbeAt::CallArg { .. } | ProbeAt::StmtRhs { .. } | ProbeAt::LocalAt { .. } => 1,
    };
    if wanted == 0 || dl.probe_gt.len() != wanted {
        return Reachability::Unknown {
            reason: format!("probed value not encodable at {} of {wanted} site(s)", wanted.saturating_sub(dl.probe_gt.len())),
        };
    }
    for (b, gt) in &dl.probe_gt {
        let Some(rv) = dl.var_for(*b) else {
            return Reachability::Unknown { reason: format!("block bb{b} is not in this CFG") };
        };
        let mut s = Solver::new(dl.num_vars).with_work_budget(5_000_000); // a probe is one of dozens per function: bounded harder than a panic query
        for c in &dl.clauses {
            s.add_clause(c);
        }
        s.add_clause(&[Lit::positive(rv)]);
        s.add_clause(&[*gt]);
        match s.solve_lrat_checked() {
            Answer::Unsat => {
                if !dl.is_sound() {
                    return Reachability::Unknown { reason: "unwind bound exceeded".into() };
                }
            }
            Answer::Sat(model) => {
                let path: Vec<BlockId> = dl
                    .control
                    .blocks
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| model.get(*i as Var))
                    .map(|(_, b)| *b)
                    .collect();
                return Reachability::Possible { path };
            }
            Answer::Unknown { reason, decisions } => {
                return Reachability::Unknown { reason: format!("solver gave up after {decisions} decisions: {reason}") };
            }
        }
    }
    Reachability::Unreachable
}

fn reach_query(cfg: &Cfg, block: BlockId, bound: Bound, target: Target, at_failure: bool, facts: &CallFacts) -> Reachability {
    let dl = match lower_with_facts(cfg, bound, target, facts, None) {
        Ok(l) => l,
        Err(e) => return Reachability::Unknown { reason: e },
    };
    let Some(tv) = dl.var_for(block) else {
        return Reachability::Unknown {
            reason: format!("block bb{block} is not in this CFG"),
        };
    };

    let mut s = Solver::new(dl.num_vars);
    for c in &dl.clauses {
        s.add_clause(c);
    }
    s.add_clause(&[Lit::positive(tv)]);
    if at_failure {
        if let Some((_, fail)) = dl.assert_fail.iter().find(|(b, _)| *b == block) {
            s.add_clause(&[*fail]);
        }
    }

    match s.solve_lrat_checked() {
        Answer::Unsat => {
            if !dl.is_sound() {
                return Reachability::Unknown {
                    reason: format!(
                        "unreachable within an unwind bound of {}, which was EXCEEDED — \
                         raise the bound; this is not a proof",
                        bound.unwind
                    ),
                };
            }
            Reachability::Unreachable
        }
        Answer::Sat(model) => {
            let path: Vec<BlockId> = dl
                .control
                .blocks
                .iter()
                .enumerate()
                .filter(|(i, _)| model.get(*i as Var))
                .map(|(_, b)| *b)
                .collect();
            Reachability::Possible { path }
        }
        Answer::Unknown { reason, decisions } => Reachability::Unknown {
            reason: format!("solver gave up after {decisions} decisions: {reason}"),
        },
    }
}

/// Can any panic, abort or unreachable block be reached, **with values considered**?
///
/// The same shape as [`crate::panic_free`], including the trustworthiness gate FIRST — a truncated
/// CFG parses with no divergent blocks, and the empty-targets shortcut firing on one is how a
/// parse failure became a proof of safety once already.
pub fn panic_free_with_data(cfg: &Cfg, bound: Bound, target: Target) -> Reachability {
    panic_free_with_facts(cfg, bound, target, &NO_FACTS)
}

/// [`panic_free_with_data`] under [`CallFacts`] (KERNEL-MATH-4, C10).
pub fn panic_free_with_facts(cfg: &Cfg, bound: Bound, target: Target, facts: &CallFacts) -> Reachability {
    if !cfg.is_trustworthy() {
        return Reachability::Unknown {
            reason: format!(
                "cannot judge panic-freedom of `{}`: {} unparsed item(s), so blocks that panic may \
                 never have been read",
                cfg.name,
                cfg.unparsed.len()
            ),
        };
    }
    let targets = cfg.divergent_blocks();
    if targets.is_empty() {
        return Reachability::Unreachable;
    }
    for t in targets {
        match can_panic_at_with_facts(cfg, t, bound, target, facts) {
            Reachability::Unreachable => continue,
            other => return other,
        }
    }
    Reachability::Unreachable
}

/// The value encoder, in a file of its own.
///
/// Moved out of this file on 2026-08-20 under regress rule R2 (1,200-line cap), which was already
/// firing on `path.rs` at 1,444 lines and unbaselined. Not `pub`: [`RvalueEnv`] and
/// [`lower_with_data`] are the only two doors into it.
#[path = "path_encoder.rs"]
mod encoder;

use encoder::Encoder;

// ── the value environment, exposed ───────────────────────────────────────────────────────────

/// **The [`Encoder`]'s value state, made reachable from outside a whole-CFG lowering.**
///
/// Every local of one CFG that the fragment admits, its bitvector, the checked-arithmetic pairs
/// `(_6.0)`/`(_6.1)` read back through, and the running tally of everything refused. This is the
/// environment [`crate::bv_rvalue`] encodes one rvalue against.
///
/// # Why this is a wrapper and not a second implementation
///
/// There is exactly ONE rvalue encoder in this crate — [`Encoder::encode_rvalue`] — and this type
/// exists so it can be CALLED rather than copied. A standalone re-spelling of the same 90 lines
/// would drift from the one `lower_with_data` uses, and the two would then be answering the same
/// question differently while both looking correct. That has already happened three times in this
/// crate's refusal buckets and each time it took a census to notice.
pub struct RvalueEnv<'a> {
    enc: Encoder<'a>,
}

impl<'a> RvalueEnv<'a> {
    /// Allocate a bitvector for every local of `cfg` the fragment admits, under `target`.
    ///
    /// The same three gates [`lower_with_data`] applies, in the same order and from the same code:
    /// width (which needs `target` for `usize`/`isize`), address-taken, single-assignment. Checked
    /// arithmetic is encoded up front so a `(_6.0)` projection resolves.
    pub fn new(cfg: &'a Cfg, target: Target) -> RvalueEnv<'a> {
        let mut enc = Encoder::new(cfg, 0, target, &NO_FACTS);
        enc.allocate_locals();
        enc.encode_pairs();
        RvalueEnv { enc }
    }

    /// `(modelled, declared)` — **a disclosure, never a score.** `0 of 0` and `40 of 40` are both
    /// "100%", which is why this is returned as a pair and never as a rate.
    pub fn local_coverage(&self) -> (usize, usize) {
        (self.enc.vals.len(), self.enc.cfg.decls.len())
    }

    /// Why locals earned no bitvector, by cause. WIDTH and assignment structure, kept apart.
    pub fn locals_refused(&self) -> &Refusals {
        &self.enc.locals_refused
    }

    /// Why rvalues were refused, by cause. **Grows by one on every refusal [`crate::bv_rvalue`]
    /// returns**, which is what makes a returned refusal also a counted one.
    pub fn refused(&self) -> &Refusals {
        &self.enc.statements_refused
    }

    /// One local's bitvector, or `None` when it is outside the fragment.
    pub fn value(&self, l: Local) -> Option<&BitVec> {
        self.enc.value(l)
    }

    /// The clauses accumulated so far — the circuits every encoded rvalue built.
    pub fn clauses(&self) -> &[Vec<Lit>] {
        self.enc.bb.clauses()
    }

    /// Variables allocated so far — what [`Solver::new`] would want.
    pub fn num_vars(&self) -> usize {
        self.enc.bb.num_vars()
    }

    /// Encode one rvalue. **Does NOT tally** — [`crate::bv_rvalue`] does, and the separation is
    /// deliberate: the counting is the half a probe must be able to remove.
    pub(crate) fn encode_rvalue(&mut self, rv: &Rvalue) -> Result<BitVec, RvRefusal> {
        self.enc.encode_rvalue(rv)
    }

    /// Count one refusal into [`RvalueEnv::refused`].
    pub(crate) fn tally(&mut self, why: RvRefusal) {
        why.tally(&mut self.enc.statements_refused);
    }
}

#[cfg(test)]
#[path = "path_tests.rs"]
mod path_tests;

/// KERNEL-MATH-4 (C10): asserts judged on their condition and polarity -- proofs AND convictions.
#[cfg(test)]
#[path = "path_assert_tests.rs"]
mod path_assert_tests;

/// KERNEL-MATH-6: the exact phi and the slice length, proofs and convictions.
#[cfg(test)]
#[path = "path_phi_tests.rs"]
mod path_phi_tests;

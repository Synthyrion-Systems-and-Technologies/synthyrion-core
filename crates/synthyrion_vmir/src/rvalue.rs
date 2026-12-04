// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A **typed rvalue AST** for MIR statements — the DATA half of the front end.
//!
//! [`crate::Statement`] has always carried its right-hand side as an UNPARSED STRING, deliberately:
//! "synthyrion_vcompile needs the rvalue structure and will do that lowering; guessing at it here would
//! mean two places understand MIR syntax and one of them would be wrong first."
//!
//! That decision held while `synthyrion_vcompile::lower()` encoded control flow only. It stopped holding
//! the moment `synthyrion_vcompile::bv` existed: bit-blasting needs OPERANDS, OPERATORS and WIDTHS, and
//! nothing can consume `_2 = Lt(copy _1, const 0_i32)` as a string. So the syntax knowledge lands
//! HERE, in the one crate that already understands MIR text, and `lower()` consumes a tree.
//!
//! # The original string is kept, always
//!
//! [`crate::Statement::rvalue`] is untouched. This module adds [`crate::Statement::rv`] alongside
//! it. Every consumer that reads the text — `synthyrion_flow`, `synthyrion_vlift` — keeps working unchanged,
//! and anything this parser gets wrong is checkable against the text it came from.
//!
//! # Nothing is dropped, and an unparsed rvalue says so in its own type
//!
//! The rule the whole suite runs on: *a silently-dropped rvalue makes a CFG look simpler than it
//! is, and simpler means easier to prove unreachable — a false proof.* So an rvalue this parser
//! does not model becomes [`Rvalue::Unmodelled`] carrying its text, exactly as an unmodelled
//! terminator becomes [`crate::Terminator::Unmodelled`]. It is never absent and never approximated.
//!
//! [`crate::Cfg::is_trustworthy`] is **not** changed by this module, and that is deliberate rather
//! than an omission. It gates the CONTROL-FLOW claim, `synthyrion_prover` and `synthyrion_verify` stand on its
//! current meaning, and folding a new failure source into it would invalidate proofs that are about
//! something else. The data half gets its own gate of the same shape —
//! [`crate::Cfg::data_is_trustworthy`] — which is what a caller must check before encoding VALUES.
//! Two questions, two gates; one gate answering both would answer neither honestly.
//!
//! # Widths are carried, and an unknown width is spelled `Unknown`
//!
//! `synthyrion_vcompile::bv` REFUSES a width mismatch by design, because coercing one would encode a
//! different program than the one being verified. That refusal is only worth anything if the widths
//! reaching it are real. MIR text does not state a width for every local, so [`IntTy::Unknown`]
//! exists and is returned whenever the type is absent or is not a machine integer. **It is never a
//! default and never a guess.** A silently-assumed `i32` would encode a different program and
//! nothing downstream could tell.
//!
//! `usize`/`isize` are the honest middle case and are modelled as such: the SIGNEDNESS is known
//! from the name, the WIDTH is target-dependent and is not written in the dump. So
//! [`IntTy::bits`] returns `None` for them while [`IntTy::is_signed`] returns an answer. A caller
//! that needs a width must refuse; a caller that only needs signedness need not.

use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::Local;

/// A machine integer type, as written in MIR.
///
/// `Unknown` is a first-class answer, not a failure to try. See the module header.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntTy {
    Bool,
    I8,
    I16,
    I32,
    I64,
    I128,
    /// Signedness known, width target-dependent and absent from the dump.
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    /// Signedness known, width target-dependent and absent from the dump.
    Usize,
    /// Not a machine integer this parser recognises, or no type was stated at all.
    ///
    /// **Never a default.** A guessed width is a different program.
    Unknown,
}

impl IntTy {
    /// The type named by a MIR type string, or [`IntTy::Unknown`].
    ///
    /// Exact match only. `&u32`, `Vec<u8>` and `*const u8` are all `Unknown`: they are not machine
    /// integers, and reading the `u32` out of `&u32` would model a read of the pointee as if it
    /// were the value.
    pub fn parse(ty: &str) -> IntTy {
        match ty.trim() {
            "bool" => IntTy::Bool,
            "i8" => IntTy::I8,
            "i16" => IntTy::I16,
            "i32" => IntTy::I32,
            "i64" => IntTy::I64,
            "i128" => IntTy::I128,
            "isize" => IntTy::Isize,
            "u8" => IntTy::U8,
            "u16" => IntTy::U16,
            "u32" => IntTy::U32,
            "u64" => IntTy::U64,
            "u128" => IntTy::U128,
            "usize" => IntTy::Usize,
            _ => IntTy::Unknown,
        }
    }

    /// The width in bits, or `None` when the dump does not determine it.
    ///
    /// `None` for `Unknown` — nothing is known — and for `usize`/`isize`, whose width is a property
    /// of the target rather than of the text. `bool` is 1: that is what a `switchInt` on a bool
    /// discriminates, and it is what `bv` needs to encode a comparison result.
    pub fn bits(self) -> Option<u32> {
        match self {
            IntTy::Bool => Some(1),
            IntTy::I8 | IntTy::U8 => Some(8),
            IntTy::I16 | IntTy::U16 => Some(16),
            IntTy::I32 | IntTy::U32 => Some(32),
            IntTy::I64 | IntTy::U64 => Some(64),
            IntTy::I128 | IntTy::U128 => Some(128),
            IntTy::Isize | IntTy::Usize | IntTy::Unknown => None,
        }
    }

    /// Whether this type is a pointer-sized integer, whose width the dump can never state.
    ///
    /// The one cause behind 65% of the data layer's refused locals, measured 2026-08-17. Named so a
    /// caller can COUNT it apart from "no width for some other reason" — an accessor returning a
    /// `&str` and an index into a slice are both `bits() == None` and are entirely different pieces
    /// of work.
    pub fn is_pointer_sized(self) -> bool {
        matches!(self, IntTy::Isize | IntTy::Usize)
    }

    /// The width in bits GIVEN a caller-stated target pointer width.
    ///
    /// # This does not weaken [`IntTy::bits`], and must never be made to
    ///
    /// `bits_for_target(None)` is [`IntTy::bits`] exactly — `usize`/`isize` stay unknown, and the
    /// parser still refuses to invent a width. The only thing added is a CHANNEL: a caller that
    /// KNOWS the target it is reasoning about can say so, and the width then enters the encoding as
    /// a stated premise rather than as an assumption buried here.
    ///
    /// **There is deliberately no default.** A `Some(64)` fallback would convert an honest refusal
    /// into a proof that is false on a 32-bit target, at the scale of every `usize` in the tree,
    /// and nothing downstream could tell the difference.
    pub fn bits_for_target(self, pointer_bits: Option<u32>) -> Option<u32> {
        if self.is_pointer_sized() {
            pointer_bits
        } else {
            self.bits()
        }
    }

    /// Whether values of this type are signed, or `None` when nothing is known.
    ///
    /// Separate from [`IntTy::bits`] on purpose: `usize` answers this and not that. Signed and
    /// unsigned comparison are DIFFERENT circuits in `bv` — `0xFF < 0x00` is false unsigned and
    /// true signed — so a caller that guesses here encodes the wrong relation.
    pub fn is_signed(self) -> Option<bool> {
        match self {
            IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128 | IntTy::Isize => {
                Some(true)
            }
            IntTy::Bool | IntTy::U8 | IntTy::U16 | IntTy::U32 | IntTy::U64 | IntTy::U128
            | IntTy::Usize => Some(false),
            IntTy::Unknown => None,
        }
    }

    /// Whether this type is fully determined by the dump — a known signedness AND a known width.
    ///
    /// The predicate `lower()` must check before handing a local to `bv`.
    pub fn is_fully_determined(self) -> bool {
        self.bits().is_some() && self.is_signed().is_some()
    }
}

/// A constant operand.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstValue {
    /// An integer literal with the type rustc wrote on it — `const 0_i32`, `const 63_usize`.
    ///
    /// Held as `i128` so every width and both signednesses fit without a lossy step here. Whether
    /// the value fits its declared width is `bv`'s refusal to make, not this parser's.
    Int { value: i128, ty: IntTy },
    Bool(bool),
    /// A constant not reduced to a scalar — `const ALPHABET`, `const f::promoted[1]`,
    /// `const "text"`, a float, a char, a function item.
    ///
    /// Named rather than dropped: a constant whose value is unknown is not a constant of value
    /// zero, and encoding it as one would prove a theorem about a different program.
    Opaque(String),
}

/// A place, as read or written.
///
/// Only ever built for a place that is NOT a plain local — a plain local is represented directly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    /// The FIRST local named by the text, when there is one. `None` for a static or a promoted.
    ///
    /// **Not the only local read.** `(*_13)[_16]` reads `_13` and `_16`; this field carries `_13`.
    /// Use [`Place::locals`] when every read matters — a consumer that treats `base` as the whole
    /// read set will miss an index and draw a dataflow edge that does not exist.
    pub base: Option<Local>,
    /// The field index when the projection is exactly `(_N.K: T)`, e.g. `0` for `(_6.0: usize)`.
    ///
    /// Load-bearing rather than convenient: rustc lowers checked arithmetic to
    /// `_6 = AddWithOverflow(a, b)` followed by `move (_6.0: T)` for the value and
    /// `(_6.1: bool)` for the overflow flag. Without this index the two halves of a
    /// [`Rvalue::CheckedBinaryOp`] cannot be told apart, and `bv` names both.
    pub field: Option<u32>,
    /// Verbatim, always.
    pub text: String,
}

impl Place {
    /// Every local named in the place text, in order, duplicates kept.
    pub fn locals(&self) -> Vec<Local> {
        crate::locals_in(&self.text)
    }
}

/// A value an rvalue reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operand {
    /// `copy _1`
    Copy(Local),
    /// `move _1`
    Move(Local),
    /// `const 0_i32`
    Const(ConstValue),
    /// A `copy`/`move` of a PROJECTED place — `copy (_6.0: usize)`, `copy (*_13)[_16]`,
    /// `copy ((_10 as Some).0: &[u8])`.
    ///
    /// Never reduced to its base local. Reducing it would model a read of the WHOLE local where
    /// the program reads one field or one element, which is a strictly larger read set and would
    /// hand `bv` a value the program never loaded.
    Projection { moved: bool, place: Place },
    /// Not recognised as an operand. Verbatim.
    Unmodelled(String),
}

impl Operand {
    /// The plain local this operand reads, if it is one.
    ///
    /// `None` for a constant AND for a projection — a projection genuinely does not read a plain
    /// local, and answering `Some(base)` here is exactly the reduction [`Operand::Projection`]
    /// exists to refuse.
    pub fn local(&self) -> Option<Local> {
        match self {
            Operand::Copy(l) | Operand::Move(l) => Some(*l),
            _ => None,
        }
    }

    /// Whether this operand is something `bv` could be handed: a plain local, or a scalar constant.
    pub fn is_typed(&self) -> bool {
        match self {
            Operand::Copy(_) | Operand::Move(_) => true,
            Operand::Const(ConstValue::Int { .. }) | Operand::Const(ConstValue::Bool(_)) => true,
            Operand::Const(ConstValue::Opaque(_))
            | Operand::Projection { .. }
            | Operand::Unmodelled(_) => false,
        }
    }
}

/// A binary operator, spelled as rustc spells it in MIR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    /// `Offset(ptr, delta)` — pointer arithmetic. Kept because MIR emits it; it is NOT integer
    /// arithmetic and a consumer must not treat it as `Add`.
    Offset,
}

impl BinOp {
    /// The operator named by a MIR head token, with whether it is the CHECKED form.
    ///
    /// `AddWithOverflow` is `(Add, true)`: same operator, different result shape — a pair of
    /// `(value, did_overflow)` rather than a value. Collapsing the two would lose the overflow
    /// flag, which is the half a panic-freedom proof is actually about.
    pub fn parse(name: &str) -> Option<(BinOp, bool)> {
        if let Some(base) = name.strip_suffix("WithOverflow") {
            return Self::plain(base).map(|op| (op, true));
        }
        Self::plain(name).map(|op| (op, false))
    }

    fn plain(name: &str) -> Option<BinOp> {
        Some(match name {
            "Add" => BinOp::Add,
            "Sub" => BinOp::Sub,
            "Mul" => BinOp::Mul,
            "Div" => BinOp::Div,
            "Rem" => BinOp::Rem,
            "Lt" => BinOp::Lt,
            "Le" => BinOp::Le,
            "Gt" => BinOp::Gt,
            "Ge" => BinOp::Ge,
            "Eq" => BinOp::Eq,
            "Ne" => BinOp::Ne,
            "BitAnd" => BinOp::BitAnd,
            "BitOr" => BinOp::BitOr,
            "BitXor" => BinOp::BitXor,
            "Shl" => BinOp::Shl,
            "Shr" => BinOp::Shr,
            "Offset" => BinOp::Offset,
            _ => return None,
        })
    }

    /// Whether the result is a `bool` rather than a value of the operand type.
    ///
    /// The width question `bv` asks: `Lt(u32, u32)` produces ONE bit, and encoding it at 32 would
    /// be a width mismatch that `bv` would then refuse for the wrong reason.
    pub fn is_comparison(self) -> bool {
        matches!(
            self,
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne
        )
    }
}

/// A unary operator, spelled as rustc spells it in MIR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    /// `Not(x)` — bitwise on integers, logical on `bool`. Which one it is depends on the OPERAND
    /// TYPE, which is why the type table matters and a default would silently pick one.
    Not,
    Neg,
    /// `PtrMetadata(p)` — the length of a slice reference, or `()` for a thin pointer. Not
    /// arithmetic; it is the source of every `Lt(idx, len)` bounds check in real MIR.
    PtrMetadata,
}

impl UnOp {
    pub fn parse(name: &str) -> Option<UnOp> {
        Some(match name {
            "Not" => UnOp::Not,
            "Neg" => UnOp::Neg,
            "PtrMetadata" => UnOp::PtrMetadata,
            _ => return None,
        })
    }
}

/// The parenthesised cast kind MIR writes after `as <ty>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CastKind {
    IntToInt,
    IntToFloat,
    FloatToInt,
    FloatToFloat,
    PtrToPtr,
    FnPtrToPtr,
    Transmute,
    PointerCoercion,
    PointerExposeProvenance,
    PointerWithExposedProvenance,
    /// A kind not listed here. Verbatim, so a toolchain that adds one is visible rather than
    /// quietly folded into the nearest neighbour.
    Other(String),
}

impl CastKind {
    pub fn parse(text: &str) -> CastKind {
        // `PointerCoercion(Unsize, AsCast)` carries arguments; the head token is the kind.
        let head = text.trim().split('(').next().unwrap_or("").trim();
        match head {
            "IntToInt" => CastKind::IntToInt,
            "IntToFloat" => CastKind::IntToFloat,
            "FloatToInt" => CastKind::FloatToInt,
            "FloatToFloat" => CastKind::FloatToFloat,
            "PtrToPtr" => CastKind::PtrToPtr,
            "FnPtrToPtr" => CastKind::FnPtrToPtr,
            "Transmute" => CastKind::Transmute,
            "PointerCoercion" => CastKind::PointerCoercion,
            "PointerExposeProvenance" => CastKind::PointerExposeProvenance,
            "PointerWithExposedProvenance" => CastKind::PointerWithExposedProvenance,
            _ => CastKind::Other(text.trim().to_string()),
        }
    }
}

/// A MIR right-hand side.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rvalue {
    /// `copy _1`, `move _2`, `const 0_i32`.
    Use(Operand),
    /// `Lt(copy _1, const 0_i32)`.
    BinaryOp(BinOp, Operand, Operand),
    /// `AddWithOverflow(copy _4, const 4_usize)`.
    ///
    /// The result is a PAIR: `.0` is the wrapping value, `.1` is the overflow flag. Real MIR reads
    /// them back through [`Place::field`], and `assert(!move (_6.1: bool), ...)` is how an
    /// arithmetic-overflow panic site appears. `bv` names both halves of an addition, so this maps
    /// onto it directly — but only if the two are kept distinct here.
    CheckedBinaryOp(BinOp, Operand, Operand),
    /// `Not(move _3)`, `Neg(copy _1)`, `PtrMetadata(copy _1)`.
    UnaryOp(UnOp, Operand),
    /// `move _15 as u32 (IntToInt)`.
    ///
    /// The target type is parsed AND kept verbatim. `bv` has no coercion — a cast is an explicit
    /// zero-extend, sign-extend or truncate chosen from the SOURCE and TARGET types, so both must
    /// survive to the lowering.
    Cast {
        kind: CastKind,
        operand: Operand,
        to: IntTy,
        to_text: String,
    },
    /// `&_2`, `&mut _9`, `&raw const _5`.
    Ref { mutable: bool, raw: bool, place: Place },
    /// `discriminant(_10)` — the enum tag a `switchInt` then branches on.
    Discriminant(Place),
    /// `StorageLive(_3)`, `StorageDead(_3)`, `nop` — a statement that assigns nothing.
    ///
    /// Not an rvalue, and deliberately EXCLUDED from the parsed/unparsed denominator: counting a
    /// storage marker as "parsed" would inflate the numerator with lines that carry no value, and
    /// a denominator is a disclosure rather than a score.
    Marker(String),
    /// Recognised as a right-hand side, but not one this parser models. **Verbatim, never dropped.**
    ///
    /// Aggregates (`(move _1, move _2)`, `[const 0_u8; 4]`, `Some(move _8)`, a closure), and any
    /// operator a future toolchain adds, land here. They are visible in
    /// [`crate::Cfg::unmodelled_rvalues`] and they make [`crate::Cfg::data_is_trustworthy`] false.
    Unmodelled(String),
}

impl Rvalue {
    /// Parse one right-hand side. Total: every input produces a value, and an unrecognised one
    /// produces [`Rvalue::Unmodelled`] carrying its text.
    pub fn parse(text: &str) -> Rvalue {
        let t = text.trim().trim_end_matches(';').trim();
        // `ConstEvalCounter` added 2026-08-21 alongside `nop`, for the same reason and in step with
        // `parse_statement`: it is a statement that assigns nothing. Kept in lockstep deliberately —
        // a statement the CONTROL side models and the DATA side calls `Unmodelled` would report a
        // known construct as unknown values.
        if t.starts_with("StorageLive")
            || t.starts_with("StorageDead")
            || t == "nop"
            || t == "ConstEvalCounter"
        {
            return Rvalue::Marker(t.to_string());
        }
        // A cast FIRST: `move _15 as u32 (IntToInt)` would otherwise be read as a bare operand
        // with a trailing mystery. The ` as ` must be at nesting depth zero — the downcast inside
        // `copy ((_10 as Some).0: &[u8])` is not a cast and reading it as one would invent a
        // conversion the program does not perform.
        if let Some(rv) = parse_cast(t) {
            return rv;
        }
        if let Some(rest) = t.strip_prefix('&') {
            let (raw, rest) = match rest.strip_prefix("raw ") {
                Some(r) => (true, r),
                None => (false, rest),
            };
            let (mutable, rest) = if let Some(r) = rest.strip_prefix("mut ") {
                (true, r)
            } else if let Some(r) = rest.strip_prefix("const ") {
                (false, r)
            } else {
                (false, rest)
            };
            return Rvalue::Ref { mutable, raw, place: parse_place(rest.trim()) };
        }
        if let Some((head, inner)) = split_call(t) {
            if head == "discriminant" {
                return Rvalue::Discriminant(parse_place(inner.trim()));
            }
            let args = split_top_level(inner);
            if let Some((op, checked)) = BinOp::parse(head) {
                if args.len() == 2 {
                    let a = parse_operand(args[0]);
                    let b = parse_operand(args[1]);
                    return if checked {
                        Rvalue::CheckedBinaryOp(op, a, b)
                    } else {
                        Rvalue::BinaryOp(op, a, b)
                    };
                }
                // A binary operator that did not arrive with two operands is not one we understand.
                return Rvalue::Unmodelled(t.to_string());
            }
            if let Some(op) = UnOp::parse(head) {
                if args.len() == 1 {
                    return Rvalue::UnaryOp(op, parse_operand(args[0]));
                }
                return Rvalue::Unmodelled(t.to_string());
            }
        }
        match parse_operand(t) {
            Operand::Unmodelled(_) => Rvalue::Unmodelled(t.to_string()),
            o => Rvalue::Use(o),
        }
    }

    /// Whether the SHAPE was recognised — i.e. this is not [`Rvalue::Unmodelled`].
    ///
    /// Weaker than [`Rvalue::is_fully_typed`] and reported separately, because the two are
    /// different pieces of news: "we know this is a `Lt` of two things" is real progress over "we
    /// have no idea what this line is", and collapsing them would hide which of the two the
    /// remaining work is.
    pub fn is_modelled(&self) -> bool {
        !matches!(self, Rvalue::Unmodelled(_))
    }

    /// Whether this is a storage marker rather than an assignment.
    pub fn is_marker(&self) -> bool {
        matches!(self, Rvalue::Marker(_))
    }

    /// Whether every operand resolves to a plain local or a scalar constant.
    ///
    /// **This does NOT claim `bv` can encode it.** `bv` has no multiplier, no divider and no barrel
    /// shifter today, and it refuses widths it cannot represent. Those are its refusals to make,
    /// and asserting them here would be this crate guessing about another crate's capabilities —
    /// which would go stale silently the first time `bv` gains an operation.
    pub fn is_fully_typed(&self) -> bool {
        match self {
            Rvalue::Use(o) | Rvalue::UnaryOp(_, o) => o.is_typed(),
            Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
                a.is_typed() && b.is_typed()
            }
            Rvalue::Cast { operand, to, .. } => operand.is_typed() && *to != IntTy::Unknown,
            // A reference, a discriminant and an aggregate are all real rvalues that carry no
            // scalar this layer can hand to `bv`. Reported as not-yet-typed rather than as
            // failures: the distinction is in `is_modelled`.
            Rvalue::Ref { .. } | Rvalue::Discriminant(_) => false,
            Rvalue::Marker(_) | Rvalue::Unmodelled(_) => false,
        }
    }

    /// Every operand this rvalue reads, in order.
    pub fn operands(&self) -> Vec<&Operand> {
        match self {
            Rvalue::Use(o) | Rvalue::UnaryOp(_, o) => alloc::vec![o],
            Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => alloc::vec![a, b],
            Rvalue::Cast { operand, .. } => alloc::vec![operand],
            Rvalue::Ref { .. }
            | Rvalue::Discriminant(_)
            | Rvalue::Marker(_)
            | Rvalue::Unmodelled(_) => Vec::new(),
        }
    }

    /// Every local this rvalue reads, in order, duplicates kept.
    ///
    /// Includes the locals inside a projection, a reference and a discriminant — a read through a
    /// projection is still a read, and a dataflow consumer that saw only plain locals would report
    /// a variable as never used while the program uses it.
    pub fn reads(&self) -> Vec<Local> {
        let mut out = Vec::new();
        match self {
            Rvalue::Ref { place, .. } | Rvalue::Discriminant(place) => out.extend(place.locals()),
            _ => {
                for o in self.operands() {
                    match o {
                        Operand::Copy(l) | Operand::Move(l) => out.push(*l),
                        Operand::Projection { place, .. } => out.extend(place.locals()),
                        Operand::Const(_) | Operand::Unmodelled(_) => {}
                    }
                }
            }
        }
        out
    }
}

// ── parsing helpers ─────────────────────────────────────────────────────────────────────────────

/// `_12` -> `Some(12)`. Digits only after the underscore, so `_6.0` and `_u32` are both refused.
fn plain_local(s: &str) -> Option<Local> {
    let rest = s.trim().strip_prefix('_')?;
    if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    rest.parse::<Local>().ok()
}

/// A place that is not a plain local.
fn parse_place(text: &str) -> Place {
    let text = text.trim();
    Place {
        base: crate::locals_in(text).first().copied(),
        field: field_index(text),
        text: text.to_string(),
    }
}

/// `(_6.0: usize)` -> `Some(0)`. Exactly that shape and nothing deeper.
///
/// A downcast (`((_10 as Some).0: &[u8])`) deliberately yields `None`: it is a field of a VARIANT,
/// not a field of the local, and reporting `0` would make an enum payload indistinguishable from a
/// tuple element — which is how a checked-arithmetic overflow flag could be confused with an
/// unrelated `.0`.
fn field_index(text: &str) -> Option<u32> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let (place, _ty) = inner.split_once(':')?;
    let (base, idx) = place.trim().split_once('.')?;
    plain_local(base)?;
    idx.trim().parse::<u32>().ok()
}

pub(crate) fn parse_operand(text: &str) -> Operand {
    let t = text.trim();
    if let Some(rest) = t.strip_prefix("copy ") {
        return place_operand(false, rest);
    }
    if let Some(rest) = t.strip_prefix("move ") {
        return place_operand(true, rest);
    }
    if let Some(rest) = t.strip_prefix("const ") {
        return Operand::Const(parse_const(rest));
    }
    // A bare place is NOT accepted as an operand. Modern MIR always writes `copy` or `move` on an
    // operand, so a bare one means this is something else — and inventing a `Copy` here would
    // manufacture a read the text never stated.
    Operand::Unmodelled(t.to_string())
}

fn place_operand(moved: bool, rest: &str) -> Operand {
    let rest = rest.trim();
    match plain_local(rest) {
        Some(l) if moved => Operand::Move(l),
        Some(l) => Operand::Copy(l),
        None => Operand::Projection { moved, place: parse_place(rest) },
    }
}

/// Integer suffixes, longest-first is unnecessary here because no suffix is a suffix of another
/// (`_u8` is not a suffix of `_u128`).
const INT_SUFFIXES: [(&str, IntTy); 12] = [
    ("_i8", IntTy::I8),
    ("_i16", IntTy::I16),
    ("_i32", IntTy::I32),
    ("_i64", IntTy::I64),
    ("_i128", IntTy::I128),
    ("_isize", IntTy::Isize),
    ("_u8", IntTy::U8),
    ("_u16", IntTy::U16),
    ("_u32", IntTy::U32),
    ("_u64", IntTy::U64),
    ("_u128", IntTy::U128),
    ("_usize", IntTy::Usize),
];

fn parse_const(text: &str) -> ConstValue {
    let t = text.trim();
    if t == "true" {
        return ConstValue::Bool(true);
    }
    if t == "false" {
        return ConstValue::Bool(false);
    }
    for (suffix, ty) in INT_SUFFIXES {
        if let Some(head) = t.strip_suffix(suffix) {
            if let Ok(value) = head.parse::<i128>() {
                return ConstValue::Int { value, ty };
            }
        }
    }
    // A literal with no suffix, a float, a char, a promoted, a path, a string. Not a scalar this
    // parser will claim to know — and a constant of unknown value is not a constant of value zero.
    ConstValue::Opaque(t.to_string())
}

fn parse_cast(t: &str) -> Option<Rvalue> {
    let at = find_top_level(t, " as ")?;
    let lhs = &t[..at];
    let rhs = t[at + 4..].trim();
    let (open, close) = trailing_group(rhs)?;
    let to_text = rhs[..open].trim();
    let kind_text = &rhs[open + 1..close];
    Some(Rvalue::Cast {
        kind: CastKind::parse(kind_text),
        operand: parse_operand(lhs),
        to: IntTy::parse(to_text),
        to_text: to_text.to_string(),
    })
}

/// `Lt(copy _1, const 0_i32)` -> `("Lt", "copy _1, const 0_i32")`.
///
/// The head must be a bare identifier: `Option::<u32>::Some(move _8)` and `(move _1, move _2)` both
/// return `None`, which is what sends them to [`Rvalue::Unmodelled`] rather than to a wrong
/// operator.
fn split_call(t: &str) -> Option<(&str, &str)> {
    let t = t.trim();
    if !t.ends_with(')') {
        return None;
    }
    let close = t.len() - 1;
    let open = match_open(t, close)?;
    let head = &t[..open];
    if head.is_empty() || !head.bytes().all(|b| b == b'_' || b.is_ascii_alphanumeric()) {
        return None;
    }
    Some((head, &t[open + 1..close]))
}

/// The index of the `(` matching the `)` at `close`.
fn match_open(s: &str, close: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, c) in s[..=close].char_indices().rev() {
        match c {
            ')' => depth += 1,
            '(' => {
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

/// The final balanced `(..)` group, when the string ENDS with it.
fn trailing_group(s: &str) -> Option<(usize, usize)> {
    let s = s.trim_end();
    if !s.ends_with(')') {
        return None;
    }
    let close = s.len() - 1;
    let open = match_open(s, close)?;
    if open == 0 {
        return None;
    }
    Some((open, close))
}

/// Split on commas at nesting depth zero.
///
/// The `->` guard is the one already learned in `parse_params`: the `>` of an arrow closes
/// nothing, and counting it drove the depth negative so that every later comma read as top level.
fn split_top_level(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut nest = 0i32;
    let mut start = 0usize;
    for (i, c) in s.char_indices() {
        match c {
            '(' | '[' | '{' | '<' => nest += 1,
            '>' if i > 0 && bytes[i - 1] == b'-' => {}
            ')' | ']' | '}' | '>' => nest -= 1,
            ',' if nest == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&s[start..]);
    out
}

/// The index of `needle` at nesting depth zero.
fn find_top_level(s: &str, needle: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut nest = 0i32;
    for (i, c) in s.char_indices() {
        if nest == 0 && s[i..].starts_with(needle) {
            return Some(i);
        }
        match c {
            '(' | '[' | '{' | '<' => nest += 1,
            '>' if i > 0 && bytes[i - 1] == b'-' => {}
            ')' | ']' | '}' | '>' => nest -= 1,
            _ => {}
        }
    }
    None
}

/// How many rvalues of each kind a CFG holds.
///
/// **A disclosure, not a score.** `unmodelled` is the deliverable as much as `typed` is: a parser
/// that reported only what it understood would look better the less it attempted.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RvalueCounts {
    /// Shape recognised AND every operand a plain local or a scalar constant.
    pub typed: usize,
    /// Shape recognised, but at least one operand is a projection or an opaque constant — or the
    /// rvalue is a reference or a discriminant, which carry no scalar.
    pub modelled_untyped: usize,
    /// Shape not recognised at all.
    pub unmodelled: usize,
    /// `StorageLive`/`StorageDead`/`nop`. Not part of the denominator.
    pub markers: usize,
}

impl RvalueCounts {
    /// Statements that are actual assignments — the denominator.
    pub fn assignments(&self) -> usize {
        self.typed + self.modelled_untyped + self.unmodelled
    }

    pub fn add(&mut self, rv: &Rvalue) {
        if rv.is_marker() {
            self.markers += 1;
        } else if !rv.is_modelled() {
            self.unmodelled += 1;
        } else if rv.is_fully_typed() {
            self.typed += 1;
        } else {
            self.modelled_untyped += 1;
        }
    }

    pub fn merge(&mut self, other: RvalueCounts) {
        self.typed += other.typed;
        self.modelled_untyped += other.modelled_untyped;
        self.unmodelled += other.unmodelled;
        self.markers += other.markers;
    }
}

#[cfg(test)]
#[path = "rvalue_tests.rs"]
mod rvalue_tests;

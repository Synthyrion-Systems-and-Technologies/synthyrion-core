-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
-- HAND-WRITTEN (not generated): Lean models of the Rust standard-library functions that Aeneas
-- left as holes for `synthyrion_pmm` (the generated hole list is in FunsExternal_Template).
-- Each is DEFINED here from the documented semantics of the core function, so no axiom is used
-- except `last_mut`, which only `FrameAllocator::new` calls (and is not refined yet).
module
public import Aeneas
public import SynthyrionPmm.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
open synthyrion_pmm

/-- Count of trailing one bits of `w`, looking at most `fuel` bits. -/
def tonesAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, w => if w % 2 = 1 then 1 + tonesAux fuel (w / 2) else 0

/-- `u64::saturating_mul`: the product clamped to `u64::MAX`. -/
def core.num.U64.saturating_mul (a b : Std.U64) : Result Std.U64 :=
  ok ⟨BitVec.ofNat _ (min (a.bv.toNat * b.bv.toNat) (2 ^ 64 - 1))⟩

/-- `usize::div_ceil` (panics on a zero divisor). -/
def core.num.Usize.div_ceil (a b : Std.Usize) : Result Std.Usize :=
  if b.bv.toNat = 0 then fail .panic
  else ok ⟨BitVec.ofNat _ ((a.bv.toNat + b.bv.toNat - 1) / b.bv.toNat)⟩

/-- `<&u64 as BitAnd<u64>>::bitand`. -/
def Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand (a b : Std.U64) : Result Std.U64 :=
  ok (a &&& b)

/-- `[T]::last_mut`: the one remaining axiom (used only by `FrameAllocator::new`). -/
axiom core.slice.Slice.last_mut
  {T : Type _} : Slice T → Result ((Option T) × (Option T → Slice T))

/-- `FrameAllocator::alloc` is OPAQUE: it iterates with `iter_mut().enumerate()`, which the Aeneas
Lean library at this revision cannot model (the generated trait impl does not typecheck). It is
therefore NOT refined; making it provable needs either an Aeneas iterator model or an index loop in the source. -/
axiom synthyrion_pmm.FrameAllocator.alloc
  : synthyrion_pmm.FrameAllocator → Result ((Option synthyrion_pmm.Frame) × synthyrion_pmm.FrameAllocator)

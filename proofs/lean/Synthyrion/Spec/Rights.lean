-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Basic
/-!
# Rights lattice facts

Proved from the `BitVec` AND laws (associativity, commutativity, idempotence) so that the proofs
rest on Lean's kernel alone: no `bv_decide` (which would add the `ofReduceBool` native axiom).
-/
namespace Synthyrion.Spec

theorem Rights.sub_refl (a : Rights) : a.sub a := by
  unfold Rights.sub; simp

theorem Rights.sub_trans {a b c : Rights} (h1 : a.sub b) (h2 : b.sub c) : a.sub c := by
  unfold Rights.sub at *
  calc a &&& c = (a &&& b) &&& c := by rw [h1]
    _ = a &&& (b &&& c) := BitVec.and_assoc a b c
    _ = a &&& b := by rw [h2]
    _ = a := h1

/-- Attenuation never adds a right. -/
theorem Rights.and_sub (a m : Rights) : (a &&& m).sub a := by
  unfold Rights.sub
  calc (a &&& m) &&& a = a &&& (a &&& m) := BitVec.and_comm _ _
    _ = (a &&& a) &&& m := (BitVec.and_assoc a a m).symm
    _ = a &&& m := by simp

theorem Rights.and_sub_all {a : Rights} (h : a.sub R_ALL) (m : Rights) : (a &&& m).sub R_ALL :=
  Rights.sub_trans (Rights.and_sub a m) h

/-- `has` is monotone in the holder: a bigger rights set has everything a smaller one has. -/
theorem Rights.has_of_sub {r q p : Rights} (hh : r.has q) (hs : r.sub p) : p.has q :=
  Rights.sub_trans hh hs

end Synthyrion.Spec

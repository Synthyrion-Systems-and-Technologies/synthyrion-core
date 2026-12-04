-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Rights
import SynthyrionCaps.Funs
/-!
# Refinement: `synthyrion_caps` (Rust, extracted by Charon + Aeneas) refines the abstract capability model

The Lean definitions in `SynthyrionCaps/Funs.lean` are the machine translation of
`crates/synthyrion_caps/src/lib.rs`. Each theorem below says a translated function (a) never fails
(returns `ok`) and (b) computes exactly the abstract-specification operation under the abstraction
function `abs*`.
-/
open Aeneas Aeneas.Std Result

namespace Synthyrion.Refine.Caps
open Synthyrion.Spec

/-- Abstraction of the Rust rights word. -/
def absRights (r : synthyrion_caps.Rights) : Spec.Rights := r.bits.bv

def absKind : synthyrion_caps.ObjKind → Spec.ObjKind
  | .Memory => .memory
  | .Endpoint => .endpoint
  | .Notification => .notification
  | .Device => .device
  | .Vault => .vault
  | .Task => .task

/-- The inverse map: every spec kind is a Rust kind. -/
def concKind : Spec.ObjKind → synthyrion_caps.ObjKind
  | .memory => .Memory
  | .endpoint => .Endpoint
  | .notification => .Notification
  | .device => .Device
  | .vault => .Vault
  | .task => .Task

/-- `absKind` is a BIJECTION between the 6 Rust kinds and the 6 spec kinds. -/
theorem concKind_absKind (k : synthyrion_caps.ObjKind) : concKind (absKind k) = k := by
  cases k <;> rfl

theorem absKind_concKind (k : Spec.ObjKind) : absKind (concKind k) = k := by
  cases k <;> rfl

theorem absKind_injective : Function.Injective absKind := fun a b h => by
  rw [← concKind_absKind a, ← concKind_absKind b, h]

theorem absKind_surjective : Function.Surjective absKind := fun k => ⟨concKind k, absKind_concKind k⟩

def absCap (c : synthyrion_caps.Cap) : Spec.Cap :=
  ⟨absKind c.kind, c.object.val, absRights c.rights⟩

/-- `Rights::intersection` is bitwise AND and cannot fail. -/
theorem intersection_refines (x y : synthyrion_caps.Rights) :
    ∃ r, synthyrion_caps.Rights.intersection x y = ok r ∧
      absRights r = absRights x &&& absRights y := by
  refine ⟨⟨x.bits &&& y.bits⟩, ?_, ?_⟩
  · simp [synthyrion_caps.Rights.intersection, lift]
  · simp [absRights]

/-- `Rights::contains` decides the spec's `has` and cannot fail. -/
theorem contains_refines (x y : synthyrion_caps.Rights) :
    ∃ b, synthyrion_caps.Rights.contains x y = ok b ∧
      (b = true ↔ (absRights x).has (absRights y)) := by
  refine ⟨decide ((x.bits &&& y.bits) = y.bits), ?_, ?_⟩
  · simp [synthyrion_caps.Rights.contains, lift]
  · simp only [decide_eq_true_eq, Spec.Rights.has, Spec.Rights.sub, absRights]
    rw [U32.eq_equiv_bv_eq, UScalar.bv_and]
    constructor
    · intro h; rw [BitVec.and_comm]; exact h
    · intro h; rw [BitVec.and_comm]; exact h

/-- `Cap::attenuate` is the spec's monotone attenuation and cannot fail. -/
theorem attenuate_refines (c : synthyrion_caps.Cap) (keep : synthyrion_caps.Rights) :
    ∃ c', synthyrion_caps.Cap.attenuate c keep = ok c' ∧
      absCap c' = (absCap c).attenuate (absRights keep) := by
  obtain ⟨r, hr, habs⟩ := intersection_refines c.rights keep
  refine ⟨{ c with rights := r }, ?_, ?_⟩
  · unfold synthyrion_caps.Cap.attenuate; rw [hr]; simp
  · simp [absCap, Spec.Cap.attenuate, habs]

/-- `Cap::allows` is the spec's rights test and cannot fail. -/
theorem allows_refines (c : synthyrion_caps.Cap) (req : synthyrion_caps.Rights) :
    ∃ b, synthyrion_caps.Cap.allows c req = ok b ∧
      (b = true ↔ (absCap c).rights.has (absRights req)) := by
  obtain ⟨b, hb, h⟩ := contains_refines c.rights req
  exact ⟨b, by unfold synthyrion_caps.Cap.allows; exact hb, h⟩

end Synthyrion.Refine.Caps

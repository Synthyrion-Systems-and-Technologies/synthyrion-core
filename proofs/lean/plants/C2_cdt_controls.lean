-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.InvStep
open Synthyrion.Spec
-- CONTROLS: the correct versions of P5, P6, P7 are accepted.
theorem control_grant {s : KState} (h : CapInv s) (src dst : SlotRef) (c : Cap) (m : Rights)
    (hsrc : s.slots src = some c) (hdst : s.slots dst = none) (hown : (s.threads dst.1).isSome) :
    CapInv { s with slots := upd s.slots dst (some { c with rights := c.rights &&& m }),
                    parent := upd s.parent dst (some src) } :=
  capInv_add h src dst c m hsrc hdst hown
theorem control_delete {s : KState} (h : CapInv s) (a : SlotRef) (c : Cap) (hc : s.slots a = some c) :
    CapInv { s with slots := upd s.slots a none,
                    parent := fun x => if x = a then none
                      else if s.parent x = some a then s.parent a else s.parent x } :=
  capInv_delete h a c hc
theorem control_map_wx {s : KState} (h : Inv s) (as : Nat) (asp : AS) (vaddr f : Nat) (r : Rights)
    (cf : Cap) (hasp : s.aspaces as = some asp) (hcf : s.slots (0, 0) = some cf)
    (hsub : r.sub cf.rights) (hwx : ¬ (r.has R_WRITE ∧ r.has R_EXECUTE)) :
    AsInv { s with aspaces := upd s.aspaces as (some (upd asp vaddr (some (f, r)))) } := by
  refine ⟨?_⟩
  intro a asp' v f' r' ha hv
  by_cases haa : a = as
  · subst haa
    simp only [upd, ite_true] at ha
    cases ha
    by_cases hvv : v = vaddr
    · subst hvv
      simp only [upd, ite_true] at hv
      cases hv
      exact ⟨Rights.sub_trans hsub (h.caps.wf _ _ hcf), hwx⟩
    · simp only [upd, hvv, ite_false] at hv
      exact h.asp.wx _ _ _ _ _ hasp hv
  · simp only [upd, haa, ite_false] at ha
    exact h.asp.wx _ _ _ _ _ ha hv

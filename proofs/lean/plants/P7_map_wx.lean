-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.InvStep
open Synthyrion.Spec
-- PLANT: `map` without the W^X premise. The address-space invariant must not survive.
theorem plant_map_wx {s : KState} (h : Inv s) (as : Nat) (asp : AS) (vaddr f : Nat) (r : Rights)
    (cf : Cap) (hasp : s.aspaces as = some asp) (hcf : s.slots (0, 0) = some cf)
    (hsub : r.sub cf.rights) :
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
      refine ⟨Rights.sub_trans hsub (h.caps.wf _ _ hcf), ?_⟩
    · simp only [upd, hvv, ite_false] at hv
      exact h.asp.wx _ _ _ _ _ hasp hv
  · simp only [upd, haa, ite_false] at ha
    exact h.asp.wx _ _ _ _ _ ha hv

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
/-!
# A6, intransitive policies: Rushby-style non-interference with declassification

`InfoFlow.NISys` needs a TRANSITIVE flow relation. Real policies are not: a client may talk to a
filter and the filter to a server while the client may NOT talk to the server directly. Information
then reaches the server only THROUGH the filter (declassification).

`NISysI` has the same unwinding conditions (local respect, step consistency) but no transitivity.
`Src α d` is the set of domains that can influence `d` through the events of `α` (including chains
through intermediaries); `ipurge d α` keeps exactly the events whose domain can reach `d` that way.
`ini` is the intransitive non-interference theorem in its standard (Rushby) form: the final state
of any run of `α` looks the same to `d` as the final state of a run of only `ipurge d α` from the
same start state.
-/
namespace Synthyrion.InfoFlowI
open Classical

structure NISysI where
  S : Type
  E : Type
  D : Type
  step : E → S → S → Prop
  dom : E → D
  flow : D → D → Prop
  eqv : D → S → S → Prop
  flow_refl : ∀ d, flow d d
  eqv_refl : ∀ d s, eqv d s s
  eqv_symm : ∀ d s t, eqv d s t → eqv d t s
  eqv_trans : ∀ d s t u, eqv d s t → eqv d t u → eqv d s u
  local_respect : ∀ e s s' d, step e s s' → ¬ flow (dom e) d → eqv d s s'
  step_consistent : ∀ e s s' t t' d, step e s s' → step e t t' → flow (dom e) d →
    eqv d s t → eqv (dom e) s t → eqv d s' t'

namespace NISysI
variable (X : NISysI)

inductive Run : List X.E → X.S → X.S → Prop
  | nil {s} : Run [] s s
  | cons {e es s s1 s'} : X.step e s s1 → Run es s1 s' → Run (e :: es) s s'

/-- Domains that can influence `d` through the events of the trace (chains of flows included). -/
def Src : List X.E → X.D → X.D → Prop
  | [], d, v => v = d
  | a :: as, d, v => Src as d v ∨ (v = X.dom a ∧ ∃ w, Src as d w ∧ X.flow (X.dom a) w)

/-- Keep an event iff its domain flows into some domain that can still influence `d` afterwards. -/
noncomputable def ipurge (d : X.D) : List X.E → List X.E
  | [] => []
  | a :: as => if ∃ w, X.Src as d w ∧ X.flow (X.dom a) w then a :: ipurge d as else ipurge d as

theorem ini_aux (d : X.D) : ∀ (α : List X.E) (s t s' t' : X.S),
    (∀ v, X.Src α d v → X.eqv v s t) → X.Run α s s' → X.Run (X.ipurge d α) t t' → X.eqv d s' t' := by
  intro α
  induction α with
  | nil =>
    intro s t s' t' hsrc h1 h2
    cases h1
    simp only [ipurge] at h2
    cases h2
    exact hsrc d rfl
  | cons a α ih =>
    intro s t s' t' hsrc h1 h2
    cases h1 with
    | cons hs hr =>
      rename_i s1
      by_cases hk : ∃ w, X.Src α d w ∧ X.flow (X.dom a) w
      · simp only [ipurge, if_pos hk] at h2
        cases h2 with
        | cons ht hr2 =>
          rename_i t1
          refine ih s1 t1 s' t' ?_ hr hr2
          intro v hv
          have hsv : X.eqv v s t := hsrc v (Or.inl hv)
          by_cases hf : X.flow (X.dom a) v
          · have hda : X.eqv (X.dom a) s t := hsrc (X.dom a) (Or.inr ⟨rfl, hk⟩)
            exact X.step_consistent a s s1 t t1 v hs ht hf hsv hda
          · have a1 := X.local_respect a s s1 v hs hf
            have a2 := X.local_respect a t t1 v ht hf
            exact X.eqv_trans _ _ _ _ (X.eqv_symm _ _ _ a1) (X.eqv_trans _ _ _ _ hsv a2)
      · simp only [ipurge, if_neg hk] at h2
        refine ih s1 t s' t' ?_ hr h2
        intro v hv
        have hf : ¬ X.flow (X.dom a) v := fun h => hk ⟨v, hv, h⟩
        exact X.eqv_trans _ _ _ _ (X.eqv_symm _ _ _ (X.local_respect a s s1 v hs hf))
          (hsrc v (Or.inl hv))

/-- **Intransitive non-interference.** -/
theorem ini (d : X.D) (α : List X.E) (s s' t' : X.S) (h1 : X.Run α s s')
    (h2 : X.Run (X.ipurge d α) s t') : X.eqv d s' t' :=
  X.ini_aux d α s s s' t' (fun v _ => X.eqv_refl v s) h1 h2

end NISysI
end Synthyrion.InfoFlowI

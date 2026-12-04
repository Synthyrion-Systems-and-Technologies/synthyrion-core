-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
/-!
# A6: non-interference, the generic unwinding theorem (seL4 infoflow style)

A system with a (transitive) information-flow policy `flow`, a per-domain observation equivalence
`eqv d` and a (possibly non-deterministic) transition relation `step`. The three unwinding
conditions are the classical ones (Goguen-Meseguer / Rushby, as used by seL4's `infoflow`):

* `local_respect`: an event of domain `a` does not change what a domain `d` that `a` cannot flow to
  observes;
* `step_consistent`: if `a` may flow to `d`, two states that `d` and `a` cannot tell apart stay
  indistinguishable to `d` after the same event.

`ni` is the resulting trace theorem: two runs whose event sequences agree after purging everything
that cannot influence `d`, started in states `d`-indistinguishable on all domains that may flow to `d`,
end `d`-indistinguishable.
-/
namespace Synthyrion.InfoFlow
open Classical

structure NISys where
  S : Type
  E : Type
  D : Type
  step : E → S → S → Prop
  dom : E → D
  flow : D → D → Prop
  eqv : D → S → S → Prop
  flow_refl : ∀ d, flow d d
  flow_trans : ∀ a b c, flow a b → flow b c → flow a c
  eqv_refl : ∀ d s, eqv d s s
  eqv_symm : ∀ d s t, eqv d s t → eqv d t s
  eqv_trans : ∀ d s t u, eqv d s t → eqv d t u → eqv d s u
  local_respect : ∀ e s s' d, step e s s' → ¬ flow (dom e) d → eqv d s s'
  step_consistent : ∀ e s s' t t' d, step e s s' → step e t t' → flow (dom e) d →
    eqv d s t → eqv (dom e) s t → eqv d s' t'

namespace NISys
variable (X : NISys)

inductive Run : List X.E → X.S → X.S → Prop
  | nil {s} : Run [] s s
  | cons {e es s s1 s'} : X.step e s s1 → Run es s1 s' → Run (e :: es) s s'

/-- Drop every event whose domain cannot flow to `d`. -/
noncomputable def purge (d : X.D) : List X.E → List X.E
  | [] => []
  | e :: es => if X.flow (X.dom e) d then e :: purge d es else purge d es

theorem run_irrelevant {u : X.D} {α : List X.E} {s s' : X.S} (h : X.Run α s s')
    (hα : ∀ e ∈ α, ¬ X.flow (X.dom e) u) : X.eqv u s s' := by
  induction h with
  | nil => exact X.eqv_refl _ _
  | cons hs _ ih =>
    exact X.eqv_trans _ _ _ _ (X.local_respect _ _ _ _ hs (hα _ (by simp)))
      (ih (fun e he => hα e (by simp [he])))

theorem run_append {α β : List X.E} {s s' : X.S} (h : X.Run (α ++ β) s s') :
    ∃ m, X.Run α s m ∧ X.Run β m s' := by
  induction α generalizing s with
  | nil => exact ⟨s, Run.nil, h⟩
  | cons e α ih =>
    cases h with
    | cons hs hr =>
      obtain ⟨m, h1, h2⟩ := ih hr
      exact ⟨m, Run.cons hs h1, h2⟩

theorem purge_cons_eq {d : X.D} {e : X.E} {r : List X.E} :
    ∀ {β : List X.E}, X.purge d β = e :: r →
      ∃ β0 β1, β = β0 ++ e :: β1 ∧ (∀ x ∈ β0, ¬ X.flow (X.dom x) d) ∧
        X.purge d β1 = r ∧ X.flow (X.dom e) d
  | [], h => by simp [purge] at h
  | x :: xs, h => by
    by_cases hx : X.flow (X.dom x) d
    · simp only [purge, hx, if_true] at h
      cases h
      exact ⟨[], xs, rfl, by simp, rfl, hx⟩
    · simp only [purge, hx, if_false] at h
      obtain ⟨b0, b1, hb, h0, h1, h2⟩ := purge_cons_eq h
      refine ⟨x :: b0, b1, by simp [hb], ?_, h1, h2⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h0 y hy

theorem purge_nil_eq {d : X.D} : ∀ {β : List X.E}, X.purge d β = [] → ∀ x ∈ β, ¬ X.flow (X.dom x) d
  | [], _ => by simp
  | x :: xs, h => by
    by_cases hx : X.flow (X.dom x) d
    · simp [purge, hx] at h
    · simp only [purge, hx, if_false] at h
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact purge_nil_eq h y hy

/-- The non-interference theorem. -/
theorem ni (d : X.D) : ∀ (α β : List X.E) (s t s' t' : X.S), X.Run α s s' → X.Run β t t' →
    X.purge d α = X.purge d β → (∀ u, X.flow u d → X.eqv u s t) → X.eqv d s' t' := by
  intro α
  induction α with
  | nil =>
    intro β s t s' t' hα hβ hp hst
    cases hα
    have h1 : ∀ x ∈ β, ¬ X.flow (X.dom x) d := X.purge_nil_eq (by simpa [purge] using hp.symm)
    exact X.eqv_trans _ _ _ _ (hst d (X.flow_refl d)) (X.run_irrelevant hβ h1)
  | cons e α ih =>
    intro β s t s' t' hα hβ hp hst
    cases hα with
    | cons hs hr =>
      rename_i s1
      by_cases hf : X.flow (X.dom e) d
      · have hp' : X.purge d β = e :: X.purge d α := by simpa [purge, hf] using hp.symm
        obtain ⟨β0, β1, hb, h0, h1, h2⟩ := X.purge_cons_eq hp'
        subst hb
        obtain ⟨m, hm0, hm1⟩ := X.run_append hβ
        cases hm1 with
        | cons ht hr1 =>
          rename_i t1
          have hirr : ∀ u, X.flow u d → X.eqv u t m := by
            intro u hu
            exact X.run_irrelevant hm0 (fun x hx hxu => h0 x hx (X.flow_trans _ _ _ hxu hu))
          have hsm : ∀ u, X.flow u d → X.eqv u s m := fun u hu =>
            X.eqv_trans _ _ _ _ (hst u hu) (hirr u hu)
          refine ih β1 s1 t1 s' t' hr hr1 h1.symm ?_
          intro u hu
          by_cases hfu : X.flow (X.dom e) u
          · exact X.step_consistent e s s1 m t1 u hs ht hfu (hsm u hu)
              (hsm (X.dom e) h2)
          · have a1 := X.local_respect e s s1 u hs hfu
            have a2 := X.local_respect e m t1 u ht hfu
            exact X.eqv_trans _ _ _ _ (X.eqv_symm _ _ _ a1)
              (X.eqv_trans _ _ _ _ (hsm u hu) a2)
      · have hp' : X.purge d α = X.purge d β := by simpa [purge, hf] using hp
        refine ih β s1 t s' t' hr hβ hp' ?_
        intro u hu
        have hfu : ¬ X.flow (X.dom e) u := fun h => hf (X.flow_trans _ _ _ h hu)
        exact X.eqv_trans _ _ _ _ (X.eqv_symm _ _ _ (X.local_respect e s s1 u hs hfu)) (hst u hu)

end NISys
end Synthyrion.InfoFlow

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Step
import Synthyrion.Spec.Rights
/-!
# Capability invariants and their preservation (A1 invariants)

`CapInv` is the well-formedness of the CNode slots and the capability derivation tree:
* every CDT edge joins two live slots; a child is an attenuation of its parent (same kind, object,
  rights a subset) -- the seL4 `valid_mdb` shape;
* the CDT is acyclic (there is a rank strictly decreasing toward the root);
* every capability names an existing object and carries only declared rights;
* every slot belongs to an existing thread.
-/
namespace Synthyrion.Spec
open Classical

structure CapInv (s : KState) : Prop where
  edge_live : ∀ x p, s.parent x = some p → (s.slots x).isSome ∧ (s.slots p).isSome
  mono : ∀ x p c pc, s.parent x = some p → s.slots x = some c → s.slots p = some pc →
    c.kind = pc.kind ∧ c.obj = pc.obj ∧ c.rights.sub pc.rights
  acyclic : ∃ d : SlotRef → Nat, ∀ x p, s.parent x = some p → d p < d x
  valid : ∀ x c, s.slots x = some c → s.objExists c.kind c.obj
  wf : ∀ x c, s.slots x = some c → c.rights.sub R_ALL
  owner : ∀ t i c, s.slots (t, i) = some c → (s.threads t).isSome

theorem KState.setThread_isSome (s : KState) (x : Nat) (f : Thread → Thread) (y : Nat) :
    ((s.setThread x f).threads y).isSome = (s.threads y).isSome := by
  unfold KState.setThread; simp only []; split <;> simp_all

/-- A step that leaves slots and the CDT alone and never destroys an object keeps `CapInv`. -/
theorem capInv_frame {s s' : KState} (h : CapInv s) (hs : s'.slots = s.slots)
    (hp : s'.parent = s.parent) (ho : ∀ k o, s.objExists k o → s'.objExists k o)
    (ht : ∀ t, (s.threads t).isSome → (s'.threads t).isSome) : CapInv s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, hp]; exact h.edge_live
  · rw [hs, hp]; exact h.mono
  · rw [hp]; exact h.acyclic
  · intro x c hx; rw [hs] at hx; exact ho _ _ (h.valid x c hx)
  · rw [hs]; exact h.wf
  · intro t i c hx; rw [hs] at hx; exact ht _ (h.owner t i c hx)

/-- Add one attenuated child slot below `src`. Used by `mint` and `grant`. -/
theorem capInv_add {s : KState} (h : CapInv s) (src dst : SlotRef) (c : Cap) (mask : Rights)
    (hsrc : s.slots src = some c) (hdst : s.slots dst = none) (hown : (s.threads dst.1).isSome) :
    CapInv { s with slots := upd s.slots dst (some (c.attenuate mask)),
                    parent := upd s.parent dst (some src) } := by
  have hne : src ≠ dst := by
    intro e; subst e; rw [hdst] at hsrc; cases hsrc
  -- no CDT edge points at an empty slot
  have hnoedge : ∀ x, s.parent x ≠ some dst := by
    intro x hx
    have := (h.edge_live x dst hx).2
    rw [hdst] at this; simp at this
  obtain ⟨d, hd⟩ := h.acyclic
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x p hx
    by_cases hxd : x = dst
    · subst hxd
      simp only [upd, ite_true] at hx
      cases hx
      refine ⟨by simp [upd], ?_⟩
      simp [upd, hne]
      rw [hsrc]; rfl
    · simp only [upd, hxd, ite_false] at hx
      have hl := h.edge_live x p hx
      refine ⟨by simp [upd, hxd, hl.1], ?_⟩
      by_cases hpd : p = dst
      · subst hpd; simp [upd]
      · simp [upd, hpd, hl.2]
  · intro x p c' pc hx hc hpc
    by_cases hxd : x = dst
    · subst hxd
      simp only [upd, ite_true] at hx hc
      cases hx
      have hpc' : s.slots src = some pc := by
        simpa [upd, hne] using hpc
      rw [hsrc] at hpc'; cases hpc'
      cases hc
      exact ⟨rfl, rfl, Rights.and_sub _ _⟩
    · simp only [upd, hxd, ite_false] at hx hc
      have hpd : p ≠ dst := fun e => hnoedge x (e ▸ hx)
      simp only [upd, hpd, ite_false] at hpc
      exact h.mono x p c' pc hx hc hpc
  · refine ⟨fun x => if x = dst then d src + 1 else d x, ?_⟩
    intro x p hx
    by_cases hxd : x = dst
    · subst hxd
      simp only [upd, ite_true] at hx
      cases hx
      simp [hne]
    · simp only [upd, hxd, ite_false] at hx
      have hpd : p ≠ dst := fun e => hnoedge x (e ▸ hx)
      simp [hxd, hpd]
      exact hd x p hx
  · intro x c' hx
    by_cases hxd : x = dst
    · subst hxd
      simp only [upd, ite_true] at hx
      cases hx
      exact h.valid src c hsrc
    · simp only [upd, hxd, ite_false] at hx
      exact h.valid x c' hx
  · intro x c' hx
    by_cases hxd : x = dst
    · subst hxd
      simp only [upd, ite_true] at hx
      cases hx
      exact Rights.and_sub_all (h.wf src c hsrc) mask
    · simp only [upd, hxd, ite_false] at hx
      exact h.wf x c' hx
  · intro t i c' hx
    by_cases hxd : (t, i) = dst
    · subst hxd; exact hown
    · simp only [upd, hxd, ite_false] at hx
      exact h.owner t i c' hx

theorem capInv_delete {s : KState} (h : CapInv s) (a : SlotRef) (c : Cap)
    (hc : s.slots a = some c) :
    CapInv { s with slots := upd s.slots a none,
                    parent := fun x => if x = a then none
                      else if s.parent x = some a then s.parent a else s.parent x } := by
  obtain ⟨d, hd⟩ := h.acyclic
  -- the parent of a, if any, is strictly lower than a
  refine ⟨?_, ?_, ⟨d, ?_⟩, ?_, ?_, ?_⟩
  · intro x p hx
    by_cases hxa : x = a
    · simp [hxa] at hx
    · by_cases hpa : s.parent x = some a
      · simp only [hxa, hpa, ite_false, ite_true] at hx
        have h1 := (h.edge_live x a hpa).1
        have h2 := (h.edge_live a p hx).2
        have hpne : p ≠ a := by
          intro e; have := hd a p hx; rw [e] at this; omega
        refine ⟨by simp [upd, hxa, h1], by simp [upd, hpne, h2]⟩
      · simp only [hxa, hpa, ite_false] at hx
        have hl := h.edge_live x p hx
        have hpne : p ≠ a := by intro e; subst e; exact hpa hx
        refine ⟨by simp [upd, hxa, hl.1], by simp [upd, hpne, hl.2]⟩
  · intro x p c' pc hx hc' hpc
    by_cases hxa : x = a
    · simp [hxa] at hx
    · by_cases hpa : s.parent x = some a
      · simp only [hxa, hpa, ite_false, ite_true] at hx
        have hpne : p ≠ a := by
          intro e; have := hd a p hx; rw [e] at this; omega
        simp only [upd, hxa, ite_false] at hc'
        simp only [upd, hpne, ite_false] at hpc
        have m1 := h.mono x a c' c hpa hc' hc
        have m2 := h.mono a p c pc hx hc hpc
        exact ⟨m1.1.trans m2.1, m1.2.1.trans m2.2.1, Rights.sub_trans m1.2.2 m2.2.2⟩
      · simp only [hxa, hpa, ite_false] at hx
        have hpne : p ≠ a := by intro e; subst e; exact hpa hx
        simp only [upd, hxa, ite_false] at hc'
        simp only [upd, hpne, ite_false] at hpc
        exact h.mono x p c' pc hx hc' hpc
  · intro x p hx
    by_cases hxa : x = a
    · simp [hxa] at hx
    · by_cases hpa : s.parent x = some a
      · simp only [hxa, hpa, ite_false, ite_true] at hx
        have h1 := hd x a hpa
        have h2 := hd a p hx
        omega
      · simp only [hxa, hpa, ite_false] at hx
        exact hd x p hx
  · intro x c' hx
    by_cases hxa : x = a
    · simp [upd, hxa] at hx
    · simp only [upd, hxa, ite_false] at hx; exact h.valid x c' hx
  · intro x c' hx
    by_cases hxa : x = a
    · simp [upd, hxa] at hx
    · simp only [upd, hxa, ite_false] at hx; exact h.wf x c' hx
  · intro t i c' hx
    by_cases hxa : (t, i) = a
    · simp [upd, hxa] at hx
    · simp only [upd, hxa, ite_false] at hx; exact h.owner t i c' hx

theorem capInv_revoke {s : KState} (h : CapInv s) (a : SlotRef) :
    CapInv { s with slots := fun x => if Desc s.parent x a then none else s.slots x,
                    parent := fun x => if Desc s.parent x a then none else s.parent x } := by
  obtain ⟨d, hd⟩ := h.acyclic
  refine ⟨?_, ?_, ⟨d, ?_⟩, ?_, ?_, ?_⟩
  · intro x p hx
    by_cases hD : Desc s.parent x a
    · simp [hD] at hx
    · simp only [hD, ite_false] at hx
      have hl := h.edge_live x p hx
      have hDp : ¬ Desc s.parent p a := fun hp => hD (Desc.trans hx hp)
      simp [hD, hDp, hl.1, hl.2]
  · intro x p c' pc hx hc' hpc
    by_cases hD : Desc s.parent x a
    · simp [hD] at hx
    · simp only [hD, ite_false] at hx hc'
      by_cases hDp : Desc s.parent p a
      · simp [hDp] at hpc
      · simp only [hDp, ite_false] at hpc
        exact h.mono x p c' pc hx hc' hpc
  · intro x p hx
    by_cases hD : Desc s.parent x a
    · simp [hD] at hx
    · simp only [hD, ite_false] at hx; exact hd x p hx
  · intro x c' hx
    by_cases hD : Desc s.parent x a
    · simp [hD] at hx
    · simp only [hD, ite_false] at hx; exact h.valid x c' hx
  · intro x c' hx
    by_cases hD : Desc s.parent x a
    · simp [hD] at hx
    · simp only [hD, ite_false] at hx; exact h.wf x c' hx
  · intro t i c' hx
    by_cases hD : Desc s.parent (t, i) a
    · simp [hD] at hx
    · simp only [hD, ite_false] at hx; exact h.owner t i c' hx

end Synthyrion.Spec

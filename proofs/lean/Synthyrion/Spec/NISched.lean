-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIComb4
/-!
# A6 over the kernel `Step`: the domain scheduler joins the combined system

Finding that motivated a spec change: the original `schedule` chose the best ready thread of ALL
threads, so which thread runs depended on the ready set and priorities of every other partition, a
timing channel no policy can remove. The spec now has a static domain schedule (`curDom`,
`domNext`, event `domTick`) and `schedule` / `idle` only look at the threads of the running domain,
as in seL4's domain scheduler and in PROOF-ISABELLE's model.

Here the events `sched d u` (the scheduler picks thread `u` of domain `d`), `idle d` (nothing ready
in `d`) and `domTick` (the static switch, run by the kernel domain) are added to `NIComb`.

Policy additions (`CompliantD`): a thread's scheduling domain is its policy domain (`DomOK`), and
the running thread belongs to the running domain (`CurDomOK`).
-/
namespace Synthyrion.NISched
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.NIFault Synthyrion.NIComb Classical

def DomOK (cfg : Cfg) (s : KState) : Prop :=
  ∀ t th, s.threads t = some th → th.dom = cfg.domT t

def CurDomOK (s : KState) : Prop :=
  ∀ c th, s.cur = some c → s.threads c = some th → th.dom = s.curDom

def CompliantD (cfg : Cfg) (s : KState) : Prop :=
  CompliantC cfg s ∧ DomOK cfg s ∧ CurDomOK s

/-! ### Facts about `preempt` -/

theorem preempt_fields (s : KState) :
    s.preempt.ipc = s.ipc ∧ s.preempt.slots = s.slots ∧ s.preempt.irqBind = s.irqBind ∧
    s.preempt.curDom = s.curDom ∧ s.preempt.cur = none := by
  unfold KState.preempt
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rename_i h; exact ⟨rfl, rfl, rfl, rfl, h⟩

theorem preempt_thr_ne (s : KState) (x : Nat) (h : ∀ c, s.cur = some c → x ≠ c) :
    s.preempt.threads x = s.threads x := by
  unfold KState.preempt
  split
  · rename_i c hc; exact setThread_ne _ (h c hc)
  · rfl

theorem preempt_thr_dom (s : KState) (x : Nat) (th' : Thread) (h : s.preempt.threads x = some th') :
    ∃ th, s.threads x = some th ∧ th'.dom = th.dom := by
  unfold KState.preempt at h
  split at h
  · rename_i c hc
    by_cases e : x = c
    · subst e
      rw [KState.setThread] at h
      simp only [if_true] at h
      cases hs : s.threads x with
      | none => rw [hs] at h; simp at h
      | some th0 => rw [hs] at h; simp at h; subst h; exact ⟨th0, rfl, rfl⟩
    · rw [setThread_ne _ e] at h; exact ⟨th', h, rfl⟩
  · exact ⟨th', h, rfl⟩

/-- `preempt` maps equal slots of equal states to equal slots, when both states run the same thread. -/
theorem preempt_eq (s t : KState) (hcur : s.cur = t.cur)
    (hc : ∀ c, s.cur = some c → s.threads c = t.threads c) (x : Nat)
    (hx : s.threads x = t.threads x) : s.preempt.threads x = t.preempt.threads x := by
  unfold KState.preempt
  rw [← hcur]
  cases hs : s.cur with
  | none => exact hx
  | some c =>
    simp only []
    by_cases e : x = c
    · subst e; exact setThread_threads_eq s t x _ (hc x hs)
    · rw [setThread_ne _ e, setThread_ne _ e]; exact hx

/-- `preempt` keeps the part of the threads two states agree on, even when they run different threads,
as long as a running thread visible to `u` is the same in both (this is what `curView` equality gives). -/
theorem preempt_vis (cfg : Cfg) (u : Nat) (s t : KState) (hv : curView cfg u s = curView cfg u t)
    (h1 : ∀ x, cfg.fl (cfg.domT x) u → s.threads x = t.threads x) (x : Nat)
    (hx : cfg.fl (cfg.domT x) u) : s.preempt.threads x = t.preempt.threads x := by
  have hs' : ∀ c, s.cur = some c → cfg.fl (cfg.domT c) u → t.cur = some c := by
    intro c hc hvis
    have h2 := congrArg (fun p => p.2.2) hv
    simp only [curView, hc, hvis, if_true] at h2
    cases ht : t.cur with
    | none => rw [ht] at h2; simp at h2
    | some c' =>
      rw [ht] at h2
      by_cases hv' : cfg.fl (cfg.domT c') u
      · simp [hv'] at h2; rw [h2]
      · simp [hv'] at h2
  have ht' : ∀ c, t.cur = some c → cfg.fl (cfg.domT c) u → s.cur = some c := by
    intro c hc hvis
    have h2 := congrArg (fun p => p.2.2) hv
    simp only [curView, hc, hvis, if_true] at h2
    cases hs : s.cur with
    | none => rw [hs] at h2; simp at h2
    | some c' =>
      rw [hs] at h2
      by_cases hv' : cfg.fl (cfg.domT c') u
      · simp [hv'] at h2; rw [h2]
      · simp [hv'] at h2
  unfold KState.preempt
  cases hs : s.cur with
  | none =>
    cases ht : t.cur with
    | none => exact h1 x hx
    | some c' =>
      simp only []
      by_cases e : x = c'
      · subst e; exact absurd (ht' x ht hx) (by rw [hs]; simp)
      · rw [setThread_ne _ e]; exact h1 x hx
  | some c =>
    cases ht : t.cur with
    | none =>
      simp only []
      by_cases e : x = c
      · subst e; exact absurd (hs' x hs hx) (by rw [ht]; simp)
      · rw [setThread_ne _ e]; exact h1 x hx
    | some c' =>
      simp only []
      by_cases e : x = c
      · subst e
        have := hs' x hs hx
        rw [ht] at this
        have hcc : c' = x := (Option.some.inj this)
        subst hcc
        exact setThread_threads_eq s t _ _ (h1 _ hx)
      · by_cases e' : x = c'
        · subst e'
          have := ht' x ht hx
          rw [hs] at this
          exact absurd (Option.some.inj this).symm e
        · rw [setThread_ne _ e, setThread_ne _ e']; exact h1 x hx

end Synthyrion.NISched

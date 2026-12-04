-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIX2
/-!
# Intransitive A6 over the kernel `Step`, part 3: local respect and step consistency
-/
namespace Synthyrion.NIX
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Classical

/-- An affected domain is always one the acting domain may flow to (this is what the policy buys). -/
theorem affX_fl (cfg : CfgX) (e : EvX) (s s' : KState) (u : Nat) (h : nstepX cfg e s s')
    (hA : AffX cfg e s u) : cfg.fl (domX cfg e) u := by
  obtain ⟨hI, hC, hs, hx⟩ := h
  cases e with
  | domTick => exact cfg.kflow u
  | fault t f => simp only [AffX, domX] at hA ⊢; rw [hA]; exact cfg.refl u
  | wait t a => simp only [AffX, domX] at hA ⊢; rw [hA]; exact cfg.refl u
  | sched d u0 => simp only [AffX, domX] at hA ⊢; rw [← hA]; exact cfg.refl d
  | idle d => simp only [AffX, domX] at hA ⊢; rw [← hA]; exact cfg.refl d
  | reply t k =>
    simp only [EvX.toE] at hs
    simp only [AffX, domX] at hA ⊢
    obtain ⟨c', hc', hd⟩ := hA
    cases hs with
    | @faultReply _ _ _ c tt fl hcur hsl hk hw htt hf =>
      rw [hsl] at hc'
      have := Option.some.inj hc'
      subst this
      rw [← hd]; exact hC.2.1 t k c hsl hk
  | irq n =>
    simp only [EvX.toE] at hs
    simp only [AffX, domX] at hA ⊢
    obtain ⟨b', hb', hd⟩ := hA
    cases hs with
    | @irq _ _ b hb =>
      rw [hb] at hb'
      have := Option.some.inj hb'
      subst this
      rw [← hd]; exact hC.2.2.1 n b hb
  | signal t a =>
    simp only [EvX.toE] at hs
    simp only [AffX, domX] at hA ⊢
    obtain ⟨c', hc', hd⟩ := hA
    cases hs with
    | @signal _ _ _ c hcur hsl hk hw =>
      rw [hsl] at hc'
      have := Option.some.inj hc'
      subst this
      rw [← hd]; exact (hC.1 t a c hsl hk).1 hw

theorem lrX (cfg : CfgX) (e : EvX) (s s' : KState) (u : Nat) (h : nstepX cfg e s s')
    (hn : ¬ cfg.fl (domX cfg e) u) : eqvO cfg u s s' := by
  by_cases he : e = .domTick
  · subst he; exact absurd (cfg.kflow u) hn
  · exact lrX_core cfg e he s s' u h (fun hA => hn (affX_fl cfg e s s' u h hA))

/-- The slots and IRQ bindings an event consults are the acting domain's own, hence equal in both runs,
so whether a domain is affected does not depend on which of the two runs we look at. -/
theorem aff_iff (cfg : CfgX) (e : EvX) (s t : KState) (u : Nat) (h2 : eqvO cfg (domX cfg e) s t) :
    AffX cfg e s u ↔ AffX cfg e t u := by
  cases e with
  | signal t0 a =>
    simp only [AffX, domX] at h2 ⊢
    have := h2.2.2.2.1 (t0, a) rfl
    rw [this]
  | wait t0 a => exact Iff.rfl
  | fault t0 f => exact Iff.rfl
  | reply t0 k =>
    simp only [AffX, domX] at h2 ⊢
    have := h2.2.2.2.1 (t0, k) rfl
    rw [this]
  | irq n =>
    simp only [AffX, domX] at h2 ⊢
    have := h2.2.2.2.2 n rfl
    rw [this]
  | sched d u0 => exact Iff.rfl
  | idle d => exact Iff.rfl
  | domTick => exact Iff.rfl

theorem curViewO_none_sc (cfg : CfgX) (u : Nat) {s s' t t' : KState}
    (h : curViewO cfg u s = curViewO cfg u t) (hs : s'.cur = none) (ht : t'.cur = none)
    (hds : s'.curDom = s.curDom) (hdt : t'.curDom = t.curDom) (hns : s'.domNext = s.domNext)
    (hnt : t'.domNext = t.domNext) : curViewO cfg u s' = curViewO cfg u t' := by
  have hd : s.curDom = t.curDom := by simpa [curViewO] using congrArg Prod.fst h
  have hn : s.domNext = t.domNext := by simpa [curViewO] using congrArg (fun p => p.2.1) h
  simp [curViewO, hs, ht, hds, hdt, hns, hnt, hd, hn]

theorem ipc_upd_scO (cfg : CfgX) (s t : KState) (e : Nat) (vs vt : Option Ipc) (u : Nat)
    (h : ∀ n, cfg.domN n = u → s.ipc n = t.ipc n) (hv : cfg.domN e = u → vs = vt) :
    ∀ n, cfg.domN n = u → upd s.ipc e vs n = upd t.ipc e vt n := by
  intro n hn
  by_cases e' : n = e
  · subst e'; simp [upd]; exact hv hn
  · rw [upd_other _ _ _ _ e', upd_other _ _ _ _ e']; exact h n hn

theorem cur_eq_of_viewX (cfg : CfgX) (d : Nat) (s t : KState) (hIs : Inv s) (hIt : Inv t)
    (hCs : CompX cfg s) (hCt : CompX cfg t) (hds : s.curDom = d) (hdt : t.curDom = d)
    (hv : curViewO cfg d s = curViewO cfg d t) : s.cur = t.cur := by
  have h2 := congrArg (fun p => p.2.2) hv
  cases hs : s.cur with
  | none =>
    cases ht : t.cur with
    | none => rfl
    | some c' =>
      have hd' := cur_dom_eqX cfg t hIt hCt c' ht
      rw [hdt] at hd'
      simp only [curViewO, hs, ht, hd', if_true] at h2
      simp at h2
  | some c =>
    have hd := cur_dom_eqX cfg s hIs hCs c hs
    rw [hds] at hd
    cases ht : t.cur with
    | none =>
      simp only [curViewO, hs, ht, hd, if_true] at h2
      simp at h2
    | some c' =>
      have hd' := cur_dom_eqX cfg t hIt hCt c' ht
      rw [hdt] at hd'
      simp only [curViewO, hs, ht, hd, hd', if_true] at h2
      rw [Option.some.inj h2]

theorem preempt_visO (cfg : CfgX) (u : Nat) (s t : KState) (hv : curViewO cfg u s = curViewO cfg u t)
    (h1 : ∀ x, cfg.domT x = u → s.threads x = t.threads x) (x : Nat) (hx : cfg.domT x = u) :
    s.preempt.threads x = t.preempt.threads x := by
  have hs' : ∀ c, s.cur = some c → cfg.domT c = u → t.cur = some c := by
    intro c hc hvis
    have h2 := congrArg (fun p => p.2.2) hv
    simp only [curViewO, hc, hvis, if_true] at h2
    cases ht : t.cur with
    | none => rw [ht] at h2; simp at h2
    | some c' =>
      rw [ht] at h2
      by_cases hv' : cfg.domT c' = u
      · simp [hv'] at h2; rw [h2]
      · simp [hv'] at h2
  have ht' : ∀ c, t.cur = some c → cfg.domT c = u → s.cur = some c := by
    intro c hc hvis
    have h2 := congrArg (fun p => p.2.2) hv
    simp only [curViewO, hc, hvis, if_true] at h2
    cases hs : s.cur with
    | none => rw [hs] at h2; simp at h2
    | some c' =>
      rw [hs] at h2
      by_cases hv' : cfg.domT c' = u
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

end Synthyrion.NIX

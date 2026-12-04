-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIX4
/-!
# Intransitive A6 over the kernel `Step`, part 5: the policy is preserved by every event
-/
namespace Synthyrion.NIX
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Classical

/-- Threads blocked on a notification live in the notification's domain. -/
def Bn (cfg : CfgX) (s : KState) : Prop :=
  ∀ r th e, s.threads r = some th → th.st = .blockedNtfn e → cfg.domT r = cfg.domN e

theorem bn_cast (cfg : CfgX) {s2 s' : KState} (h : Bn cfg s2) (e : s'.threads = s2.threads) :
    Bn cfg s' := fun r th e' hr hb => h r th e' (by rw [← e]; exact hr) hb

theorem bn_set (cfg : CfgX) (s : KState) (h : Bn cfg s) (x : Nat) (g : Thread → Thread)
    (hg : ∀ th e, (g th).st = .blockedNtfn e → th.st = .blockedNtfn e) : Bn cfg (s.setThread x g) := by
  intro r th e hr hb
  by_cases hx : r = x
  · subst hx
    rw [KState.setThread] at hr
    simp only [if_true] at hr
    cases hs : s.threads r with
    | none => rw [hs] at hr; simp at hr
    | some th0 =>
      rw [hs] at hr
      simp at hr
      subst hr
      exact h r th0 e hs (hg th0 e hb)
  · rw [setThread_ne _ hx] at hr
    exact h r th e hr hb

theorem bn_block (cfg : CfgX) (s : KState) (h : Bn cfg s) (x : Nat) (g : Thread → Thread) (e0 : Nat)
    (hg : ∀ th e, (g th).st = .blockedNtfn e → th.st = .blockedNtfn e ∨ e = e0)
    (hlink : cfg.domT x = cfg.domN e0) : Bn cfg (s.setThread x g) := by
  intro r th e hr hb
  by_cases hx : r = x
  · subst hx
    rw [KState.setThread] at hr
    simp only [if_true] at hr
    cases hs : s.threads r with
    | none => rw [hs] at hr; simp at hr
    | some th0 =>
      rw [hs] at hr
      simp at hr
      subst hr
      rcases hg th0 e hb with hb0 | he
      · exact h r th0 e hs hb0
      · subst he; exact hlink
  · rw [setThread_ne _ hx] at hr
    exact h r th e hr hb

theorem bn_doSignal (cfg : CfgX) (s : KState) (h : Bn cfg s) (n : Nat) : Bn cfg (s.doSignal n) := by
  unfold KState.doSignal
  cases hq : s.ipc n with
  | none => simp only [hq]; exact h
  | some o =>
    cases o with
    | ep q => simp only [hq]; exact h
    | ntfn w ws =>
      cases ws with
      | nil => simp only [hq]; exact h
      | cons r rs =>
        simp only [hq]
        exact bn_set cfg s h r _ (fun th e hb => by simp at hb)

theorem bn_preempt (cfg : CfgX) (s : KState) (h : Bn cfg s) : Bn cfg s.preempt := by
  unfold KState.preempt
  split
  · exact bn_cast cfg (bn_set cfg s h _ _ (fun th e hb => by simp at hb)) rfl
  · exact h

theorem compX_of (cfg : CfgX) {s s' : KState} (hC : CompX cfg s)
    (hf : s'.slots = s.slots ∧ s'.irqBind = s.irqBind) (hbn : Bn cfg s') (hdst : DomSt s s')
    (hcur : s'.cur = none ∨ (s'.cur = s.cur ∧ s'.curDom = s.curDom)) : CompX cfg s' := by
  refine ⟨fun t i c hc hk => ?_, fun t i c hc hk => ?_, fun n b hb => ?_, hbn,
    fun r th h => ?_, ?_⟩
  · rw [hf.1] at hc; exact hC.1 t i c hc hk
  · rw [hf.1] at hc; exact hC.2.1 t i c hc hk
  · rw [hf.2] at hb; exact hC.2.2.1 n b hb
  · obtain ⟨th0, hh, hd⟩ := hdst r th h; exact hd.trans (hC.2.2.2.2.1 r th0 hh)
  · intro c th' hcur' hth'
    rcases hcur with h0 | ⟨hc, hdm⟩
    · rw [h0] at hcur'; cases hcur'
    · obtain ⟨th, hh, hd⟩ := hdst c th' hth'
      rw [hc] at hcur'
      rw [hdm, hd]
      exact hC.2.2.2.2.2 c th hcur' hh

theorem nstepX_good (cfg : CfgX) (e : EvX) (s s' : KState) (h : nstepX cfg e s s') :
    Inv s' ∧ CompX cfg s' := by
  obtain ⟨hI, hC, hs, hx⟩ := h
  refine ⟨inv_step hs hI, ?_⟩
  have hB : Bn cfg s := hC.2.2.2.1
  cases e with
  | signal t a =>
    simp only [EvX.toE] at hs
    cases hs with
    | @signal _ _ _ c hcur hsl hk hw =>
      have hf := doSignal_frame s c.obj
      exact compX_of cfg hC ⟨hf.1, hf.2.2.2.2⟩ (bn_doSignal cfg s hB _) (domst_doSignal s _)
        (Or.inr (doSignal_cur s _))
  | irq n =>
    simp only [EvX.toE] at hs
    cases hs with
    | @irq _ _ b hb =>
      have hf := doSignal_frame s b
      exact compX_of cfg hC ⟨hf.1, hf.2.2.2.2⟩ (bn_doSignal cfg s hB _) (domst_doSignal s _)
        (Or.inr (doSignal_cur s _))
  | fault t f =>
    simp only [EvX.toE] at hs
    cases hs with
    | fault hcur =>
      exact compX_of cfg hC ⟨rfl, rfl⟩ (bn_set cfg s hB _ _ (fun th e' hb => by simp at hb))
        (domst_cast (domst_set s t _ (by intros; rfl)) rfl) (Or.inl rfl)
  | reply t k =>
    simp only [EvX.toE] at hs
    cases hs with
    | faultReply hcur hsl hk hw htt hf =>
      exact compX_of cfg hC ⟨rfl, rfl⟩ (bn_set cfg s hB _ _ (fun th e' hb => by simp at hb))
        (domst_cast (domst_set s _ _ (by intros; rfl)) rfl) (Or.inr ⟨rfl, rfl⟩)
  | wait t a =>
    simp only [EvX.toE] at hs
    cases hs with
    | @waitLatched _ _ _ c w hcur hsl hk hrd hq hw =>
      exact compX_of cfg hC ⟨rfl, rfl⟩ (bn_set cfg s hB _ _ (fun th e' hb => hb))
        (domst_cast (domst_set s t _ (by intros; rfl)) rfl) (Or.inr ⟨rfl, rfl⟩)
    | @waitBlock _ _ _ c ws hcur hsl hk hrd hq hall =>
      have hdn : cfg.domT t = cfg.domN c.obj := (hC.1 t a c hsl hk).2 hrd
      exact compX_of cfg hC ⟨rfl, rfl⟩ (bn_block cfg s hB t _ c.obj (fun th e' hb => by
          right; exact Eq.symm (by simpa using hb)) hdn)
        (domst_cast (domst_set s t _ (by intros; rfl)) rfl) (Or.inl rfl)
  | sched d u =>
    obtain ⟨hd, hcu⟩ := hx
    obtain ⟨tu, htu, hrdy, hdom, hth⟩ := sched_shape hs hcu
    have fs := sched_fields hs
    have hst : DomSt s s' :=
      domst_cast (domst_trans (domst_preempt s) (domst_set _ u runG (by intros; rfl))) hth
    refine ⟨fun t i c hc hk => by rw [fs.2.1] at hc; exact hC.1 t i c hc hk,
      fun t i c hc hk => by rw [fs.2.1] at hc; exact hC.2.1 t i c hc hk,
      fun m b' hb' => by rw [fs.2.2.1] at hb'; exact hC.2.2.1 m b' hb',
      bn_cast cfg (bn_set cfg s.preempt (bn_preempt cfg s hB) u runG (fun th e' hb => by
        simp [runG] at hb)) hth,
      fun r th' h => by
        obtain ⟨th, hh, hd'⟩ := hst r th' h; exact hd'.trans (hC.2.2.2.2.1 r th hh), ?_⟩
    intro c th' hcur hth'
    rw [hcu] at hcur
    have hcu' : c = u := (Option.some.inj hcur).symm
    subst hcu'
    rw [hth] at hth'
    rw [setThread_self runG htu] at hth'
    have := Option.some.inj hth'
    subst this
    show tu.dom = s'.curDom
    rw [fs.2.2.2.1]; exact hdom
  | idle d =>
    obtain ⟨hd, hcu⟩ := hx
    have fs := sched_fields hs
    have hth := idle_shape hs hcu
    exact compX_of cfg hC ⟨fs.2.1, fs.2.2.1⟩ (bn_cast cfg (bn_preempt cfg s hB) hth)
      (domst_cast (domst_preempt s) hth) (Or.inl hcu)
  | domTick =>
    obtain ⟨a, b, c, d, e⟩ := preempt_fields s
    cases hs with
    | domTick =>
      exact compX_of cfg hC ⟨b, c⟩ (bn_cast cfg (bn_preempt cfg s hB) rfl)
        (domst_cast (domst_preempt s) rfl) (Or.inl e)

end Synthyrion.NIX

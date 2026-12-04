-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIX
/-!
# Intransitive A6 over the kernel `Step`, part 2: affected domains and local respect
-/
namespace Synthyrion.NIX
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Classical

/-- The domains whose own state an event can change. -/
def AffX (cfg : CfgX) : EvX → KState → Nat → Prop
  | .signal t a, s, u => ∃ c, s.slots (t, a) = some c ∧ cfg.domN c.obj = u
  | .wait t _, _, u => cfg.domT t = u
  | .fault t _, _, u => cfg.domT t = u
  | .reply t k, s, u => ∃ c, s.slots (t, k) = some c ∧ cfg.domT c.obj = u
  | .irq n, s, u => ∃ b, s.irqBind n = some b ∧ cfg.domN b = u
  | .sched d _, _, u => d = u
  | .idle d, _, u => d = u
  | .domTick, _, _ => True

theorem doSignalO_lr (cfg : CfgX) (s : KState) (b u : Nat) (hnb : cfg.domN b ≠ u)
    (hr : ∀ r w rs, s.ipc b = some (.ntfn w (r :: rs)) → cfg.domT r ≠ u) :
    eqvO cfg u s (s.doSignal b) := by
  unfold KState.doSignal
  cases hq : s.ipc b with
  | none => simp only [hq]; exact eqvO_refl cfg u s
  | some o =>
    cases o with
    | ep q => simp only [hq]; exact eqvO_refl cfg u s
    | ntfn w ws =>
      cases ws with
      | nil =>
        simp only [hq]
        refine ⟨rfl, fun x _ => rfl, fun n hn => ?_, fun x _ => rfl, fun n _ => rfl⟩
        have : n ≠ b := fun e => hnb (e ▸ hn)
        exact (upd_other _ _ _ _ this).symm
      | cons r rs =>
        simp only [hq]
        have hrr := hr r w rs hq
        refine ⟨rfl, fun x hx => ?_, fun n hn => ?_, fun x _ => rfl, fun n _ => rfl⟩
        · have : x ≠ r := fun e => hrr (e ▸ hx)
          exact (setThread_ne _ this).symm
        · have : n ≠ b := fun e => hnb (e ▸ hn)
          exact (upd_other _ _ _ _ this).symm

/-- When the observed domain IS the notification's owner, the two results agree. -/
theorem doSignalO_sc (cfg : CfgX) (s t : KState) (b u : Nat) (h1 : eqvO cfg u s t)
    (hu : cfg.domN b = u)
    (hthr : ∀ r w rs, s.ipc b = some (.ntfn w (r :: rs)) → cfg.domT r = u) :
    eqvO cfg u (s.doSignal b) (t.doSignal b) := by
  have hipc : s.ipc b = t.ipc b := h1.2.2.1 b hu
  have hqt : t.ipc b = s.ipc b := hipc.symm
  unfold KState.doSignal
  cases hq : s.ipc b with
  | none => simp only [hq, hqt]; exact h1
  | some o =>
    cases o with
    | ep q => simp only [hq, hqt]; exact h1
    | ntfn w ws =>
      cases ws with
      | nil =>
        simp only [hq, hqt]
        refine ⟨h1.1, h1.2.1, fun n hn => ?_, h1.2.2.2.1, h1.2.2.2.2⟩
        by_cases e : n = b
        · subst e; simp [upd]
        · show upd s.ipc b _ n = upd t.ipc b _ n
          rw [upd_other _ _ _ _ e, upd_other _ _ _ _ e]; exact h1.2.2.1 n hn
      | cons r rs =>
        simp only [hq, hqt]
        have hth : s.threads r = t.threads r := h1.2.1 r (hthr r w rs hq)
        refine ⟨h1.1, fun x hx => ?_, fun n hn => ?_, h1.2.2.2.1, h1.2.2.2.2⟩
        · by_cases e : x = r
          · subst e
            show (s.setThread x _).threads x = (t.setThread x _).threads x
            exact setThread_threads_eq s t x _ hth
          · show (s.setThread r _).threads x = (t.setThread r _).threads x
            rw [setThread_ne _ e, setThread_ne _ e]; exact h1.2.1 x hx
        · by_cases e : n = b
          · subst e; simp [upd]
          · show upd s.ipc b _ n = upd t.ipc b _ n
            rw [upd_other _ _ _ _ e, upd_other _ _ _ _ e]; exact h1.2.2.1 n hn

theorem cur_dom_eqX (cfg : CfgX) (s : KState) (hI : Inv s) (hC : CompX cfg s) (c : Nat)
    (hc : s.cur = some c) : cfg.domT c = s.curDom := by
  obtain ⟨th, hth, _⟩ := hI.sched.cur_running c hc
  rw [← hC.2.2.2.2.1 c th hth]
  exact hC.2.2.2.2.2 c th hc hth

/-- Core local respect: if `u` is not an affected domain, `u` cannot tell the step happened. -/
theorem lrX_core (cfg : CfgX) (e : EvX) (hne : e ≠ .domTick) (s s' : KState) (u : Nat)
    (h : nstepX cfg e s s') (hu : ¬ AffX cfg e s u) : eqvO cfg u s s' := by
  obtain ⟨hI, hC, hs, hx⟩ := h
  cases e with
  | domTick => exact absurd rfl hne
  | fault t f =>
    simp only [EvX.toE] at hs
    simp only [AffX] at hu
    cases hs with
    | fault hcur =>
      refine ⟨curO_none_lr cfg u t s _ hcur hu rfl rfl rfl, fun x hx => ?_,
        fun n _ => rfl, fun x _ => rfl, fun n _ => rfl⟩
      exact (thrO_set_lr cfg s t _ u hu x hx).symm
  | reply t k =>
    simp only [EvX.toE] at hs
    cases hs with
    | @faultReply _ _ _ c tt fl hcur hsl hk hw htt hf =>
      have hn : cfg.domT c.obj ≠ u := fun e => hu ⟨c, hsl, e⟩
      exact ⟨rfl, fun x hx => (thrO_set_lr cfg s c.obj _ u hn x hx).symm,
        fun n _ => rfl, fun x _ => rfl, fun n _ => rfl⟩
  | irq n =>
    simp only [EvX.toE] at hs
    cases hs with
    | @irq _ _ b hb =>
      have hnb : cfg.domN b ≠ u := fun e => hu ⟨b, hb, e⟩
      refine doSignalO_lr cfg s b u hnb ?_
      intro r w rs hq hru
      obtain ⟨th, hth, hst⟩ := hI.ipc.nt_mem b w (r :: rs) r hq (by simp)
      exact hnb ((hC.2.2.2.1 r th b hth hst).symm.trans hru)
  | signal t a =>
    simp only [EvX.toE] at hs
    cases hs with
    | @signal _ _ _ c hcur hsl hk hw =>
      have hnb : cfg.domN c.obj ≠ u := fun e => hu ⟨c, hsl, e⟩
      refine doSignalO_lr cfg s c.obj u hnb ?_
      intro r w rs hq hru
      obtain ⟨th, hth, hst⟩ := hI.ipc.nt_mem c.obj w (r :: rs) r hq (by simp)
      exact hnb ((hC.2.2.2.1 r th c.obj hth hst).symm.trans hru)
  | wait t a =>
    simp only [EvX.toE] at hs
    simp only [AffX] at hu
    cases hs with
    | @waitLatched _ _ _ c w hcur hsl hk hrd hq hw =>
      have hdn : cfg.domT t = cfg.domN c.obj := (hC.1 t a c hsl hk).2 hrd
      have hnn : cfg.domN c.obj ≠ u := hdn ▸ hu
      exact ⟨rfl, fun y hy => (thrO_set_lr cfg s t _ u hu y hy).symm,
        fun n hn' => (ipc_upd_lrO cfg s c.obj _ u hnn n hn').symm, fun x _ => rfl, fun n _ => rfl⟩
    | @waitBlock _ _ _ c ws hcur hsl hk hrd hq hall =>
      have hdn : cfg.domT t = cfg.domN c.obj := (hC.1 t a c hsl hk).2 hrd
      have hnn : cfg.domN c.obj ≠ u := hdn ▸ hu
      exact ⟨curO_none_lr cfg u t s _ hcur hu rfl rfl rfl,
        fun y hy => (thrO_set_lr cfg s t _ u hu y hy).symm,
        fun n hn' => (ipc_upd_lrO cfg s c.obj _ u hnn n hn').symm, fun x _ => rfl, fun n _ => rfl⟩
  | sched d u0 =>
    simp only [AffX] at hu
    obtain ⟨hd, hcu⟩ := hx
    obtain ⟨tu, htu, hrdy, hdom, hth⟩ := sched_shape hs hcu
    have fs := sched_fields hs
    obtain ⟨th, hth0, hdm⟩ := preempt_thr_dom s u0 tu htu
    have hdu : cfg.domT u0 = d := by rw [← hC.2.2.2.2.1 u0 th hth0, ← hdm, hdom, hd]
    have hnu : cfg.domT u0 ≠ u := by rw [hdu]; exact hu
    have hnc : ∀ c, s.cur = some c → cfg.domT c ≠ u := by
      intro c hc; rw [cur_dom_eqX cfg s hI hC c hc, hd]; exact hu
    refine ⟨?_, fun x hx => ?_, fun n _ => ?_, fun x _ => ?_, fun n _ => ?_⟩
    · cases hsc : s.cur with
      | none => simp [curViewO, hsc, hcu, hnu, fs.2.2.2.1, fs.2.2.2.2]
      | some c0 => simp [curViewO, hsc, hcu, hnu, hnc c0 hsc, fs.2.2.2.1, fs.2.2.2.2]
    · have hxu : x ≠ u0 := fun e => hnu (e ▸ hx)
      rw [hth]
      show s.threads x = (s.preempt.setThread u0 runG).threads x
      rw [setThread_ne _ hxu, preempt_thr_ne s x (fun c hc e => hnc c hc (e ▸ hx))]
    · rw [fs.1]
    · rw [fs.2.1]
    · rw [fs.2.2.1]
  | idle d =>
    simp only [AffX] at hu
    obtain ⟨hd, hcu⟩ := hx
    have fs := sched_fields hs
    have hth := idle_shape hs hcu
    have hnc : ∀ c, s.cur = some c → cfg.domT c ≠ u := by
      intro c hc; rw [cur_dom_eqX cfg s hI hC c hc, hd]; exact hu
    refine ⟨?_, fun x hx => ?_, fun n _ => ?_, fun x _ => ?_, fun n _ => ?_⟩
    · cases hsc : s.cur with
      | none => simp [curViewO, hsc, hcu, fs.2.2.2.1, fs.2.2.2.2]
      | some c0 => simp [curViewO, hsc, hcu, hnc c0 hsc, fs.2.2.2.1, fs.2.2.2.2]
    · rw [hth]; exact (preempt_thr_ne s x (fun c hc e => hnc c hc (e ▸ hx))).symm
    · rw [fs.1]
    · rw [fs.2.1]
    · rw [fs.2.2.1]

end Synthyrion.NIX

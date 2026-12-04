-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NISched3
/-!
# Domain scheduler in the combined system, part 4: the policy is preserved, and the theorem
-/
namespace Synthyrion.NISched
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.NIFault Synthyrion.NIComb Classical

/-- Every thread record in `s'` is a record of `s` with the same scheduling domain. -/
def DomSt (s s' : KState) : Prop :=
  ∀ r th', s'.threads r = some th' → ∃ th, s.threads r = some th ∧ th'.dom = th.dom

theorem domst_cast {s s2 s' : KState} (h : DomSt s s2) (e : s'.threads = s2.threads) : DomSt s s' :=
  fun r th' hr => h r th' (by rw [← e]; exact hr)

theorem domst_trans {s m s' : KState} (h1 : DomSt s m) (h2 : DomSt m s') : DomSt s s' := by
  intro r th' h
  obtain ⟨m1, hm, hd⟩ := h2 r th' h
  obtain ⟨s1, hs, hd'⟩ := h1 r m1 hm
  exact ⟨s1, hs, hd.trans hd'⟩

theorem domst_set (s : KState) (x : Nat) (g : Thread → Thread) (hg : ∀ th, (g th).dom = th.dom) :
    DomSt s (s.setThread x g) := by
  intro r th' h
  by_cases hx : r = x
  · subst hx
    rw [KState.setThread] at h
    simp only [if_true] at h
    cases hs : s.threads r with
    | none => rw [hs] at h; simp at h
    | some th0 => rw [hs] at h; simp at h; subst h; exact ⟨th0, rfl, hg th0⟩
  · rw [setThread_ne _ hx] at h; exact ⟨th', h, rfl⟩

theorem domst_refl (s : KState) : DomSt s s := fun r th h => ⟨th, h, rfl⟩

theorem domst_preempt (s : KState) : DomSt s s.preempt := preempt_thr_dom s

theorem domst_doSignal (s : KState) (n : Nat) : DomSt s (s.doSignal n) := by
  unfold KState.doSignal
  cases hq : s.ipc n with
  | none => simp only [hq]; exact domst_refl s
  | some o =>
    cases o with
    | ep q => simp only [hq]; exact domst_refl s
    | ntfn w ws =>
      cases ws with
      | nil => simp only [hq]; exact domst_refl s
      | cons r rs =>
        simp only [hq]
        exact domst_cast (domst_set s r _ (by intros; rfl)) rfl

theorem doSignal_cur (s : KState) (n : Nat) :
    (s.doSignal n).cur = s.cur ∧ (s.doSignal n).curDom = s.curDom := by
  unfold KState.doSignal; split <;> exact ⟨rfl, rfl⟩

theorem old_domst (e0 : NIComb.Ev) {s s' : KState} (hs : Step e0.toE s s') : DomSt s s' := by
  cases e0 <;> simp only [NIComb.Ev.toE] at hs <;> cases hs <;>
    first
    | exact domst_doSignal s _
    | exact domst_cast (domst_set s _ _ (by intros; rfl)) rfl
    | exact domst_cast (domst_trans (domst_set s _ _ (by intros; rfl))
        (domst_set _ _ _ (by intros; rfl))) rfl

theorem old_cur_stable (e0 : NIComb.Ev) {s s' : KState} (hs : Step e0.toE s s') :
    s'.cur = none ∨ (s'.cur = s.cur ∧ s'.curDom = s.curDom) := by
  cases e0 <;> simp only [NIComb.Ev.toE] at hs <;> cases hs <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl, rfl⟩
    | exact Or.inr (doSignal_cur s _)

theorem blk3_cast (cfg : Cfg) {s2 s' : KState} (h : Blk3 cfg s2) (e : s'.threads = s2.threads) :
    Blk3 cfg s' := fun r th e' hr hb => h r th e' (by rw [← e]; exact hr) hb

theorem blk3_preempt (cfg : Cfg) (s : KState) (h : Blk3 cfg s) : Blk3 cfg s.preempt := by
  unfold KState.preempt
  split
  · exact blk3_cast cfg (blk3_set cfg s h _ _ (fun th e' hb => by
      rcases hb with hb | hb | hb <;> simp at hb)) rfl
  · exact h

theorem nstep2_good (cfg : Cfg) (e : Ev2) (s s' : KState) (h : nstep2 cfg e s s') :
    Inv s' ∧ CompliantD cfg s' := by
  obtain ⟨hI, hC, hs, hx⟩ := h
  refine ⟨inv_step hs hI, ?_⟩
  cases e with
  | old e0 =>
    have hC1 := compliantC_step cfg e0 s s' hI hC.1 hs
    have hst := old_domst e0 hs
    have hD' : DomOK cfg s' := fun r th' h =>
      let ⟨th, hh, hd⟩ := hst r th' h; hd.trans (hC.2.1 r th hh)
    refine ⟨hC1, hD', ?_⟩
    intro c th' hcur hth'
    rcases old_cur_stable e0 hs with h0 | ⟨hc, hdm⟩
    · rw [h0] at hcur; cases hcur
    · obtain ⟨th, hh, hd⟩ := hst c th' hth'
      rw [hc] at hcur
      rw [hdm, hd]
      exact hC.2.2 c th hcur hh
  | sched d u =>
    obtain ⟨hd, hcu⟩ := hx
    obtain ⟨tu, htu, hrdy, hdom, hth⟩ := sched_shape hs hcu
    have fs := sched_fields hs
    have hB : Blk3 cfg s := fun r th e' hr hb => hC.1.2.2 r th e' hr hb
    have hB' : Blk3 cfg s' :=
      blk3_cast cfg (blk3_set cfg s.preempt (blk3_preempt cfg s hB) u runG (fun th e' hb => by
        rcases hb with hb | hb | hb <;> simp [runG] at hb)) hth
    have hst : DomSt s s' :=
      domst_cast (domst_trans (domst_preempt s) (domst_set _ u runG (by intros; rfl))) hth
    refine ⟨⟨fun t i c hc => by rw [fs.2.1] at hc; exact hC.1.1 t i c hc,
      fun m b' hb' => by rw [fs.2.2.1] at hb'; exact hC.1.2.1 m b' hb', hB'⟩,
      fun r th' h => let ⟨th, hh, hd⟩ := hst r th' h; hd.trans (hC.2.1 r th hh), ?_⟩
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
    have hB : Blk3 cfg s := fun r th e' hr hb => hC.1.2.2 r th e' hr hb
    have hst : DomSt s s' := domst_cast (domst_preempt s) hth
    refine ⟨⟨fun t i c hc => by rw [fs.2.1] at hc; exact hC.1.1 t i c hc,
      fun m b' hb' => by rw [fs.2.2.1] at hb'; exact hC.1.2.1 m b' hb',
      blk3_cast cfg (blk3_preempt cfg s hB) hth⟩,
      fun r th' h => let ⟨th, hh, hd⟩ := hst r th' h; hd.trans (hC.2.1 r th hh), ?_⟩
    intro c th' hcur hth'
    rw [hcu] at hcur; cases hcur
  | domTick =>
    obtain ⟨a, b, c, d, e⟩ := preempt_fields s
    have hB : Blk3 cfg s := fun r th e' hr hb => hC.1.2.2 r th e' hr hb
    cases hs with
    | domTick =>
      have hst : DomSt s _ := domst_cast (domst_preempt s) rfl
      refine ⟨⟨fun t i c' hc => by
          have hc2 : s.preempt.slots (t, i) = some c' := hc
          rw [b] at hc2; exact hC.1.1 t i c' hc2,
        fun m b' hb' => by
          have hb2 : s.preempt.irqBind m = some b' := hb'
          rw [c] at hb2; exact hC.1.2.1 m b' hb2,
        blk3_cast cfg (blk3_preempt cfg s hB) rfl⟩,
        fun r th' h => let ⟨th, hh, hd⟩ := hst r th' h; hd.trans (hC.2.1 r th hh), ?_⟩
      intro c' th' hcur hth'
      have : s.preempt.cur = some c' := hcur
      rw [e] at this; cases this

noncomputable def sys2 (cfg : Cfg) : NISys where
  S := KState
  E := Ev2
  D := Nat
  step := nstep2 cfg
  dom := domE2 cfg
  flow := cfg.fl
  eqv := eqvC cfg
  flow_refl := cfg.refl
  flow_trans := cfg.trans
  eqv_refl := eqvC_refl cfg
  eqv_symm := eqvC_symm cfg
  eqv_trans := eqvC_trans cfg
  local_respect := lr2 cfg
  step_consistent := fun e s s' t t' d hs ht hf h1 h2 => sc2 cfg e s s' t t' d hs ht hf h1 h2

/-- **Non-interference of the full combined system with the domain scheduler** (fault, fault-reply,
IRQ, send, recv, signal, wait, thread-scheduler decision, idle, static domain switch) over the real
kernel `Step`. -/
theorem domain_sched_ni (cfg : Cfg) (d : Nat) (α β : List Ev2) (s t s' t' : KState)
    (hα : (sys2 cfg).Run α s s') (hβ : (sys2 cfg).Run β t t')
    (hp : (sys2 cfg).purge d α = (sys2 cfg).purge d β)
    (hst : ∀ u, cfg.fl u d → eqvC cfg u s t) : eqvC cfg d s' t' :=
  (sys2 cfg).ni d α β s t s' t' hα hβ hp hst

end Synthyrion.NISched

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NISched2
/-!
# Domain scheduler in the combined system, part 3: step consistency
-/
namespace Synthyrion.NISched
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.NIFault Synthyrion.NIComb Classical

theorem sc_sched (cfg : Cfg) (d u v : Nat) (s s' t t' : KState) (hIs : Inv s) (hIt : Inv t)
    (hCs : CompliantD cfg s) (hCt : CompliantD cfg t)
    (hs : Step .sched s s') (ht : Step .sched t t') (hd1 : s.curDom = d) (hd2 : t.curDom = d)
    (hc1 : s'.cur = some u) (hc2 : t'.cur = some u) (h1 : eqvC cfg v s t) (h2 : eqvC cfg d s t) :
    eqvC cfg v s' t' := by
  obtain ⟨_, hDs, hCDs⟩ := hCs
  obtain ⟨_, hDt, hCDt⟩ := hCt
  have fs := sched_fields hs
  have ft := sched_fields ht
  obtain ⟨tu1, htu1, _, hdom1, hth1⟩ := sched_shape hs hc1
  obtain ⟨tu2, htu2, _, hdom2, hth2⟩ := sched_shape ht hc2
  have hcur : s.cur = t.cur := cur_eq_of_view cfg d s t hIs hIt hDs hDt hCDs hCDt hd1 hd2 h2.1
  have hc : ∀ c, s.cur = some c → s.threads c = t.threads c := by
    intro c hcc
    have := cur_dom_eq cfg s hIs hDs hCDs c hcc
    exact h2.2.1 c (by rw [this, hd1]; exact cfg.refl _)
  obtain ⟨th, hth, hdm⟩ := preempt_thr_dom s u tu1 htu1
  have hdu : cfg.domT u = d := by rw [← hDs u th hth, ← hdm, hdom1, hd1]
  have hu : s.threads u = t.threads u := h2.2.1 u (by rw [hdu]; exact cfg.refl _)
  have hn : s.domNext = t.domNext := by simpa [curView] using congrArg (fun p => p.2.1) h1.1
  refine ⟨?_, ?_, fun n hn' => ?_, fun x hx => ?_, fun n hn' => ?_⟩
  · simp [curView, hc1, hc2, fs.2.2.2.1, ft.2.2.2.1, fs.2.2.2.2, ft.2.2.2.2, hd1, hd2, hn]
  · intro x hx
    rw [hth1, hth2]
    exact thr_set_sc cfg s.preempt t.preempt u _ v
      (fun y hy => preempt_eq s t hcur hc y (h1.2.1 y hy))
      (fun _ => preempt_eq s t hcur hc u hu) x hx
  · rw [fs.1, ft.1]; exact h1.2.2.1 n hn'
  · rw [fs.2.1, ft.2.1]; exact h1.2.2.2.1 x hx
  · rw [fs.2.2.1, ft.2.2.1]; exact h1.2.2.2.2 n hn'

theorem sc_idle (cfg : Cfg) (d v : Nat) (s s' t t' : KState) (hIs : Inv s) (hIt : Inv t)
    (hCs : CompliantD cfg s) (hCt : CompliantD cfg t)
    (hs : Step .sched s s') (ht : Step .sched t t') (hd1 : s.curDom = d) (hd2 : t.curDom = d)
    (hc1 : s'.cur = none) (hc2 : t'.cur = none) (h1 : eqvC cfg v s t) (h2 : eqvC cfg d s t) :
    eqvC cfg v s' t' := by
  obtain ⟨_, hDs, hCDs⟩ := hCs
  obtain ⟨_, hDt, hCDt⟩ := hCt
  have fs := sched_fields hs
  have ft := sched_fields ht
  have hth1 := idle_shape hs hc1
  have hth2 := idle_shape ht hc2
  have hcur : s.cur = t.cur := cur_eq_of_view cfg d s t hIs hIt hDs hDt hCDs hCDt hd1 hd2 h2.1
  have hc : ∀ c, s.cur = some c → s.threads c = t.threads c := by
    intro c hcc
    have := cur_dom_eq cfg s hIs hDs hCDs c hcc
    exact h2.2.1 c (by rw [this, hd1]; exact cfg.refl _)
  have hn : s.domNext = t.domNext := by simpa [curView] using congrArg (fun p => p.2.1) h1.1
  refine ⟨?_, fun x hx => ?_, fun n hn' => ?_, fun x hx => ?_, fun n hn' => ?_⟩
  · simp [curView, hc1, hc2, fs.2.2.2.1, ft.2.2.2.1, fs.2.2.2.2, ft.2.2.2.2, hd1, hd2, hn]
  · rw [hth1, hth2]; exact preempt_eq s t hcur hc x (h1.2.1 x hx)
  · rw [fs.1, ft.1]; exact h1.2.2.1 n hn'
  · rw [fs.2.1, ft.2.1]; exact h1.2.2.2.1 x hx
  · rw [fs.2.2.1, ft.2.2.1]; exact h1.2.2.2.2 n hn'

theorem sc_tick (cfg : Cfg) (v : Nat) (s s' t t' : KState)
    (hs : Step .domTick s s') (ht : Step .domTick t t') (h1 : eqvC cfg v s t) :
    eqvC cfg v s' t' := by
  obtain ⟨a, b, c, d, e⟩ := preempt_fields s
  obtain ⟨a', b', c', d', e'⟩ := preempt_fields t
  have hd : s.curDom = t.curDom := by simpa [curView] using congrArg Prod.fst h1.1
  have hn : s.domNext = t.domNext := by simpa [curView] using congrArg (fun p => p.2.1) h1.1
  cases hs with
  | domTick =>
    cases ht with
    | domTick =>
      refine ⟨?_, fun x hx => ?_, fun n hn' => ?_, fun x hx => ?_, fun n hn' => ?_⟩
      · simp [curView, e, e', preempt_domNext, hd, hn]
      · exact preempt_vis cfg v s t h1.1 h1.2.1 x hx
      · show s.preempt.ipc n = t.preempt.ipc n; rw [a, a']; exact h1.2.2.1 n hn'
      · show s.preempt.slots x = t.preempt.slots x; rw [b, b']; exact h1.2.2.2.1 x hx
      · show s.preempt.irqBind n = t.preempt.irqBind n; rw [c, c']; exact h1.2.2.2.2 n hn'

theorem sc2 (cfg : Cfg) (e : Ev2) (s s' t t' : KState) (v : Nat) (hs : nstep2 cfg e s s')
    (ht : nstep2 cfg e t t') (hf : cfg.fl (domE2 cfg e) v) (h1 : eqvC cfg v s t)
    (h2 : eqvC cfg (domE2 cfg e) s t) : eqvC cfg v s' t' := by
  obtain ⟨hIs, hCs, hss, hxs⟩ := hs
  obtain ⟨hIt, hCt, htt, hxt⟩ := ht
  cases e with
  | old e0 =>
    exact NIComb.sc cfg e0 s s' t t' v ⟨hIs, hCs.1, hss⟩ ⟨hIt, hCt.1, htt⟩ hf h1 h2
  | sched d u =>
    exact sc_sched cfg d u v s s' t t' hIs hIt hCs hCt hss htt hxs.1 hxt.1 hxs.2 hxt.2 h1 h2
  | idle d =>
    exact sc_idle cfg d v s s' t t' hIs hIt hCs hCt hss htt hxs.1 hxt.1 hxs.2 hxt.2 h1 h2
  | domTick => exact sc_tick cfg v s s' t t' hss htt h1

end Synthyrion.NISched

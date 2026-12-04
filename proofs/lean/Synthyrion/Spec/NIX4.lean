-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIX3
/-!
# Intransitive A6 over the kernel `Step`, part 4: step consistency
-/
namespace Synthyrion.NIX
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Classical

theorem scX_tick (cfg : CfgX) (u : Nat) (s s' t t' : KState)
    (hs : Step .domTick s s') (ht : Step .domTick t t') (h1 : eqvO cfg u s t) :
    eqvO cfg u s' t' := by
  obtain ⟨a, b, c, d, e⟩ := preempt_fields s
  obtain ⟨a', b', c', d', e'⟩ := preempt_fields t
  have hd : s.curDom = t.curDom := by simpa [curViewO] using congrArg Prod.fst h1.1
  have hn : s.domNext = t.domNext := by simpa [curViewO] using congrArg (fun p => p.2.1) h1.1
  cases hs with
  | domTick =>
    cases ht with
    | domTick =>
      refine ⟨?_, fun x hx => ?_, fun n hn' => ?_, fun x hx => ?_, fun n hn' => ?_⟩
      · simp [curViewO, e, e', preempt_domNext, hd, hn]
      · exact preempt_visO cfg u s t h1.1 h1.2.1 x hx
      · show s.preempt.ipc n = t.preempt.ipc n; rw [a, a']; exact h1.2.2.1 n hn'
      · show s.preempt.slots x = t.preempt.slots x; rw [b, b']; exact h1.2.2.2.1 x hx
      · show s.preempt.irqBind n = t.preempt.irqBind n; rw [c, c']; exact h1.2.2.2.2 n hn'

theorem scX_sched (cfg : CfgX) (d u0 u : Nat) (s s' t t' : KState) (hIs : Inv s) (hIt : Inv t)
    (hCs : CompX cfg s) (hCt : CompX cfg t) (hs : Step .sched s s') (ht : Step .sched t t')
    (hd1 : s.curDom = d) (hd2 : t.curDom = d) (hc1 : s'.cur = some u0) (hc2 : t'.cur = some u0)
    (hdu : d = u) (h1 : eqvO cfg u s t) (h2 : eqvO cfg d s t) : eqvO cfg u s' t' := by
  have fs := sched_fields hs
  have ft := sched_fields ht
  obtain ⟨tu1, htu1, _, hdom1, hth1⟩ := sched_shape hs hc1
  obtain ⟨tu2, htu2, _, hdom2, hth2⟩ := sched_shape ht hc2
  have hcur : s.cur = t.cur := cur_eq_of_viewX cfg d s t hIs hIt hCs hCt hd1 hd2 h2.1
  have hc : ∀ c, s.cur = some c → s.threads c = t.threads c := by
    intro c hcc
    have := cur_dom_eqX cfg s hIs hCs c hcc
    exact h2.2.1 c (by rw [this, hd1])
  obtain ⟨th, hth, hdm⟩ := preempt_thr_dom s u0 tu1 htu1
  have hdu0 : cfg.domT u0 = d := by rw [← hCs.2.2.2.2.1 u0 th hth, ← hdm, hdom1, hd1]
  have hu : s.threads u0 = t.threads u0 := h2.2.1 u0 hdu0
  have hn : s.domNext = t.domNext := by simpa [curViewO] using congrArg (fun p => p.2.1) h1.1
  refine ⟨?_, ?_, fun n hn' => ?_, fun x hx => ?_, fun n hn' => ?_⟩
  · simp [curViewO, hc1, hc2, fs.2.2.2.1, ft.2.2.2.1, fs.2.2.2.2, ft.2.2.2.2, hd1, hd2, hn]
  · intro x hx
    rw [hth1, hth2]
    exact thrO_set_sc cfg s.preempt t.preempt u0 _ u
      (fun y hy => preempt_eq s t hcur hc y (h1.2.1 y hy)) (fun _ => preempt_eq s t hcur hc u0 hu) x hx
  · rw [fs.1, ft.1]; exact h1.2.2.1 n hn'
  · rw [fs.2.1, ft.2.1]; exact h1.2.2.2.1 x hx
  · rw [fs.2.2.1, ft.2.2.1]; exact h1.2.2.2.2 n hn'

theorem scX_idle (cfg : CfgX) (d u : Nat) (s s' t t' : KState) (hIs : Inv s) (hIt : Inv t)
    (hCs : CompX cfg s) (hCt : CompX cfg t) (hs : Step .sched s s') (ht : Step .sched t t')
    (hd1 : s.curDom = d) (hd2 : t.curDom = d) (hc1 : s'.cur = none) (hc2 : t'.cur = none)
    (h1 : eqvO cfg u s t) (h2 : eqvO cfg d s t) : eqvO cfg u s' t' := by
  have fs := sched_fields hs
  have ft := sched_fields ht
  have hth1 := idle_shape hs hc1
  have hth2 := idle_shape ht hc2
  have hcur : s.cur = t.cur := cur_eq_of_viewX cfg d s t hIs hIt hCs hCt hd1 hd2 h2.1
  have hc : ∀ c, s.cur = some c → s.threads c = t.threads c := by
    intro c hcc
    have := cur_dom_eqX cfg s hIs hCs c hcc
    exact h2.2.1 c (by rw [this, hd1])
  have hn : s.domNext = t.domNext := by simpa [curViewO] using congrArg (fun p => p.2.1) h1.1
  refine ⟨?_, fun x hx => ?_, fun n hn' => ?_, fun x hx => ?_, fun n hn' => ?_⟩
  · simp [curViewO, hc1, hc2, fs.2.2.2.1, ft.2.2.2.1, fs.2.2.2.2, ft.2.2.2.2, hd1, hd2, hn]
  · rw [hth1, hth2]; exact preempt_eq s t hcur hc x (h1.2.1 x hx)
  · rw [fs.1, ft.1]; exact h1.2.2.1 n hn'
  · rw [fs.2.1, ft.2.1]; exact h1.2.2.2.1 x hx
  · rw [fs.2.2.1, ft.2.2.1]; exact h1.2.2.2.2 n hn'

/-- The case where the observer owns something the event changes: both runs compute the same new values. -/
theorem scX_aff (cfg : CfgX) (e : EvX) (hne : e ≠ .domTick) (s s' t t' : KState) (u : Nat)
    (hs : nstepX cfg e s s') (ht : nstepX cfg e t t') (hA : AffX cfg e s u) (h1 : eqvO cfg u s t)
    (h2 : eqvO cfg (domX cfg e) s t) : eqvO cfg u s' t' := by
  obtain ⟨hIs, hCs, hss, hxs⟩ := hs
  obtain ⟨hIt, hCt, htt, hxt⟩ := ht
  cases e with
  | domTick => exact absurd rfl hne
  | sched d u0 =>
    simp only [AffX] at hA
    exact scX_sched cfg d u0 u s s' t t' hIs hIt hCs hCt hss htt hxs.1 hxt.1 hxs.2 hxt.2 hA h1 h2
  | idle d =>
    exact scX_idle cfg d u s s' t t' hIs hIt hCs hCt hss htt hxs.1 hxt.1 hxs.2 hxt.2 h1 h2
  | fault x0 f =>
    simp only [EvX.toE] at hss htt
    simp only [AffX] at hA
    cases hss with
    | fault hc1 =>
      cases htt with
      | fault hc2 =>
        exact ⟨curViewO_none_sc cfg u h1.1 rfl rfl rfl rfl rfl rfl,
          thrO_set_sc cfg s t x0 _ u h1.2.1 (fun hh => h1.2.1 x0 hh),
          h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  | reply x0 k =>
    simp only [EvX.toE] at hss htt
    simp only [domX] at h2
    cases hss with
    | @faultReply _ _ _ c tt fl hc1 hsl hk hw hth hf1 =>
      cases htt with
      | @faultReply _ _ _ c' tt' fl' hc2 hsl' hk' hw' hth' hf2 =>
        have hslot := h2.2.2.2.1 (x0, k) rfl
        rw [hsl, hsl'] at hslot
        have hcc : c = c' := Option.some.inj hslot
        subst hcc
        obtain ⟨c0, hc0, hdu⟩ := hA
        rw [hsl] at hc0
        have := Option.some.inj hc0
        subst this
        exact ⟨h1.1, thrO_set_sc cfg s t c.obj _ u h1.2.1 (fun hh => h1.2.1 c.obj hh),
          h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  | irq n =>
    simp only [EvX.toE] at hss htt
    simp only [domX] at h2
    cases hss with
    | @irq _ _ b hb =>
      cases htt with
      | @irq _ _ b' hb' =>
        have hbb := h2.2.2.2.2 n rfl
        rw [hb, hb'] at hbb
        have hbe : b = b' := Option.some.inj hbb
        subst hbe
        obtain ⟨b, hb0, hdu⟩ := hA
        rw [hb] at hb0
        have := Option.some.inj hb0
        subst this
        refine doSignalO_sc cfg s t b u h1 hdu ?_
        intro r w rs hq
        obtain ⟨th, hth, hst⟩ := hIs.ipc.nt_mem b w (r :: rs) r hq (by simp)
        exact (hCs.2.2.2.1 r th b hth hst).trans hdu
  | signal x0 a =>
    simp only [EvX.toE] at hss htt
    simp only [domX] at h2
    cases hss with
    | @signal _ _ _ c hc1 hsl hk hw =>
      cases htt with
      | @signal _ _ _ c' hc2 hsl' hk' hw' =>
        have hslot := h2.2.2.2.1 (x0, a) rfl
        rw [hsl, hsl'] at hslot
        have hcc : c = c' := Option.some.inj hslot
        subst hcc
        obtain ⟨c0, hc0, hdu⟩ := hA
        rw [hsl] at hc0
        have := Option.some.inj hc0
        subst this
        refine doSignalO_sc cfg s t c.obj u h1 hdu ?_
        intro r w rs hq
        obtain ⟨th, hth, hst⟩ := hIs.ipc.nt_mem c.obj w (r :: rs) r hq (by simp)
        exact (hCs.2.2.2.1 r th c.obj hth hst).trans hdu
  | wait x0 a =>
    simp only [EvX.toE] at hss htt
    simp only [domX] at h2
    simp only [AffX] at hA
    cases hss with
    | @waitLatched _ _ _ c w hc1 hsl hk hrd hq hw =>
      cases htt with
      | @waitLatched _ _ _ c' w' hc2 hsl' hk' hrd' hq' hw' =>
        have hslot := h2.2.2.2.1 (x0, a) rfl
        rw [hsl, hsl'] at hslot
        have hcc : c = c' := Option.some.inj hslot
        subst hcc
        have hdn : cfg.domT x0 = cfg.domN c.obj := (hCs.1 x0 a c hsl hk).2 hrd
        have hipc : s.ipc c.obj = t.ipc c.obj := h1.2.2.1 c.obj (hdn ▸ hA)
        have hww := (nt_eq hipc hq hq').1
        subst hww
        exact ⟨h1.1, thrO_set_sc cfg s t x0 _ u h1.2.1 (fun hh => h1.2.1 x0 hh),
          ipc_upd_scO cfg s t c.obj _ _ u h1.2.2.1 (fun _ => rfl), h1.2.2.2.1, h1.2.2.2.2⟩
      | @waitBlock _ _ _ c' ws' hc2 hsl' hk' hrd' hq' hall' =>
        have hslot := h2.2.2.2.1 (x0, a) rfl
        rw [hsl, hsl'] at hslot
        have hcc : c = c' := Option.some.inj hslot
        subst hcc
        have hdn : cfg.domT x0 = cfg.domN c.obj := (hCs.1 x0 a c hsl hk).2 hrd
        have hipc : s.ipc c.obj = t.ipc c.obj := h1.2.2.1 c.obj (hdn ▸ hA)
        exact absurd (nt_eq hipc hq hq').1 hw
    | @waitBlock _ _ _ c ws hc1 hsl hk hrd hq hall =>
      cases htt with
      | @waitLatched _ _ _ c' w' hc2 hsl' hk' hrd' hq' hw' =>
        have hslot := h2.2.2.2.1 (x0, a) rfl
        rw [hsl, hsl'] at hslot
        have hcc : c = c' := Option.some.inj hslot
        subst hcc
        have hdn : cfg.domT x0 = cfg.domN c.obj := (hCs.1 x0 a c hsl hk).2 hrd
        have hipc : s.ipc c.obj = t.ipc c.obj := h1.2.2.1 c.obj (hdn ▸ hA)
        exact absurd (nt_eq hipc hq hq').1.symm hw'
      | @waitBlock _ _ _ c' ws' hc2 hsl' hk' hrd' hq' hall' =>
        have hslot := h2.2.2.2.1 (x0, a) rfl
        rw [hsl, hsl'] at hslot
        have hcc : c = c' := Option.some.inj hslot
        subst hcc
        have hdn : cfg.domT x0 = cfg.domN c.obj := (hCs.1 x0 a c hsl hk).2 hrd
        have hipc : s.ipc c.obj = t.ipc c.obj := h1.2.2.1 c.obj (hdn ▸ hA)
        have hws := (nt_eq hipc hq hq').2
        subst hws
        exact ⟨curViewO_none_sc cfg u h1.1 rfl rfl rfl rfl rfl rfl,
          thrO_set_sc cfg s t x0 _ u h1.2.1 (fun hh => h1.2.1 x0 hh),
          ipc_upd_scO cfg s t c.obj _ _ u h1.2.2.1 (fun _ => rfl), h1.2.2.2.1, h1.2.2.2.2⟩

theorem scX (cfg : CfgX) (e : EvX) (s s' t t' : KState) (u : Nat) (hs : nstepX cfg e s s')
    (ht : nstepX cfg e t t') (hf : cfg.fl (domX cfg e) u) (h1 : eqvO cfg u s t)
    (h2 : eqvO cfg (domX cfg e) s t) : eqvO cfg u s' t' := by
  by_cases he : e = .domTick
  · subst he
    exact scX_tick cfg u s s' t t' hs.2.2.1 ht.2.2.1 h1
  · by_cases hA : AffX cfg e s u
    · exact scX_aff cfg e he s s' t t' u hs ht hA h1 h2
    · have hA' : ¬ AffX cfg e t u := fun h => hA ((aff_iff cfg e s t u h2).2 h)
      exact eqvO_trans cfg u _ _ _ (eqvO_symm cfg u _ _ (lrX_core cfg e he s s' u hs hA))
        (eqvO_trans cfg u _ _ _ h1 (lrX_core cfg e he t t' u ht hA'))

end Synthyrion.NIX

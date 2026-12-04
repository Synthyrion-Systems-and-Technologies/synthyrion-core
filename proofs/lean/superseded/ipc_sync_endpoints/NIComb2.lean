-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIComb
/-!
# Combined A6 system, part 2: local respect
-/
namespace Synthyrion.NIComb
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.NIFault Classical

theorem lr (cfg : Cfg) (e : Ev) (s s' : KState) (u : Nat) (h : nstep cfg e s s')
    (hn : ¬ cfg.fl (domE cfg e) u) : eqvC cfg u s s' := by
  obtain ⟨hI, hC, hs⟩ := h
  cases e with
  | fault t f =>
    exact NIFault.lr cfg (.fault t f) s s' u ⟨hI, compliant_restrict cfg s hC, hs⟩ hn
  | reply t k =>
    exact NIFault.lr cfg (.reply t k) s s' u ⟨hI, compliant_restrict cfg s hC, hs⟩ hn
  | irq n =>
    exact NIFault.lr cfg (.irq n) s s' u ⟨hI, compliant_restrict cfg s hC, hs⟩ hn
  | send t a v =>
    simp only [Ev.toE] at hs
    simp only [domE] at hn
    cases hs with
    | @sendRecvr _ _ _ _ c r rs thr hcur hsl hk hw hq hr hb =>
      have hcap := (hC.1 t a c hsl).2 (Or.inl hk)
      have hnN : ¬ cfg.fl (cfg.domN c.obj) u := fun h => hn (cfg.trans _ _ _ hcap.1 h)
      have hr3 := hC.2.2 r thr c.obj hr (Or.inr (Or.inr hb))
      have hnr : ¬ cfg.fl (cfg.domT r) u :=
        fun h => hn (cfg.trans _ _ _ hcap.1 (cfg.trans _ _ _ hr3.2 h))
      exact ⟨rfl, fun y hy => (thr_set_lr cfg s r _ u hnr y hy).symm,
        fun n hn' => (ipc_upd_lr cfg s c.obj _ u hnN n hn').symm, fun x _ => rfl, fun n _ => rfl⟩
    | @sendBlock _ _ _ _ c q hcur hsl hk hw hq hall =>
      have hcap := (hC.1 t a c hsl).2 (Or.inl hk)
      have hnN : ¬ cfg.fl (cfg.domN c.obj) u := fun h => hn (cfg.trans _ _ _ hcap.1 h)
      exact ⟨by simp [curView, hcur, hn],
        fun y hy => (thr_set_lr cfg s t _ u hn y hy).symm,
        fun n hn' => (ipc_upd_lr cfg s c.obj _ u hnN n hn').symm, fun x _ => rfl, fun n _ => rfl⟩
  | recv t a =>
    simp only [Ev.toE] at hs
    simp only [domE] at hn
    cases hs with
    | @recvSender _ _ _ c r rs thr hcur hsl hk hrd hq hr hb =>
      have hcap := (hC.1 t a c hsl).2 (Or.inl hk)
      have hnN : ¬ cfg.fl (cfg.domN c.obj) u := fun h => hn (cfg.trans _ _ _ hcap.1 h)
      have hr3 := hC.2.2 r thr c.obj hr (Or.inr (Or.inl hb))
      have hnr : ¬ cfg.fl (cfg.domT r) u :=
        fun h => hn (cfg.trans _ _ _ hcap.1 (cfg.trans _ _ _ hr3.2 h))
      refine ⟨rfl, fun y hy => ?_, fun n hn' => (ipc_upd_lr cfg s c.obj _ u hnN n hn').symm,
        fun x _ => rfl, fun n _ => rfl⟩
      show s.threads y = ((s.setThread r _).setThread t _).threads y
      rw [thr_set_lr cfg (s.setThread r _) t _ u hn y hy, thr_set_lr cfg s r _ u hnr y hy]
    | @recvBlock _ _ _ c q hcur hsl hk hrd hq hall =>
      have hcap := (hC.1 t a c hsl).2 (Or.inl hk)
      have hnN : ¬ cfg.fl (cfg.domN c.obj) u := fun h => hn (cfg.trans _ _ _ hcap.1 h)
      exact ⟨by simp [curView, hcur, hn],
        fun y hy => (thr_set_lr cfg s t _ u hn y hy).symm,
        fun n hn' => (ipc_upd_lr cfg s c.obj _ u hnN n hn').symm, fun x _ => rfl, fun n _ => rfl⟩
  | signal t a =>
    simp only [Ev.toE] at hs
    simp only [domE] at hn
    cases hs with
    | @signal _ _ _ c hcur hsl hk hw =>
      have hcap := (hC.1 t a c hsl).2 (Or.inr hk)
      have hnN : ¬ cfg.fl (cfg.domN c.obj) u := fun h => hn (cfg.trans _ _ _ hcap.1 h)
      refine doSignal_lr cfg s c.obj u hnN ?_
      intro r w rs hq hru
      obtain ⟨th, hth, hst⟩ := hI.ipc.nt_mem c.obj w (r :: rs) r hq (by simp)
      have hc3 := hC.2.2 r th c.obj hth (Or.inl hst)
      exact hn (cfg.trans _ _ _ hcap.1 (cfg.trans _ _ _ hc3.2 hru))
  | wait t a =>
    simp only [Ev.toE] at hs
    simp only [domE] at hn
    cases hs with
    | @waitLatched _ _ _ c w hcur hsl hk hrd hq hw =>
      have hcap := (hC.1 t a c hsl).2 (Or.inr hk)
      have hnN : ¬ cfg.fl (cfg.domN c.obj) u := fun h => hn (cfg.trans _ _ _ hcap.1 h)
      exact ⟨rfl, fun y hy => (thr_set_lr cfg s t _ u hn y hy).symm,
        fun n hn' => (ipc_upd_lr cfg s c.obj _ u hnN n hn').symm, fun x _ => rfl, fun n _ => rfl⟩
    | @waitBlock _ _ _ c ws hcur hsl hk hrd hq hall =>
      have hcap := (hC.1 t a c hsl).2 (Or.inr hk)
      have hnN : ¬ cfg.fl (cfg.domN c.obj) u := fun h => hn (cfg.trans _ _ _ hcap.1 h)
      exact ⟨by simp [curView, hcur, hn],
        fun y hy => (thr_set_lr cfg s t _ u hn y hy).symm,
        fun n hn' => (ipc_upd_lr cfg s c.obj _ u hnN n hn').symm, fun x _ => rfl, fun n _ => rfl⟩

end Synthyrion.NIComb

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIComb2
/-!
# Combined A6 system, part 3: step consistency
-/
namespace Synthyrion.NIComb
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.NIFault Classical

theorem ep_q_eq {s t : KState} {e : Nat} {q q' : List Nat} (hipc : s.ipc e = t.ipc e)
    (hq : s.ipc e = some (.ep q)) (hq' : t.ipc e = some (.ep q')) : q = q' :=
  Ipc.ep.inj (Option.some.inj (hq.symm.trans (hipc.trans hq')))

theorem nt_eq {s t : KState} {e : Nat} {w w' : Nat} {ws ws' : List Nat} (hipc : s.ipc e = t.ipc e)
    (hq : s.ipc e = some (.ntfn w ws)) (hq' : t.ipc e = some (.ntfn w' ws')) : w = w' ∧ ws = ws' := by
  have := Option.some.inj (hq.symm.trans (hipc.trans hq'))
  exact ⟨(Ipc.ntfn.inj this).1, (Ipc.ntfn.inj this).2⟩

theorem actor_cap (cfg : Cfg) (s t : KState) (x0 a : Nat) (c c' : Cap)
    (h2 : ∀ x : SlotRef, cfg.fl (cfg.domT x.1) (cfg.domT x0) → s.slots x = t.slots x)
    (hsl : s.slots (x0, a) = some c) (hsl' : t.slots (x0, a) = some c') : c = c' :=
  Option.some.inj (hsl.symm.trans ((h2 (x0, a) (cfg.refl _)).trans hsl'))

theorem sc (cfg : Cfg) (e : Ev) (s s' t t' : KState) (u : Nat) (hs : nstep cfg e s s')
    (ht : nstep cfg e t t') (hf : cfg.fl (domE cfg e) u) (h1 : eqvC cfg u s t)
    (h2 : eqvC cfg (domE cfg e) s t) : eqvC cfg u s' t' := by
  obtain ⟨hIs, hCs, hss⟩ := hs
  obtain ⟨hIt, hCt, htt⟩ := ht
  cases e with
  | fault x0 f =>
    exact NIFault.sc cfg (.fault x0 f) s s' t t' u ⟨hIs, compliant_restrict cfg s hCs, hss⟩
      ⟨hIt, compliant_restrict cfg t hCt, htt⟩ hf h1 h2
  | reply x0 k =>
    exact NIFault.sc cfg (.reply x0 k) s s' t t' u ⟨hIs, compliant_restrict cfg s hCs, hss⟩
      ⟨hIt, compliant_restrict cfg t hCt, htt⟩ hf h1 h2
  | irq n =>
    exact NIFault.sc cfg (.irq n) s s' t t' u ⟨hIs, compliant_restrict cfg s hCs, hss⟩
      ⟨hIt, compliant_restrict cfg t hCt, htt⟩ hf h1 h2
  | send x0 a v =>
    simp only [Ev.toE] at hss htt
    simp only [domE] at h2 hf
    cases hss with
    | @sendRecvr _ _ _ _ c r rs thr hcur hsl hk hw hq hr hb =>
      cases htt with
      | @sendRecvr _ _ _ _ c' r' rs' thr' hcur' hsl' hk' hw' hq' hr' hb' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inl hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hqq := ep_q_eq hipc hq hq'
        obtain ⟨hrr, hrs⟩ := List.cons.inj hqq
        subst hrr; subst hrs
        have hr3 := hCs.2.2 r thr c.obj hr (Or.inr (Or.inr hb))
        have hthr : s.threads r = t.threads r := h2.2.1 r (cfg.trans _ _ _ hr3.1 hcap.2)
        exact ⟨h1.1, thr_set_sc cfg s t r _ u h1.2.1 (fun _ => hthr),
          ipc_upd_sc cfg s t c.obj _ _ u h1.2.2.1 (fun _ => rfl), h1.2.2.2.1, h1.2.2.2.2⟩
      | @sendBlock _ _ _ _ c' q' hcur' hsl' hk' hw' hq' hall' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inl hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hqq := ep_q_eq hipc hq hq'
        subst hqq
        have hr3 := hCs.2.2 r thr c.obj hr (Or.inr (Or.inr hb))
        have hthr : s.threads r = t.threads r := h2.2.1 r (cfg.trans _ _ _ hr3.1 hcap.2)
        obtain ⟨th'', hth'', hst''⟩ := hall' r (by simp)
        rw [← hthr, hr] at hth''
        have := Option.some.inj hth''
        subst this
        rw [hb] at hst''
        cases hst''
    | @sendBlock _ _ _ _ c q hcur hsl hk hw hq hall =>
      cases htt with
      | @sendRecvr _ _ _ _ c' r' rs' thr' hcur' hsl' hk' hw' hq' hr' hb' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inl hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hqq := ep_q_eq hipc hq hq'
        subst hqq
        have hr3 := hCt.2.2 r' thr' c.obj hr' (Or.inr (Or.inr hb'))
        have hthr : s.threads r' = t.threads r' := h2.2.1 r' (cfg.trans _ _ _ hr3.1 hcap.2)
        obtain ⟨th'', hth'', hst''⟩ := hall r' (by simp)
        rw [hthr, hr'] at hth''
        have := Option.some.inj hth''
        subst this
        rw [hb'] at hst''
        cases hst''
      | @sendBlock _ _ _ _ c' q' hcur' hsl' hk' hw' hq' hall' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inl hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hqq := ep_q_eq hipc hq hq'
        subst hqq
        exact ⟨curView_none_sc cfg u h1.1 rfl rfl rfl rfl rfl rfl,
          thr_set_sc cfg s t x0 _ u h1.2.1 (fun _ => h2.2.1 x0 (cfg.refl _)),
          ipc_upd_sc cfg s t c.obj _ _ u h1.2.2.1 (fun _ => rfl), h1.2.2.2.1, h1.2.2.2.2⟩
  | recv x0 a =>
    simp only [Ev.toE] at hss htt
    simp only [domE] at h2 hf
    cases hss with
    | @recvSender _ _ _ c r rs thr hcur hsl hk hrd hq hr hb =>
      cases htt with
      | @recvSender _ _ _ c' r' rs' thr' hcur' hsl' hk' hrd' hq' hr' hb' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inl hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hqq := ep_q_eq hipc hq hq'
        obtain ⟨hrr, hrs⟩ := List.cons.inj hqq
        subst hrr; subst hrs
        have hr3 := hCs.2.2 r thr c.obj hr (Or.inr (Or.inl hb))
        have hthr : s.threads r = t.threads r := h2.2.1 r (cfg.trans _ _ _ hr3.1 hcap.2)
        have hthr2 : thr = thr' := by
          rw [hr, hr'] at hthr; exact Option.some.inj hthr
        subst hthr2
        have inner := thr_set_sc cfg s t r (fun th => { th with st := .ready }) u h1.2.1 (fun _ => hthr)
        exact ⟨h1.1, thr_set_sc cfg _ _ x0 _ u inner (fun hx => inner x0 hx),
          ipc_upd_sc cfg s t c.obj _ _ u h1.2.2.1 (fun _ => rfl), h1.2.2.2.1, h1.2.2.2.2⟩
      | @recvBlock _ _ _ c' q' hcur' hsl' hk' hrd' hq' hall' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inl hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hqq := ep_q_eq hipc hq hq'
        subst hqq
        have hr3 := hCs.2.2 r thr c.obj hr (Or.inr (Or.inl hb))
        have hthr : s.threads r = t.threads r := h2.2.1 r (cfg.trans _ _ _ hr3.1 hcap.2)
        obtain ⟨th'', hth'', hst''⟩ := hall' r (by simp)
        rw [← hthr, hr] at hth''
        have := Option.some.inj hth''
        subst this
        rw [hb] at hst''
        cases hst''
    | @recvBlock _ _ _ c q hcur hsl hk hrd hq hall =>
      cases htt with
      | @recvSender _ _ _ c' r' rs' thr' hcur' hsl' hk' hrd' hq' hr' hb' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inl hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hqq := ep_q_eq hipc hq hq'
        subst hqq
        have hr3 := hCt.2.2 r' thr' c.obj hr' (Or.inr (Or.inl hb'))
        have hthr : s.threads r' = t.threads r' := h2.2.1 r' (cfg.trans _ _ _ hr3.1 hcap.2)
        obtain ⟨th'', hth'', hst''⟩ := hall r' (by simp)
        rw [hthr, hr'] at hth''
        have := Option.some.inj hth''
        subst this
        rw [hb'] at hst''
        cases hst''
      | @recvBlock _ _ _ c' q' hcur' hsl' hk' hrd' hq' hall' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inl hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hqq := ep_q_eq hipc hq hq'
        subst hqq
        exact ⟨curView_none_sc cfg u h1.1 rfl rfl rfl rfl rfl rfl,
          thr_set_sc cfg s t x0 _ u h1.2.1 (fun _ => h2.2.1 x0 (cfg.refl _)),
          ipc_upd_sc cfg s t c.obj _ _ u h1.2.2.1 (fun _ => rfl), h1.2.2.2.1, h1.2.2.2.2⟩
  | signal x0 a =>
    simp only [Ev.toE] at hss htt
    simp only [domE] at h2 hf
    cases hss with
    | @signal _ _ _ c hcur hsl hk hw =>
      cases htt with
      | @signal _ _ _ c' hcur' hsl' hk' hw' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inr hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        refine doSignal_sc cfg s t c.obj u h1 hipc ?_
        intro r w rs hq
        obtain ⟨th, hth, hst⟩ := hIs.ipc.nt_mem c.obj w (r :: rs) r hq (by simp)
        have hc3 := hCs.2.2 r th c.obj hth (Or.inl hst)
        exact h2.2.1 r (cfg.trans _ _ _ hc3.1 hcap.2)
  | wait x0 a =>
    simp only [Ev.toE] at hss htt
    simp only [domE] at h2 hf
    cases hss with
    | @waitLatched _ _ _ c w hcur hsl hk hrd hq hw =>
      cases htt with
      | @waitLatched _ _ _ c' w' hcur' hsl' hk' hrd' hq' hw' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inr hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hww := (nt_eq hipc hq hq').1
        subst hww
        exact ⟨h1.1, thr_set_sc cfg s t x0 _ u h1.2.1 (fun _ => h2.2.1 x0 (cfg.refl _)),
          ipc_upd_sc cfg s t c.obj _ _ u h1.2.2.1 (fun _ => rfl), h1.2.2.2.1, h1.2.2.2.2⟩
      | @waitBlock _ _ _ c' ws' hcur' hsl' hk' hrd' hq' hall' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inr hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        exact absurd (nt_eq hipc hq hq').1 hw
    | @waitBlock _ _ _ c ws hcur hsl hk hrd hq hall =>
      cases htt with
      | @waitLatched _ _ _ c' w' hcur' hsl' hk' hrd' hq' hw' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inr hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        exact absurd (nt_eq hipc hq hq').1.symm hw'
      | @waitBlock _ _ _ c' ws' hcur' hsl' hk' hrd' hq' hall' =>
        have hcc := actor_cap cfg s t x0 a c c' h2.2.2.2.1 hsl hsl'
        subst hcc
        have hcap := (hCs.1 x0 a c hsl).2 (Or.inr hk)
        have hipc : s.ipc c.obj = t.ipc c.obj := h2.2.2.1 c.obj hcap.2
        have hws := (nt_eq hipc hq hq').2
        subst hws
        exact ⟨curView_none_sc cfg u h1.1 rfl rfl rfl rfl rfl rfl,
          thr_set_sc cfg s t x0 _ u h1.2.1 (fun _ => h2.2.1 x0 (cfg.refl _)),
          ipc_upd_sc cfg s t c.obj _ _ u h1.2.2.1 (fun _ => rfl), h1.2.2.2.1, h1.2.2.2.2⟩

end Synthyrion.NIComb

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIFault
/-!
# A6 over the kernel `Step`, part 2: local respect and step consistency for fault / reply / IRQ
-/
namespace Synthyrion.NIFault
open Synthyrion.Spec Synthyrion.InfoFlow Classical

/-- Signalling changes only the notification `b` and its first waiter. -/
theorem doSignal_lr (cfg : Cfg) (s : KState) (b u : Nat) (hnb : ¬ cfg.fl (cfg.domN b) u)
    (hr : ∀ r w rs, s.ipc b = some (.ntfn w (r :: rs)) → ¬ cfg.fl (cfg.domT r) u) :
    eqvC cfg u s (s.doSignal b) := by
  unfold KState.doSignal
  cases hq : s.ipc b with
  | none => simp only [hq]; exact eqvC_refl cfg u s
  | some o =>
    cases o with
    | ep q => simp only [hq]; exact eqvC_refl cfg u s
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

theorem doSignal_sc (cfg : Cfg) (s t : KState) (b u : Nat) (h1 : eqvC cfg u s t)
    (hipc : s.ipc b = t.ipc b)
    (hthr : ∀ r w rs, s.ipc b = some (.ntfn w (r :: rs)) → s.threads r = t.threads r) :
    eqvC cfg u (s.doSignal b) (t.doSignal b) := by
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
        have hth := hthr r w rs hq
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

theorem lr (cfg : Cfg) (e : Ev) (s s' : KState) (u : Nat) (h : nstep cfg e s s')
    (hn : ¬ cfg.fl (domE cfg e) u) : eqvC cfg u s s' := by
  obtain ⟨hI, hC, hs⟩ := h
  cases e with
  | fault t f =>
    simp only [Ev.toE] at hs
    cases hs with
    | fault hcur =>
      simp only [domE] at hn
      refine ⟨?_, ?_, fun n _ => rfl, fun x _ => rfl, fun n _ => rfl⟩
      · simp [curView, hcur, hn]
      · intro x hx
        have : x ≠ t := fun e => hn (e ▸ hx)
        exact (setThread_ne _ this).symm
  | reply t k =>
    simp only [Ev.toE] at hs
    cases hs with
    | @faultReply _ _ _ c tt fl hcur hsl hk hw htt hf =>
      simp only [domE] at hn
      have hb := hC.1 t k c hsl hk
      refine ⟨rfl, ?_, fun n _ => rfl, fun x _ => rfl, fun n _ => rfl⟩
      intro x hx
      have : x ≠ c.obj := fun e => hn (cfg.trans _ _ _ hb.1 (e ▸ hx))
      exact (setThread_ne _ this).symm
  | irq n =>
    simp only [Ev.toE] at hs
    cases hs with
    | @irq _ _ b hb =>
      simp only [domE] at hn
      have hC2 := hC.2.1 n b hb
      have hnb : ¬ cfg.fl (cfg.domN b) u := fun hh => hn (cfg.trans _ _ _ hC2.1 hh)
      refine doSignal_lr cfg s b u hnb ?_
      intro r w rs hq hru
      obtain ⟨th, hth, hst⟩ := hI.ipc.nt_mem b w (r :: rs) r hq (by simp)
      have hc3 := hC.2.2 r th b hth hst
      exact hn (cfg.trans _ _ _ hC2.1 (cfg.trans _ _ _ hc3.2 hru))

theorem sc (cfg : Cfg) (e : Ev) (s s' t t' : KState) (u : Nat) (hs : nstep cfg e s s')
    (ht : nstep cfg e t t') (hf : cfg.fl (domE cfg e) u) (h1 : eqvC cfg u s t)
    (h2 : eqvC cfg (domE cfg e) s t) : eqvC cfg u s' t' := by
  obtain ⟨hIs, hCs, hss⟩ := hs
  obtain ⟨hIt, hCt, htt⟩ := ht
  cases e with
  | fault t0 f =>
    simp only [Ev.toE] at hss htt
    cases hss with
    | fault hc1 =>
      cases htt with
      | fault hc2 =>
        simp only [domE] at h2
        have hd : s.curDom = t.curDom := by simpa [curView] using congrArg Prod.fst h1.1
        have hn : s.domNext = t.domNext := by simpa [curView] using congrArg (fun p => p.2.1) h1.1
        refine ⟨by simp [curView, hd, hn], fun x hx => ?_, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
        by_cases e : x = t0
        · subst e
          exact setThread_threads_eq s t x _ (h2.2.1 x (cfg.refl _))
        · show (s.setThread t0 _).threads x = (t.setThread t0 _).threads x
          rw [setThread_ne _ e, setThread_ne _ e]; exact h1.2.1 x hx
  | reply t0 k =>
    simp only [Ev.toE] at hss htt
    cases hss with
    | @faultReply _ _ _ c tt fl hc1 hsl hk hw hth hf1 =>
      cases htt with
      | @faultReply _ _ _ c' tt' fl' hc2 hsl' hk' hw' hth' hf2 =>
        simp only [domE] at h2
        have hslot := h2.2.2.2.1 (t0, k) (cfg.refl _)
        rw [hsl, hsl'] at hslot
        have hcc : c = c' := Option.some.inj hslot
        subst hcc
        have hb := hCs.1 t0 k c hsl hk
        have hthr : s.threads c.obj = t.threads c.obj := h2.2.1 c.obj hb.2
        refine ⟨h1.1, fun x hx => ?_, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
        by_cases e : x = c.obj
        · rw [e]
          exact setThread_threads_eq s t c.obj _ hthr
        · show (s.setThread c.obj _).threads x = (t.setThread c.obj _).threads x
          rw [setThread_ne _ e, setThread_ne _ e]; exact h1.2.1 x hx
  | irq n =>
    simp only [Ev.toE] at hss htt
    cases hss with
    | @irq _ _ b hb =>
      cases htt with
      | @irq _ _ b' hb' =>
        simp only [domE] at h2
        have hbb := h2.2.2.2.2 n (cfg.refl _)
        rw [hb, hb'] at hbb
        have hbe : b = b' := Option.some.inj hbb
        subst hbe
        have hC2 := hCs.2.1 n b hb
        have hipc : s.ipc b = t.ipc b := h2.2.2.1 b hC2.2
        refine doSignal_sc cfg s t b u h1 hipc ?_
        intro r w rs hq
        obtain ⟨th, hth, hst⟩ := hIs.ipc.nt_mem b w (r :: rs) r hq (by simp)
        have hc3 := hCs.2.2 r th b hth hst
        exact h2.2.1 r (cfg.trans _ _ _ hc3.1 hC2.2)

/-- The kernel restricted to fault / reply / IRQ events, as a non-interference system. -/
noncomputable def sys (cfg : Cfg) : NISys where
  S := KState
  E := Ev
  D := Nat
  step := nstep cfg
  dom := domE cfg
  flow := cfg.fl
  eqv := eqvC cfg
  flow_refl := cfg.refl
  flow_trans := cfg.trans
  eqv_refl := eqvC_refl cfg
  eqv_symm := eqvC_symm cfg
  eqv_trans := eqvC_trans cfg
  local_respect := lr cfg
  step_consistent := fun e s s' t t' d hs ht hf h1 h2 => sc cfg e s s' t t' d hs ht hf h1 h2

/-- **Non-interference of fault, fault-reply and IRQ delivery over the real kernel `Step`.** -/
theorem fault_irq_ni (cfg : Cfg) (d : Nat) (α β : List Ev) (s t s' t' : KState)
    (hα : (sys cfg).Run α s s') (hβ : (sys cfg).Run β t t')
    (hp : (sys cfg).purge d α = (sys cfg).purge d β)
    (hst : ∀ u, cfg.fl u d → eqvC cfg u s t) : eqvC cfg d s' t' :=
  (sys cfg).ni d α β s t s' t' hα hβ hp hst

end Synthyrion.NIFault

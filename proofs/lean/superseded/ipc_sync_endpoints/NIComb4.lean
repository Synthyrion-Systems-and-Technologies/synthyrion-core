-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIComb3
import Synthyrion.Spec.Integrity
/-!
# Combined A6 system, part 4: the policy is preserved by every event, and the theorem

`compliantC_step` shows `CompliantC` and `Inv` hold in the state after every event of the combined
system, so a run of `nstep` never gets stuck on the policy premise: the non-interference theorem is
about real, non-empty executions, not about an empty relation.
-/
namespace Synthyrion.NIComb
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.NIFault Classical

/-- `th` is blocked on object `e` (as sender, receiver or notification waiter). -/
def Blk (st : TState) (e : Nat) : Prop :=
  st = .blockedNtfn e ∨ st = .blockedSend e ∨ st = .blockedRecv e

/-- The third clause of `CompliantC`: every blocked thread is linked both ways to what it waits on. -/
def Blk3 (cfg : Cfg) (s : KState) : Prop :=
  ∀ r th e, s.threads r = some th → Blk th.st e →
    cfg.fl (cfg.domT r) (cfg.domN e) ∧ cfg.fl (cfg.domN e) (cfg.domT r)

theorem blk3_set (cfg : Cfg) (s : KState) (h : Blk3 cfg s) (x : Nat) (g : Thread → Thread)
    (hg : ∀ th e, Blk (g th).st e → Blk th.st e) : Blk3 cfg (s.setThread x g) := by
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

theorem blk3_block (cfg : Cfg) (s : KState) (h : Blk3 cfg s) (x : Nat) (g : Thread → Thread) (e0 : Nat)
    (hg : ∀ th e, Blk (g th).st e → Blk th.st e ∨ e = e0)
    (hlink : cfg.fl (cfg.domT x) (cfg.domN e0) ∧ cfg.fl (cfg.domN e0) (cfg.domT x)) :
    Blk3 cfg (s.setThread x g) := by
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

theorem blk3_doSignal (cfg : Cfg) (s : KState) (h : Blk3 cfg s) (n : Nat) : Blk3 cfg (s.doSignal n) := by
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
        exact blk3_set cfg s h r _ (fun th e hb => by
          rcases hb with hb | hb | hb <;> simp at hb)

theorem compliantC_step (cfg : Cfg) (e : Ev) (s s' : KState) (hI : Inv s) (hC : CompliantC cfg s)
    (hs : Step e.toE s s') : CompliantC cfg s' := by
  have hB : Blk3 cfg s := fun r th e' hr hb => hC.2.2 r th e' hr hb
  cases e with
  | fault t f =>
    simp only [Ev.toE] at hs
    cases hs with
    | fault hcur =>
      exact ⟨hC.1, hC.2.1, blk3_set cfg s hB t _ (fun th e' hb => by
        rcases hb with hb | hb | hb <;> simp at hb)⟩
  | reply t k =>
    simp only [Ev.toE] at hs
    cases hs with
    | faultReply hcur hsl hk hw htt hf =>
      exact ⟨hC.1, hC.2.1, blk3_set cfg s hB _ _ (fun th e' hb => by
        rcases hb with hb | hb | hb <;> simp at hb)⟩
  | irq n =>
    simp only [Ev.toE] at hs
    cases hs with
    | @irq _ _ b hb =>
      have hf := doSignal_frame s b
      exact ⟨fun t i c hc => by rw [hf.1] at hc; exact hC.1 t i c hc,
        fun m b' hb' => by rw [hf.2.2.2.2] at hb'; exact hC.2.1 m b' hb',
        blk3_doSignal cfg s hB _⟩
  | send t a v =>
    simp only [Ev.toE] at hs
    cases hs with
    | sendRecvr hcur hsl hk hw hq hr hb =>
      exact ⟨hC.1, hC.2.1, blk3_set cfg s hB _ _ (fun th e' hb' => by
        rcases hb' with hb' | hb' | hb' <;> simp at hb')⟩
    | @sendBlock _ _ _ _ c q hcur hsl hk hw hq hall =>
      have hcap := (hC.1 t a c hsl).2 (Or.inl hk)
      exact ⟨hC.1, hC.2.1, blk3_block cfg s hB t _ c.obj (fun th e' hb' => by
        rcases hb' with hb' | hb' | hb'
        · simp at hb'
        · right; exact Eq.symm (by simpa using hb')
        · simp at hb') hcap⟩
  | recv t a =>
    simp only [Ev.toE] at hs
    cases hs with
    | recvSender hcur hsl hk hrd hq hr hb =>
      exact ⟨hC.1, hC.2.1, blk3_set cfg _ (blk3_set cfg s hB _ _ (fun th e' hb' => by
        rcases hb' with hb' | hb' | hb' <;> simp at hb')) t _ (fun th e' hb' => hb')⟩
    | @recvBlock _ _ _ c q hcur hsl hk hrd hq hall =>
      have hcap := (hC.1 t a c hsl).2 (Or.inl hk)
      exact ⟨hC.1, hC.2.1, blk3_block cfg s hB t _ c.obj (fun th e' hb' => by
        rcases hb' with hb' | hb' | hb'
        · simp at hb'
        · simp at hb'
        · right; exact Eq.symm (by simpa using hb')) hcap⟩
  | signal t a =>
    simp only [Ev.toE] at hs
    cases hs with
    | @signal _ _ _ c hcur hsl hk hw =>
      have hf := doSignal_frame s c.obj
      exact ⟨fun t' i c hc => by rw [hf.1] at hc; exact hC.1 t' i c hc,
        fun m b' hb' => by rw [hf.2.2.2.2] at hb'; exact hC.2.1 m b' hb',
        blk3_doSignal cfg s hB _⟩
  | wait t a =>
    simp only [Ev.toE] at hs
    cases hs with
    | waitLatched hcur hsl hk hrd hq hw =>
      exact ⟨hC.1, hC.2.1, blk3_set cfg s hB t _ (fun th e' hb' => hb')⟩
    | @waitBlock _ _ _ c ws hcur hsl hk hrd hq hall =>
      have hcap := (hC.1 t a c hsl).2 (Or.inr hk)
      exact ⟨hC.1, hC.2.1, blk3_block cfg s hB t _ c.obj (fun th e' hb' => by
        rcases hb' with hb' | hb' | hb'
        · right; exact Eq.symm (by simpa using hb')
        · simp at hb'
        · simp at hb') hcap⟩

/-- Every event of the combined system, taken from a good state, lands in a good state. -/
theorem nstep_good (cfg : Cfg) (e : Ev) (s s' : KState) (h : nstep cfg e s s') :
    Inv s' ∧ CompliantC cfg s' :=
  ⟨inv_step h.2.2 h.1, compliantC_step cfg e s s' h.1 h.2.1 h.2.2⟩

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

/-- **Non-interference of the combined system** (fault, fault-reply, IRQ, send, recv, signal, wait)
over the real kernel `Step`. -/
theorem combined_ni (cfg : Cfg) (d : Nat) (α β : List Ev) (s t s' t' : KState)
    (hα : (sys cfg).Run α s s') (hβ : (sys cfg).Run β t t')
    (hp : (sys cfg).purge d α = (sys cfg).purge d β)
    (hst : ∀ u, cfg.fl u d → eqvC cfg u s t) : eqvC cfg d s' t' :=
  (sys cfg).ni d α β s t s' t' hα hβ hp hst

end Synthyrion.NIComb

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE
/-!
# Synchronous endpoints, part 2: the notification / fault / scheduler events keep every endpoint
queue and every blocked-on-endpoint record, so lifting them to `eqvE` is mechanical.
-/
namespace Synthyrion.NIE
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Synthyrion.NIX Classical

/-- Blocked on an endpoint (as sender or receiver). -/
def EpBlk (st : TState) (e : Nat) : Prop := st = .blockedSend e ∨ st = .blockedRecv e

def NBE (st : TState) : Prop := ∀ e, ¬ EpBlk st e

/-- Thread records: those blocked on an endpoint are identical before and after. -/
def ThrKeeps (s s' : KState) : Prop :=
  (∀ x th e, s.threads x = some th → EpBlk th.st e → s'.threads x = some th) ∧
  (∀ x th e, s'.threads x = some th → EpBlk th.st e → s.threads x = some th)

def Keeps (s s' : KState) : Prop :=
  s'.slots = s.slots ∧ (∀ e q, s.ipc e = some (.ep q) → s'.ipc e = s.ipc e) ∧ ThrKeeps s s'

theorem thrKeeps_refl (s : KState) : ThrKeeps s s := ⟨fun _ _ _ h _ => h, fun _ _ _ h _ => h⟩

theorem thrKeeps_trans {s m s' : KState} (h1 : ThrKeeps s m) (h2 : ThrKeeps m s') : ThrKeeps s s' :=
  ⟨fun x th e h hb => h2.1 x th e (h1.1 x th e h hb) hb,
   fun x th e h hb => h1.2 x th e (h2.2 x th e h hb) hb⟩

theorem thrKeeps_cast {s s2 s' : KState} (h : ThrKeeps s s2) (e : s'.threads = s2.threads) :
    ThrKeeps s s' :=
  ⟨fun x th e' hx hb => by rw [e]; exact h.1 x th e' hx hb,
   fun x th e' hx hb => h.2 x th e' (by rw [← e]; exact hx) hb⟩

theorem thrKeeps_set (s : KState) (z : Nat) (g : Thread → Thread)
    (hz : ∀ th, s.threads z = some th → NBE th.st) (hg : ∀ th, s.threads z = some th → NBE (g th).st) :
    ThrKeeps s (s.setThread z g) := by
  constructor
  · intro x th e hx hb
    by_cases e' : x = z
    · subst e'; exact absurd hb (hz th hx e)
    · rw [setThread_ne _ e']; exact hx
  · intro x th e hx hb
    by_cases e' : x = z
    · subst e'
      rw [KState.setThread] at hx
      simp only [if_true] at hx
      cases hs : s.threads x with
      | none => rw [hs] at hx; simp at hx
      | some th0 =>
        rw [hs] at hx
        simp at hx
        subst hx
        exact absurd hb (hg th0 hs e)
    · rw [setThread_ne _ e'] at hx; exact hx

theorem thrKeeps_doSignal (s : KState) (hI : Inv s) (n : Nat) : ThrKeeps s (s.doSignal n) := by
  unfold KState.doSignal
  cases hq : s.ipc n with
  | none => simp only [hq]; exact thrKeeps_refl s
  | some o =>
    cases o with
    | ep q => simp only [hq]; exact thrKeeps_refl s
    | ntfn w ws =>
      cases ws with
      | nil => simp only [hq]; exact thrKeeps_refl s
      | cons r rs =>
        simp only [hq]
        refine thrKeeps_cast (thrKeeps_set s r _ ?_ (fun th _ e hb => by rcases hb with hb | hb <;> simp at hb)) rfl
        intro th hth e hb
        obtain ⟨th', hth', hst⟩ := hI.ipc.nt_mem n w (r :: rs) r hq (by simp)
        rw [hth] at hth'
        have := Option.some.inj hth'
        subst this
        rcases hb with hb | hb <;> rw [hst] at hb <;> simp at hb

theorem ipc_ep_doSignal (s : KState) (n e : Nat) (q : List Nat) (h : s.ipc e = some (.ep q)) :
    (s.doSignal n).ipc e = s.ipc e := by
  unfold KState.doSignal
  cases hq : s.ipc n with
  | none => simp only [hq]
  | some o =>
    cases o with
    | ep q' => simp only [hq]
    | ntfn w ws =>
      have hne : e ≠ n := by
        intro hh; subst hh; rw [h] at hq; cases hq
      cases ws with
      | nil => simp only [hq]; exact upd_other _ _ _ _ hne
      | cons r rs => simp only [hq]; exact upd_other _ _ _ _ hne

theorem keeps_preempt (s : KState) (hI : Inv s) : ThrKeeps s s.preempt := by
  unfold KState.preempt
  split
  · rename_i c hc
    obtain ⟨th, hth, hrun⟩ := hI.sched.cur_running c hc
    exact thrKeeps_cast (thrKeeps_set s c _ (fun th' h' e hb => by
        rw [hth] at h'; have := Option.some.inj h'; subst this
        rcases hb with hb | hb <;> rw [hrun] at hb <;> simp at hb)
      (fun th _ e hb => by rcases hb with hb | hb <;> simp at hb)) rfl
  · exact thrKeeps_refl s

/-- The events of the notification / fault / scheduler system keep every endpoint object, every blocked-on-endpoint
thread record and the capability slots. -/
theorem old_keeps (e0 : EvX) (s s' : KState) (hI : Inv s) (hs : Step e0.toE s s') (hx : extraX e0 s s') :
    Keeps s s' := by
  cases e0 with
  | signal t a =>
    simp only [EvX.toE] at hs
    cases hs with
    | @signal _ _ _ c hcur hsl hk hw =>
      exact ⟨(doSignal_frame s c.obj).1, fun e q h => ipc_ep_doSignal s c.obj e q h,
        thrKeeps_doSignal s hI c.obj⟩
  | irq n =>
    simp only [EvX.toE] at hs
    cases hs with
    | @irq _ _ b hb =>
      exact ⟨(doSignal_frame s b).1, fun e q h => ipc_ep_doSignal s b e q h, thrKeeps_doSignal s hI b⟩
  | fault t f =>
    simp only [EvX.toE] at hs
    cases hs with
    | fault hcur =>
      obtain ⟨th, hth, hrun⟩ := hI.sched.cur_running t hcur
      exact ⟨rfl, fun e q h => rfl, thrKeeps_cast (thrKeeps_set s t _ (fun th' h' e hb => by
          rw [hth] at h'; have := Option.some.inj h'; subst this
          rcases hb with hb | hb <;> rw [hrun] at hb <;> simp at hb)
        (fun th _ e hb => by rcases hb with hb | hb <;> simp at hb)) rfl⟩
  | reply t k =>
    simp only [EvX.toE] at hs
    cases hs with
    | @faultReply _ _ _ c tt fl hcur hsl hk hw htt hf =>
      exact ⟨rfl, fun e q h => rfl, thrKeeps_cast (thrKeeps_set s c.obj _ (fun th' h' e hb => by
          rw [htt] at h'; have := Option.some.inj h'; subst this
          rcases hb with hb | hb <;> rw [hf] at hb <;> simp at hb)
        (fun th _ e hb => by rcases hb with hb | hb <;> simp at hb)) rfl⟩
  | wait t a =>
    simp only [EvX.toE] at hs
    cases hs with
    | @waitLatched _ _ _ c w hcur hsl hk hrd hq hw =>
      obtain ⟨th, hth, hrun⟩ := hI.sched.cur_running t hcur
      refine ⟨rfl, fun e q h => ?_, thrKeeps_cast (thrKeeps_set s t _ (fun th' h' e hb => by
          rw [hth] at h'; have := Option.some.inj h'; subst this
          rcases hb with hb | hb <;> rw [hrun] at hb <;> simp at hb)
        (fun th h0 e hb => by
          rw [hth] at h0; have := Option.some.inj h0; subst this
          rcases hb with hb | hb <;> simp at hb <;> rw [hrun] at hb <;> simp at hb)) rfl⟩
      have hne : e ≠ c.obj := by intro hh; subst hh; rw [h] at hq; cases hq
      exact upd_other _ _ _ _ hne
    | @waitBlock _ _ _ c ws hcur hsl hk hrd hq hall =>
      obtain ⟨th, hth, hrun⟩ := hI.sched.cur_running t hcur
      refine ⟨rfl, fun e q h => ?_, thrKeeps_cast (thrKeeps_set s t _ (fun th' h' e hb => by
          rw [hth] at h'; have := Option.some.inj h'; subst this
          rcases hb with hb | hb <;> rw [hrun] at hb <;> simp at hb)
        (fun th h0 e hb => by
          rw [hth] at h0; have := Option.some.inj h0; subst this
          rcases hb with hb | hb <;> simp at hb <;> rw [hrun] at hb <;> simp at hb)) rfl⟩
      have hne : e ≠ c.obj := by intro hh; subst hh; rw [h] at hq; cases hq
      exact upd_other _ _ _ _ hne
  | sched d u =>
    obtain ⟨hd, hcu⟩ := hx
    obtain ⟨tu, htu, hrdy, hdom, hth⟩ := sched_shape hs hcu
    have fs := sched_fields hs
    refine ⟨fs.2.1, fun e q h => by rw [fs.1], thrKeeps_cast (thrKeeps_trans (keeps_preempt s hI)
      (thrKeeps_set _ u runG (fun th' h' e hb => by
        rw [htu] at h'; have := Option.some.inj h'; subst this
        rcases hb with hb | hb <;> rw [hrdy] at hb <;> simp at hb)
        (fun th _ e hb => by rcases hb with hb | hb <;> simp [runG] at hb))) hth⟩
  | idle d =>
    obtain ⟨hd, hcu⟩ := hx
    have fs := sched_fields hs
    have hth := idle_shape hs hcu
    exact ⟨fs.2.1, fun e q h => by rw [fs.1], thrKeeps_cast (keeps_preempt s hI) hth⟩
  | domTick =>
    obtain ⟨a, b, c, d, e⟩ := preempt_fields s
    cases hs with
    | domTick => exact ⟨b, fun e' q h => by show s.preempt.ipc e' = s.ipc e'; rw [a], thrKeeps_cast (keeps_preempt s hI) rfl⟩

end Synthyrion.NIE

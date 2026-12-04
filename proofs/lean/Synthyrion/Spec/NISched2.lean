-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NISched
/-!
# Domain scheduler in the combined system, part 2: events, local respect, step consistency
-/
namespace Synthyrion.NISched
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.NIFault Synthyrion.NIComb Classical

inductive Ev2
  | old (e : NIComb.Ev)
  | sched (d u : Nat)
  | idle (d : Nat)
  | domTick

def Ev2.toE : Ev2 → Event
  | .old e => e.toE
  | .sched _ _ => .sched
  | .idle _ => .sched
  | .domTick => .domTick

def domE2 (cfg : Cfg) : Ev2 → Nat
  | .old e => NIComb.domE cfg e
  | .sched d _ => d
  | .idle d => d
  | .domTick => cfg.kdom

def extra : Ev2 → KState → KState → Prop
  | .old _, _, _ => True
  | .sched d u, s, s' => s.curDom = d ∧ s'.cur = some u
  | .idle d, s, s' => s.curDom = d ∧ s'.cur = none
  | .domTick, _, _ => True

def nstep2 (cfg : Cfg) (e : Ev2) (s s' : KState) : Prop :=
  Inv s ∧ CompliantD cfg s ∧ Step e.toE s s' ∧ extra e s s'

/-! ### The running thread belongs to the running domain -/

theorem cur_dom_eq (cfg : Cfg) (s : KState) (hI : Inv s) (hD : DomOK cfg s) (hCD : CurDomOK s)
    (c : Nat) (hc : s.cur = some c) : cfg.domT c = s.curDom := by
  obtain ⟨th, hth, _⟩ := hI.sched.cur_running c hc
  rw [← hD c th hth]
  exact hCD c th hc hth

theorem cur_eq_of_view (cfg : Cfg) (d : Nat) (s t : KState) (hIs : Inv s) (hIt : Inv t)
    (hDs : DomOK cfg s) (hDt : DomOK cfg t) (hCs : CurDomOK s) (hCt : CurDomOK t)
    (hds : s.curDom = d) (hdt : t.curDom = d) (hv : curView cfg d s = curView cfg d t) :
    s.cur = t.cur := by
  have h2 := congrArg (fun p => p.2.2) hv
  cases hs : s.cur with
  | none =>
    cases ht : t.cur with
    | none => rfl
    | some c' =>
      have hd' := cur_dom_eq cfg t hIt hDt hCt c' ht
      rw [hdt] at hd'
      simp only [curView, hs, ht, hd', cfg.refl, if_true] at h2
      simp at h2
  | some c =>
    have hd := cur_dom_eq cfg s hIs hDs hCs c hs
    rw [hds] at hd
    cases ht : t.cur with
    | none =>
      simp only [curView, hs, ht, hd, cfg.refl, if_true] at h2
      simp at h2
    | some c' =>
      have hd' := cur_dom_eq cfg t hIt hDt hCt c' ht
      rw [hdt] at hd'
      simp only [curView, hs, ht, hd, hd', cfg.refl, if_true] at h2
      rw [Option.some.inj h2]

theorem preempt_domNext (s : KState) : s.preempt.domNext = s.domNext := by
  unfold KState.preempt; split <;> rfl

theorem sched_fields {s s' : KState} (hs : Step .sched s s') :
    s'.ipc = s.ipc ∧ s'.slots = s.slots ∧ s'.irqBind = s.irqBind ∧ s'.curDom = s.curDom ∧
    s'.domNext = s.domNext := by
  obtain ⟨a, b, c, d, _⟩ := preempt_fields s
  have e := preempt_domNext s
  cases hs <;> exact ⟨a, b, c, d, e⟩

def runG : Thread → Thread := fun x => { x with st := .running }

theorem sched_shape {s s' : KState} {u : Nat} (hs : Step .sched s s') (hc : s'.cur = some u) :
    ∃ tu, s.preempt.threads u = some tu ∧ tu.st = .ready ∧ tu.dom = s.curDom ∧
      s'.threads = (s.preempt.setThread u runG).threads := by
  cases hs with
  | @schedule _ u1 tu htu hrdy hdom hbest =>
    have hu : u1 = u := by simpa using hc
    subst hu
    exact ⟨tu, htu, hrdy, hdom, rfl⟩
  | idle _ => rw [(preempt_fields s).2.2.2.2] at hc; cases hc

theorem idle_shape {s s' : KState} (hs : Step .sched s s') (hc : s'.cur = none) :
    s'.threads = s.preempt.threads := by
  cases hs with
  | schedule _ _ _ _ => exact absurd hc (by simp)
  | idle _ => rfl

theorem lr_sched (cfg : Cfg) (d u v : Nat) (s s' : KState) (hI : Inv s) (hC : CompliantD cfg s)
    (hs : Step .sched s s') (hd : s.curDom = d) (hcu : s'.cur = some u)
    (hn : ¬ cfg.fl d v) : eqvC cfg v s s' := by
  obtain ⟨_, hD, hCD⟩ := hC
  cases hs with
  | @schedule _ u' tu htu hrdy hdom hbest =>
    have hu : u' = u := by simpa using hcu
    subst hu
    obtain ⟨th, hth, hdm⟩ := preempt_thr_dom s u' tu htu
    have hdu : cfg.domT u' = d := by rw [← hD u' th hth, ← hdm, hdom, hd]
    have hnu : ¬ cfg.fl (cfg.domT u') v := by rw [hdu]; exact hn
    have hnc : ∀ c, s.cur = some c → ¬ cfg.fl (cfg.domT c) v := by
      intro c hc; rw [cur_dom_eq cfg s hI hD hCD c hc, hd]; exact hn
    obtain ⟨a, b, c, d', _⟩ := preempt_fields s
    refine ⟨?_, fun x hx => ?_, fun n _ => ?_, fun x _ => ?_, fun n _ => ?_⟩
    · cases hsc : s.cur with
      | none => simp [curView, hsc, hnu, d', preempt_domNext]
      | some c0 => simp [curView, hsc, hnu, hnc c0 hsc, d', preempt_domNext]
    · have hxu : x ≠ u' := fun e => hnu (e ▸ hx)
      show s.threads x = (s.preempt.setThread u' _).threads x
      rw [setThread_ne _ hxu, preempt_thr_ne s x (fun c hc e => hnc c hc (e ▸ hx))]
    · show s.ipc n = s.preempt.ipc n; rw [a]
    · show s.slots x = s.preempt.slots x; rw [b]
    · show s.irqBind n = s.preempt.irqBind n; rw [c]
  | idle _ => rw [(preempt_fields s).2.2.2.2] at hcu; cases hcu

theorem lr_idle (cfg : Cfg) (d v : Nat) (s s' : KState) (hI : Inv s) (hC : CompliantD cfg s)
    (hs : Step .sched s s') (hd : s.curDom = d) (hcu : s'.cur = none)
    (hn : ¬ cfg.fl d v) : eqvC cfg v s s' := by
  obtain ⟨_, hD, hCD⟩ := hC
  have hnc : ∀ c, s.cur = some c → ¬ cfg.fl (cfg.domT c) v := by
    intro c hc; rw [cur_dom_eq cfg s hI hD hCD c hc, hd]; exact hn
  obtain ⟨a, b, c, d', e'⟩ := preempt_fields s
  cases hs with
  | schedule _ _ _ _ => exact absurd hcu (by simp)
  | idle _ =>
    refine ⟨?_, fun x hx => ?_, fun n _ => ?_, fun x _ => ?_, fun n _ => ?_⟩
    · cases hsc : s.cur with
      | none => simp [curView, hsc, d', KState.preempt]
      | some c0 => simp [curView, hnc c0 hsc, hsc, d', KState.preempt]
    · exact (preempt_thr_ne s x (fun c hc e => hnc c hc (e ▸ hx))).symm
    · rw [a]
    · rw [b]
    · rw [c]

theorem lr2 (cfg : Cfg) (e : Ev2) (s s' : KState) (v : Nat) (h : nstep2 cfg e s s')
    (hn : ¬ cfg.fl (domE2 cfg e) v) : eqvC cfg v s s' := by
  obtain ⟨hI, hC, hs, hx⟩ := h
  cases e with
  | old e0 => exact NIComb.lr cfg e0 s s' v ⟨hI, hC.1, hs⟩ hn
  | sched d u => exact lr_sched cfg d u v s s' hI hC hs hx.1 hx.2 hn
  | idle d => exact lr_idle cfg d v s s' hI hC hs hx.1 hx.2 hn
  | domTick => exact absurd (cfg.kflow v) hn

end Synthyrion.NISched

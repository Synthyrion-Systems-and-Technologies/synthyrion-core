-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Integrity
/-!
# Reachable states, scheduling correctness (SCHED-PRIO-1) and the headline corollaries
-/
namespace Synthyrion.Spec
open Classical

/-- The empty kernel. (Boot establishes a richer start state; every reachable-state theorem below
holds from any state satisfying `Inv`, see `inv_reach_from`.) -/
def initState : KState where
  threads := fun _ => none
  ipc := fun _ => none
  data := fun _ _ => none
  aspaces := fun _ => none
  slots := fun _ => none
  parent := fun _ => none
  cur := none
  irqBind := fun _ => none
  curDom := 0
  domNext := fun d => d
  inbox := fun _ => []
  outstanding := fun _ => 0

theorem inv_init : Inv initState := by
  refine ⟨⟨?_, ?_, ⟨fun _ => 0, ?_⟩, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_⟩⟩ <;>
    intros <;> simp_all [initState]

inductive Reach (s0 : KState) : KState → Prop
  | refl : Reach s0 s0
  | step {e s s'} : Reach s0 s → Step e s s' → Reach s0 s'

/-- Every state reachable from a well-formed state is well-formed. -/
theorem inv_reach_from {s0 s : KState} (h0 : Inv s0) (hr : Reach s0 s) : Inv s := by
  induction hr with
  | refl => exact h0
  | step _ hs ih => exact inv_step hs ih

theorem inv_reach {s : KState} (hr : Reach initState s) : Inv s := inv_reach_from inv_init hr

theorem preempt_cur (s : KState) : s.preempt.cur = none := by
  unfold KState.preempt; split
  · rfl
  · assumption

/-- The scheduler picks a ready thread that dominates every other ready thread. -/
theorem schedule_best {s s' : KState} {u : Nat} (hstep : Step .sched s s') (hc : s'.cur = some u) :
    ∃ tu, s.preempt.threads u = some tu ∧ tu.st = .ready ∧ tu.dom = s.curDom ∧
      ∀ v tv, s.preempt.threads v = some tv → tv.st = .ready → tv.dom = s.curDom →
        tu.dominates tv := by
  cases hstep with
  | @schedule s u' tu htu hrdy hdom hbest =>
    have : u' = u := by simpa using hc
    subst this
    exact ⟨tu, htu, hrdy, hdom, hbest⟩
  | idle _ => rw [preempt_cur] at hc; cases hc

/-- Strict priorities: a strict-tier choice is never beaten by a higher-priority ready strict thread,
and a ready real-time thread always wins over strict and stride threads. -/
theorem schedule_strict_prio {s s' : KState} {u : Nat} (hstep : Step .sched s s') (hc : s'.cur = some u) :
    ∃ tu, s.preempt.threads u = some tu ∧
      (∀ v tv, s.preempt.threads v = some tv → tv.st = .ready → tv.dom = s.curDom →
        tu.tier = .strict → tv.tier = .strict → tv.prio ≤ tu.prio) ∧
      (∀ v tv, s.preempt.threads v = some tv → tv.st = .ready → tv.dom = s.curDom →
        tv.tier = .rt → tu.tier = .rt) := by
  obtain ⟨tu, hu, hrdy, hdm, hb⟩ := schedule_best hstep hc
  refine ⟨tu, hu, ?_, ?_⟩
  · intro v tv hv hrv hdv hts htvs
    rcases hb v tv hv hrv hdv with h | ⟨_, h2, _⟩
    · rw [hts, htvs] at h; simp [tierRank] at h
    · exact h2 hts
  · intro v tv hv hrv hdv hrt
    rcases hb v tv hv hrv hdv with h | ⟨h1, _, _⟩
    · rw [hrt] at h; cases ht : tu.tier <;> simp_all [tierRank]
    · exact h1.trans hrt

/-- Max-controlled priority: no thread can raise another's priority above its own MCP. -/
theorem setPrio_bounded {t ka k p : Nat} {s s' : KState} (hstep : Step (.user t (.setPrio ka k p)) s s') :
    ∃ th, s.threads t = some th ∧ p ≤ th.maxPrio := by
  cases hstep with
  | @setPrio s t ka k p ca c th tt hcur hca hcak hcaw hcao hsl hk hw hth htt hp1 => exact ⟨th, hth, hp1⟩

/-- Priorities and max controlled priorities in a reachable state never exceed 255 (the old "prio <= maxPrio" half was false of the kernel: see SchedInv.lean). -/
theorem reach_prio_bounded {s : KState} (hr : Reach initState s) {t : Nat} {th : Thread}
    (h : s.threads t = some th) : th.prio ≤ 255 ∧ th.maxPrio ≤ 255 :=
  (inv_reach hr).sched.prio_ok t th h

/-- At most one thread runs, and it is the current thread. -/
theorem reach_unique_running {s : KState} (hr : Reach initState s) {t u : Nat} {a b : Thread}
    (ha : s.threads t = some a) (hb : s.threads u = some b) (ra : a.st = .running)
    (rb : b.st = .running) : t = u := by
  have h := inv_reach hr
  have e1 := h.sched.running_cur t a ha ra
  have e2 := h.sched.running_cur u b hb rb
  rw [e1] at e2; cases e2; rfl

/-- W^X: no address space in a reachable state maps a page both writable and executable. -/
theorem reach_wx {s : KState} (hr : Reach initState s) {a : Nat} {asp : AS} {v f : Nat} {r : Rights}
    (h1 : s.aspaces a = some asp) (h2 : asp v = some (f, r)) :
    ¬ (r.has R_WRITE ∧ r.has R_EXECUTE) :=
  ((inv_reach hr).asp.wx a asp v f r h1 h2).2

/-- The derivation tree is well-formed in every reachable state: a derived capability is an
attenuation of its parent. -/
theorem reach_cdt_attenuates {s : KState} (hr : Reach initState s) {x p : SlotRef} {c pc : Cap}
    (hp : s.parent x = some p) (hx : s.slots x = some c) (hpc : s.slots p = some pc) :
    c.kind = pc.kind ∧ c.obj = pc.obj ∧ c.rights.sub pc.rights :=
  (inv_reach hr).caps.mono x p c pc hp hx hpc

/-- Integrity holds for every user step taken from a reachable state. -/
theorem reach_integrity {s s' : KState} {t : Nat} {op : Op} (hr : Reach initState s)
    (hs : Step (.user t op) s s') : Integrity t s s' :=
  integrity_user hs (inv_reach hr)

end Synthyrion.Spec

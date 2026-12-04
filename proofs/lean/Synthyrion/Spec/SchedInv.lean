-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.CapInv
/-!
# Scheduler invariants and their preservation (A1 invariants)

* `cur` names exactly the running thread (and vice versa), so at most one thread runs;
* every thread's priority and max controlled priority are at most 255 (SCHED-PRIO-1). NOT `prio <= maxPrio`: the kernel never clamps a priority when
  the max controlled priority is lowered (SPEC-FOLLOWS-KERNEL-1, 2026-11-04), so that statement was false of the kernel and is gone.
-/
namespace Synthyrion.Spec
open Classical

structure SchedInv (s : KState) : Prop where
  cur_running : ∀ t, s.cur = some t → ∃ th, s.threads t = some th ∧ th.st = .running
  running_cur : ∀ t th, s.threads t = some th → th.st = .running → s.cur = some t
  prio_ok : ∀ t th, s.threads t = some th → th.prio ≤ 255 ∧ th.maxPrio ≤ 255

theorem setThread_self {s : KState} {x : Nat} {th : Thread} (f : Thread → Thread)
    (h : s.threads x = some th) : (s.setThread x f).threads x = some (f th) := by
  simp [KState.setThread, h]

theorem setThread_ne {s : KState} {x y : Nat} (f : Thread → Thread) (h : y ≠ x) :
    (s.setThread x f).threads y = s.threads y := by
  simp [KState.setThread, h]

/-- Change one thread without changing whether it is running and keeping its priorities legal. -/
theorem sched_modify {s : KState} (h : SchedInv s) (x : Nat) (th : Thread) (f : Thread → Thread)
    (hx : s.threads x = some th) (hrun : (f th).st = .running ↔ th.st = .running)
    (hp : (f th).prio ≤ 255 ∧ (f th).maxPrio ≤ 255) : SchedInv (s.setThread x f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨th', h1, h2⟩ := h.cur_running t ht
    by_cases e : t = x
    · subst e
      have e2 : th' = th := (Option.some.inj (hx.symm.trans h1)).symm
      rw [e2] at h2
      exact ⟨f th, setThread_self f hx, hrun.2 h2⟩
    · exact ⟨th', by rw [setThread_ne f e]; exact h1, h2⟩
  · intro t th' ht hr
    by_cases e : t = x
    · subst e
      rw [setThread_self f hx] at ht; cases ht
      exact h.running_cur t th hx (hrun.1 hr)
    · rw [setThread_ne f e] at ht
      exact h.running_cur t th' ht hr
  · intro t th' ht
    by_cases e : t = x
    · subst e; rw [setThread_self f hx] at ht; cases ht; exact hp
    · rw [setThread_ne f e] at ht; exact h.prio_ok t th' ht

/-- Take the running current thread off the CPU: it changes to a non-running state, `cur := none`. -/
theorem sched_demote {s s' : KState} (h : SchedInv s) (x : Nat) (th : Thread) (f : Thread → Thread)
    (hcur : s.cur = some x) (hx : s.threads x = some th)
    (hnr : (f th).st ≠ .running) (hp : (f th).prio ≤ 255 ∧ (f th).maxPrio ≤ 255)
    (hth : s'.threads = (s.setThread x f).threads) (hc : s'.cur = none) : SchedInv s' := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht; rw [hc] at ht; cases ht
  · intro t th' ht hr
    rw [hth] at ht
    by_cases e : t = x
    · subst e; rw [setThread_self f hx] at ht; cases ht; exact absurd hr hnr
    · rw [setThread_ne f e] at ht
      have := h.running_cur t th' ht hr
      rw [hcur] at this; cases this; exact absurd rfl e
  · intro t th' ht
    rw [hth] at ht
    by_cases e : t = x
    · subst e; rw [setThread_self f hx] at ht; cases ht; exact hp
    · rw [setThread_ne f e] at ht; exact h.prio_ok t th' ht

/-- With nobody on the CPU, put a ready thread on it. -/
theorem sched_promote {s s' : KState} (h : SchedInv s) (hnone : s.cur = none) (u : Nat) (th : Thread)
    (hu : s.threads u = some th) (hrdy : th.st = .ready)
    (hth : s'.threads = (s.setThread u (fun x => { x with st := .running })).threads)
    (hc : s'.cur = some u) : SchedInv s' := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht; rw [hc] at ht; cases ht
    exact ⟨_, by rw [hth, setThread_self _ hu], rfl⟩
  · intro t th' ht hr; rw [hc]
    rw [hth] at ht
    by_cases e : t = u
    · subst e; rfl
    · rw [setThread_ne _ e] at ht
      have := h.running_cur t th' ht hr
      rw [hnone] at this; cases this
  · intro t th' ht
    rw [hth] at ht
    by_cases e : t = u
    · subst e; rw [setThread_self _ hu] at ht; cases ht; exact h.prio_ok t th hu
    · rw [setThread_ne _ e] at ht; exact h.prio_ok t th' ht

end Synthyrion.Spec

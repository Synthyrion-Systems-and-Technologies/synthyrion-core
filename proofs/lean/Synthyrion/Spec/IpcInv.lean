-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.SchedInv
/-!
# IPC invariants and their preservation (A1 invariants)

Endpoint queues hold exactly the threads blocked on that endpoint (as sender or receiver), each at
most once, and a thread is on at most one queue. Notifications likewise; and a notification with
waiters has no latched word (a signal is delivered directly).
-/
namespace Synthyrion.Spec
open Classical

structure IpcInv (s : KState) : Prop where
  ep_mem : ∀ e q y, s.ipc e = some (.ep q) → y ∈ q →
    ∃ th, s.threads y = some th ∧ (th.st = .blockedSend e ∨ th.st = .blockedRecv e)
  ep_blk : ∀ e y th, s.threads y = some th → (th.st = .blockedSend e ∨ th.st = .blockedRecv e) →
    ∃ q, s.ipc e = some (.ep q) ∧ y ∈ q
  ep_nodup : ∀ e q, s.ipc e = some (.ep q) → q.Nodup
  nt_mem : ∀ n w ws y, s.ipc n = some (.ntfn w ws) → y ∈ ws →
    ∃ th, s.threads y = some th ∧ th.st = .blockedNtfn n
  nt_blk : ∀ n y th, s.threads y = some th → th.st = .blockedNtfn n →
    ∃ w ws, s.ipc n = some (.ntfn w ws) ∧ y ∈ ws
  nt_nodup : ∀ n w ws, s.ipc n = some (.ntfn w ws) → ws.Nodup
  nt_idle : ∀ n w ws, s.ipc n = some (.ntfn w ws) → ws ≠ [] → w = 0

/-- The thread is not blocked on any IPC object. -/
def NB (st : TState) : Prop :=
  (∀ e, st ≠ .blockedSend e) ∧ (∀ e, st ≠ .blockedRecv e) ∧ (∀ e, st ≠ .blockedNtfn e)

theorem NB_of_run {st : TState} (h : st = .running) : NB st := by subst h; exact ⟨by simp, by simp, by simp⟩
theorem NB_of_ready {st : TState} (h : st = .ready) : NB st := by subst h; exact ⟨by simp, by simp, by simp⟩
theorem NB_of_faulted {f : Fault} : NB (.faulted f) := ⟨by simp, by simp, by simp⟩

theorem notNB_ep {st : TState} {e : Nat} (h : st = .blockedSend e ∨ st = .blockedRecv e) : ¬ NB st := by
  rintro ⟨h1, h2, _⟩
  rcases h with h | h
  · exact h1 _ h
  · exact h2 _ h
theorem notNB_nt {st : TState} {n : Nat} (h : st = .blockedNtfn n) : ¬ NB st := by
  rintro ⟨_, _, h3⟩; exact h3 _ h

/-- Change one thread that is not blocked before or after: the IPC structure is untouched. -/
theorem ipc_modify_nb {s : KState} (h : IpcInv s) (x : Nat) (th : Thread) (f : Thread → Thread)
    (hx : s.threads x = some th) (h1 : NB th.st) (h2 : NB (f th).st) : IpcInv (s.setThread x f) := by
  have hne : ∀ y th', s.threads y = some th' → ¬ NB th'.st → y ≠ x := by
    intro y th' hy hb e2
    subst e2
    rw [hx] at hy; cases hy
    exact hb h1
  refine ⟨?_, ?_, h.ep_nodup, ?_, ?_, h.nt_nodup, h.nt_idle⟩
  · intro e q y hq hy
    obtain ⟨th', h3, h4⟩ := h.ep_mem e q y hq hy
    have : y ≠ x := hne y th' h3 (notNB_ep h4)
    exact ⟨th', by rw [setThread_ne f this]; exact h3, h4⟩
  · intro e y th' hy hb
    by_cases e' : y = x
    · subst e'; rw [setThread_self f hx] at hy; cases hy
      rcases hb with hb | hb
      · exact absurd hb (h2.1 _)
      · exact absurd hb (h2.2.1 _)
    · rw [setThread_ne f e'] at hy; exact h.ep_blk e y th' hy hb
  · intro n w ws y hq hy
    obtain ⟨th', h3, h4⟩ := h.nt_mem n w ws y hq hy
    have : y ≠ x := hne y th' h3 (notNB_nt h4)
    exact ⟨th', by rw [setThread_ne f this]; exact h3, h4⟩
  · intro n y th' hy hb
    by_cases e' : y = x
    · subst e'; rw [setThread_self f hx] at hy; cases hy
      exact absurd hb (h2.2.2 _)
    · rw [setThread_ne f e'] at hy; exact h.nt_blk n y th' hy hb

/-- The running thread `t` blocks on endpoint `e` (as sender or receiver) and joins its queue. -/
theorem ipc_ep_enqueue {s s' : KState} (h : IpcInv s) (e t : Nat) (q : List Nat) (th : Thread)
    (f : Thread → Thread) (hq : s.ipc e = some (.ep q)) (hx : s.threads t = some th)
    (hnb : NB th.st) (hnew : (f th).st = .blockedSend e ∨ (f th).st = .blockedRecv e)
    (hth : s'.threads = (s.setThread t f).threads)
    (hip : s'.ipc = upd s.ipc e (some (.ep (q ++ [t])))) : IpcInv s' := by
  have htq : t ∉ q := by
    intro hin
    obtain ⟨th', h3, h4⟩ := h.ep_mem e q t hq hin
    rw [hx] at h3; cases h3
    rcases h4 with h4 | h4
    · exact hnb.1 _ h4
    · exact hnb.2.1 _ h4
  have hne : ∀ y th', s.threads y = some th' → ¬ NB th'.st → y ≠ t := by
    intro y th' hy hb e2
    subst e2
    rw [hx] at hy; cases hy
    exact hb hnb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' q' y hq' hy
    rw [hip] at hq'
    by_cases ee : e' = e
    · subst ee
      simp only [upd, ite_true] at hq'
      cases hq'
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨th', h3, h4⟩ := h.ep_mem e' q y hq hy
        have : y ≠ t := fun e2 => htq (e2 ▸ hy)
        exact ⟨th', by rw [hth, setThread_ne f this]; exact h3, h4⟩
      · simp at hy; subst hy
        exact ⟨f th, by rw [hth]; exact setThread_self f hx, hnew⟩
    · simp only [upd, ee, ite_false] at hq'
      obtain ⟨th', h3, h4⟩ := h.ep_mem e' q' y hq' hy
      have : y ≠ t := hne y th' h3 (notNB_ep h4)
      exact ⟨th', by rw [hth, setThread_ne f this]; exact h3, h4⟩
  · intro e' y th' hy hb
    rw [hth] at hy
    by_cases yt : y = t
    · subst yt; rw [setThread_self f hx] at hy; cases hy
      have : e' = e := by
        rcases hb with hb | hb <;> rcases hnew with hn | hn <;> rw [hn] at hb <;> simp_all
      subst this
      exact ⟨q ++ [y], by rw [hip]; simp [upd], by simp⟩
    · rw [setThread_ne f yt] at hy
      obtain ⟨q', h3, h4⟩ := h.ep_blk e' y th' hy hb
      by_cases ee : e' = e
      · subst ee; rw [hq] at h3; cases h3
        exact ⟨q ++ [t], by rw [hip]; simp [upd], by simp [h4]⟩
      · exact ⟨q', by rw [hip]; simp [upd, ee, h3], h4⟩
  · intro e' q' hq'
    rw [hip] at hq'
    by_cases ee : e' = e
    · subst ee
      simp only [upd, ite_true] at hq'
      cases hq'
      rw [List.nodup_append]
      refine ⟨h.ep_nodup _ _ hq, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      intro hab; subst hab; exact htq ha
    · simp only [upd, ee, ite_false] at hq'
      exact h.ep_nodup e' q' hq'
  · intro n w ws y hn hy
    rw [hip] at hn
    have ne : n ≠ e := by
      intro ee; subst ee; simp [upd] at hn
    simp only [upd, ne, ite_false] at hn
    obtain ⟨th', h3, h4⟩ := h.nt_mem n w ws y hn hy
    have : y ≠ t := hne y th' h3 (notNB_nt h4)
    exact ⟨th', by rw [hth, setThread_ne f this]; exact h3, h4⟩
  · intro n y th' hy hb
    rw [hth] at hy
    by_cases yt : y = t
    · subst yt; rw [setThread_self f hx] at hy; cases hy
      rcases hnew with hn | hn <;> rw [hn] at hb <;> simp at hb
    · rw [setThread_ne f yt] at hy
      obtain ⟨w, ws, h3, h4⟩ := h.nt_blk n y th' hy hb
      have ne : n ≠ e := by
        intro ee; subst ee; rw [hq] at h3; cases h3
      exact ⟨w, ws, by rw [hip]; simp [upd, ne, h3], h4⟩
  · intro n w ws hn
    rw [hip] at hn
    have ne : n ≠ e := by
      intro ee; subst ee; simp [upd] at hn
    simp only [upd, ne, ite_false] at hn
    exact h.nt_nodup n w ws hn
  · intro n w ws hn
    rw [hip] at hn
    have ne : n ≠ e := by
      intro ee; subst ee; simp [upd] at hn
    simp only [upd, ne, ite_false] at hn
    exact h.nt_idle n w ws hn
end Synthyrion.Spec

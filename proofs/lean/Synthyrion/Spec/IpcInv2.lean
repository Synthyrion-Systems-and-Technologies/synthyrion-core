-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.IpcInv
/-!
# IPC invariants, part 2: dequeue, notification queues and the latched word
-/
namespace Synthyrion.Spec
open Classical

/-- The head `r` of endpoint `e`'s queue is released and becomes non-blocked. -/
theorem ipc_ep_dequeue {s s' : KState} (h : IpcInv s) (e r : Nat) (rs : List Nat) (thr : Thread)
    (g : Thread → Thread) (hq : s.ipc e = some (.ep (r :: rs))) (hr : s.threads r = some thr)
    (hb : thr.st = .blockedSend e ∨ thr.st = .blockedRecv e) (hnew : NB (g thr).st)
    (hth : s'.threads = (s.setThread r g).threads)
    (hip : s'.ipc = upd s.ipc e (some (.ep rs))) : IpcInv s' := by
  have hnd := h.ep_nodup e _ hq
  rw [List.nodup_cons] at hnd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' q' y hq' hy
    rw [hip] at hq'
    by_cases ee : e' = e
    · subst ee
      simp only [upd, ite_true] at hq'
      cases hq'
      have hyr : y ≠ r := fun e2 => hnd.1 (e2 ▸ hy)
      obtain ⟨th', h3, h4⟩ := h.ep_mem e' _ y hq (List.mem_cons_of_mem _ hy)
      exact ⟨th', by rw [hth, setThread_ne g hyr]; exact h3, h4⟩
    · simp only [upd, ee, ite_false] at hq'
      obtain ⟨th', h3, h4⟩ := h.ep_mem e' q' y hq' hy
      have hyr : y ≠ r := by
        intro e2; subst e2
        rw [hr] at h3; cases h3
        rcases hb with hb | hb <;> rcases h4 with h4 | h4 <;> rw [hb] at h4 <;> simp at h4 <;> exact ee h4.symm
      exact ⟨th', by rw [hth, setThread_ne g hyr]; exact h3, h4⟩
  · intro e' y th' hy hbl
    rw [hth] at hy
    by_cases yr : y = r
    · subst yr; rw [setThread_self g hr] at hy; cases hy
      rcases hbl with hbl | hbl
      · exact absurd hbl (hnew.1 _)
      · exact absurd hbl (hnew.2.1 _)
    · rw [setThread_ne g yr] at hy
      obtain ⟨q', h3, h4⟩ := h.ep_blk e' y th' hy hbl
      by_cases ee : e' = e
      · subst ee; rw [hq] at h3; cases h3
        rcases List.mem_cons.1 h4 with h5 | h5
        · exact absurd h5 yr
        · exact ⟨rs, by rw [hip]; simp [upd], h5⟩
      · exact ⟨q', by rw [hip]; simp [upd, ee, h3], h4⟩
  · intro e' q' hq'
    rw [hip] at hq'
    by_cases ee : e' = e
    · subst ee; simp only [upd, ite_true] at hq'; cases hq'; exact hnd.2
    · simp only [upd, ee, ite_false] at hq'; exact h.ep_nodup e' q' hq'
  · intro n w ws y hn hy
    rw [hip] at hn
    have ne : n ≠ e := by intro ee; subst ee; simp [upd] at hn
    simp only [upd, ne, ite_false] at hn
    obtain ⟨th', h3, h4⟩ := h.nt_mem n w ws y hn hy
    have hyr : y ≠ r := by
      intro e2; subst e2; rw [hr] at h3; cases h3
      rcases hb with hb | hb <;> rw [hb] at h4 <;> simp at h4
    exact ⟨th', by rw [hth, setThread_ne g hyr]; exact h3, h4⟩
  · intro n y th' hy hbl
    rw [hth] at hy
    by_cases yr : y = r
    · subst yr; rw [setThread_self g hr] at hy; cases hy
      exact absurd hbl (hnew.2.2 _)
    · rw [setThread_ne g yr] at hy
      obtain ⟨w, ws, h3, h4⟩ := h.nt_blk n y th' hy hbl
      have ne : n ≠ e := by intro ee; subst ee; rw [hq] at h3; cases h3
      exact ⟨w, ws, by rw [hip]; simp [upd, ne, h3], h4⟩
  · intro n w ws hn
    rw [hip] at hn
    have ne : n ≠ e := by intro ee; subst ee; simp [upd] at hn
    simp only [upd, ne, ite_false] at hn
    exact h.nt_nodup n w ws hn
  · intro n w ws hn
    rw [hip] at hn
    have ne : n ≠ e := by intro ee; subst ee; simp [upd] at hn
    simp only [upd, ne, ite_false] at hn
    exact h.nt_idle n w ws hn

/-- The running thread `t` blocks on the (word-0) notification `n`. -/
theorem ipc_nt_enqueue {s s' : KState} (h : IpcInv s) (n t : Nat) (ws : List Nat) (th : Thread)
    (f : Thread → Thread) (hq : s.ipc n = some (.ntfn 0 ws)) (hx : s.threads t = some th)
    (hnb : NB th.st) (hnew : (f th).st = .blockedNtfn n)
    (hth : s'.threads = (s.setThread t f).threads)
    (hip : s'.ipc = upd s.ipc n (some (.ntfn 0 (ws ++ [t])))) : IpcInv s' := by
  have htw : t ∉ ws := by
    intro hin
    obtain ⟨th', h3, h4⟩ := h.nt_mem n 0 ws t hq hin
    rw [hx] at h3; cases h3
    exact hnb.2.2 _ h4
  have hne : ∀ y th', s.threads y = some th' → ¬ NB th'.st → y ≠ t := by
    intro y th' hy hb e2
    subst e2
    rw [hx] at hy; cases hy
    exact hb hnb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' q' y hq' hy
    rw [hip] at hq'
    have ne : e' ≠ n := by intro ee; subst ee; simp [upd] at hq'
    simp only [upd, ne, ite_false] at hq'
    obtain ⟨th', h3, h4⟩ := h.ep_mem e' q' y hq' hy
    have : y ≠ t := hne y th' h3 (notNB_ep h4)
    exact ⟨th', by rw [hth, setThread_ne f this]; exact h3, h4⟩
  · intro e' y th' hy hbl
    rw [hth] at hy
    by_cases yt : y = t
    · subst yt; rw [setThread_self f hx] at hy; cases hy
      rcases hbl with hbl | hbl <;> rw [hnew] at hbl <;> simp at hbl
    · rw [setThread_ne f yt] at hy
      obtain ⟨q', h3, h4⟩ := h.ep_blk e' y th' hy hbl
      have ne : e' ≠ n := by intro ee; subst ee; rw [hq] at h3; cases h3
      exact ⟨q', by rw [hip]; simp [upd, ne, h3], h4⟩
  · intro e' q' hq'
    rw [hip] at hq'
    have ne : e' ≠ n := by intro ee; subst ee; simp [upd] at hq'
    simp only [upd, ne, ite_false] at hq'
    exact h.ep_nodup e' q' hq'
  · intro n' w ws' y hn hy
    rw [hip] at hn
    by_cases nn : n' = n
    · subst nn
      simp only [upd, ite_true] at hn
      cases hn
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨th', h3, h4⟩ := h.nt_mem n' 0 ws y hq hy
        have : y ≠ t := fun e2 => htw (e2 ▸ hy)
        exact ⟨th', by rw [hth, setThread_ne f this]; exact h3, h4⟩
      · simp at hy; subst hy
        exact ⟨f th, by rw [hth]; exact setThread_self f hx, hnew⟩
    · simp only [upd, nn, ite_false] at hn
      obtain ⟨th', h3, h4⟩ := h.nt_mem n' w ws' y hn hy
      have : y ≠ t := hne y th' h3 (notNB_nt h4)
      exact ⟨th', by rw [hth, setThread_ne f this]; exact h3, h4⟩
  · intro n' y th' hy hbl
    rw [hth] at hy
    by_cases yt : y = t
    · subst yt; rw [setThread_self f hx] at hy; cases hy
      have : n' = n := by rw [hnew] at hbl; simp at hbl; exact hbl.symm
      subst this
      exact ⟨0, ws ++ [y], by rw [hip]; simp [upd], by simp⟩
    · rw [setThread_ne f yt] at hy
      obtain ⟨w, ws', h3, h4⟩ := h.nt_blk n' y th' hy hbl
      by_cases nn : n' = n
      · subst nn; rw [hq] at h3; cases h3
        exact ⟨0, ws ++ [t], by rw [hip]; simp [upd], by simp [h4]⟩
      · exact ⟨w, ws', by rw [hip]; simp [upd, nn, h3], h4⟩
  · intro n' w ws' hn
    rw [hip] at hn
    by_cases nn : n' = n
    · subst nn
      simp only [upd, ite_true] at hn
      cases hn
      rw [List.nodup_append]
      refine ⟨h.nt_nodup _ _ _ hq, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      intro hab; subst hab; exact htw ha
    · simp only [upd, nn, ite_false] at hn
      exact h.nt_nodup n' w ws' hn
  · intro n' w ws' hn hne2
    rw [hip] at hn
    by_cases nn : n' = n
    · subst nn; simp only [upd, ite_true] at hn; cases hn; rfl
    · simp only [upd, nn, ite_false] at hn
      exact h.nt_idle n' w ws' hn hne2

/-- The head `r` of notification `n`'s waiters is woken. -/
theorem ipc_nt_dequeue {s s' : KState} (h : IpcInv s) (n r w : Nat) (rs : List Nat) (thr : Thread)
    (g : Thread → Thread) (hq : s.ipc n = some (.ntfn w (r :: rs))) (hr : s.threads r = some thr)
    (hb : thr.st = .blockedNtfn n) (hnew : NB (g thr).st)
    (hth : s'.threads = (s.setThread r g).threads)
    (hip : s'.ipc = upd s.ipc n (some (.ntfn w rs))) : IpcInv s' := by
  have hnd := h.nt_nodup n w _ hq
  rw [List.nodup_cons] at hnd
  have hw : w = 0 := h.nt_idle n w _ hq (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' q' y hq' hy
    rw [hip] at hq'
    have ne : e' ≠ n := by intro ee; subst ee; simp [upd] at hq'
    simp only [upd, ne, ite_false] at hq'
    obtain ⟨th', h3, h4⟩ := h.ep_mem e' q' y hq' hy
    have hyr : y ≠ r := by
      intro e2; subst e2; rw [hr] at h3; cases h3
      rw [hb] at h4; rcases h4 with h4 | h4 <;> simp at h4
    exact ⟨th', by rw [hth, setThread_ne g hyr]; exact h3, h4⟩
  · intro e' y th' hy hbl
    rw [hth] at hy
    by_cases yr : y = r
    · subst yr; rw [setThread_self g hr] at hy; cases hy
      rcases hbl with hbl | hbl
      · exact absurd hbl (hnew.1 _)
      · exact absurd hbl (hnew.2.1 _)
    · rw [setThread_ne g yr] at hy
      obtain ⟨q', h3, h4⟩ := h.ep_blk e' y th' hy hbl
      have ne : e' ≠ n := by intro ee; subst ee; rw [hq] at h3; cases h3
      exact ⟨q', by rw [hip]; simp [upd, ne, h3], h4⟩
  · intro e' q' hq'
    rw [hip] at hq'
    have ne : e' ≠ n := by intro ee; subst ee; simp [upd] at hq'
    simp only [upd, ne, ite_false] at hq'
    exact h.ep_nodup e' q' hq'
  · intro n' w' ws' y hn hy
    rw [hip] at hn
    by_cases nn : n' = n
    · subst nn
      simp only [upd, ite_true] at hn
      cases hn
      have hyr : y ≠ r := fun e2 => hnd.1 (e2 ▸ hy)
      obtain ⟨th', h3, h4⟩ := h.nt_mem n' w _ y hq (List.mem_cons_of_mem _ hy)
      exact ⟨th', by rw [hth, setThread_ne g hyr]; exact h3, h4⟩
    · simp only [upd, nn, ite_false] at hn
      obtain ⟨th', h3, h4⟩ := h.nt_mem n' w' ws' y hn hy
      have hyr : y ≠ r := by
        intro e2; subst e2; rw [hr] at h3; cases h3
        rw [hb] at h4; cases h4; exact nn rfl
      exact ⟨th', by rw [hth, setThread_ne g hyr]; exact h3, h4⟩
  · intro n' y th' hy hbl
    rw [hth] at hy
    by_cases yr : y = r
    · subst yr; rw [setThread_self g hr] at hy; cases hy
      exact absurd hbl (hnew.2.2 _)
    · rw [setThread_ne g yr] at hy
      obtain ⟨w', ws', h3, h4⟩ := h.nt_blk n' y th' hy hbl
      by_cases nn : n' = n
      · subst nn; rw [hq] at h3; cases h3
        rcases List.mem_cons.1 h4 with h5 | h5
        · exact absurd h5 yr
        · exact ⟨w, rs, by rw [hip]; simp [upd], h5⟩
      · exact ⟨w', ws', by rw [hip]; simp [upd, nn, h3], h4⟩
  · intro n' w' ws' hn
    rw [hip] at hn
    by_cases nn : n' = n
    · subst nn; simp only [upd, ite_true] at hn; cases hn; exact hnd.2
    · simp only [upd, nn, ite_false] at hn; exact h.nt_nodup n' w' ws' hn
  · intro n' w' ws' hn hne
    rw [hip] at hn
    by_cases nn : n' = n
    · subst nn
      simp only [upd, ite_true] at hn
      cases hn
      exact hw
    · simp only [upd, nn, ite_false] at hn
      exact h.nt_idle n' w' ws' hn hne

/-- Latch or clear the word of a notification that has no waiters. -/
theorem ipc_nt_word {s s' : KState} (h : IpcInv s) (n w w' : Nat) (hq : s.ipc n = some (.ntfn w []))
    (hth : s'.threads = s.threads) (hip : s'.ipc = upd s.ipc n (some (.ntfn w' []))) : IpcInv s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' q' y hq' hy
    rw [hip] at hq'
    have ne : e' ≠ n := by intro ee; subst ee; simp [upd] at hq'
    simp only [upd, ne, ite_false] at hq'
    rw [hth]; exact h.ep_mem e' q' y hq' hy
  · intro e' y th' hy hbl
    rw [hth] at hy
    obtain ⟨q', h3, h4⟩ := h.ep_blk e' y th' hy hbl
    have ne : e' ≠ n := by intro ee; subst ee; rw [hq] at h3; cases h3
    exact ⟨q', by rw [hip]; simp [upd, ne, h3], h4⟩
  · intro e' q' hq'
    rw [hip] at hq'
    have ne : e' ≠ n := by intro ee; subst ee; simp [upd] at hq'
    simp only [upd, ne, ite_false] at hq'
    exact h.ep_nodup e' q' hq'
  · intro n' w'' ws y hn hy
    rw [hip] at hn
    by_cases nn : n' = n
    · subst nn; simp only [upd, ite_true] at hn; cases hn; simp at hy
    · simp only [upd, nn, ite_false] at hn
      rw [hth]; exact h.nt_mem n' w'' ws y hn hy
  · intro n' y th' hy hbl
    rw [hth] at hy
    obtain ⟨w'', ws, h3, h4⟩ := h.nt_blk n' y th' hy hbl
    by_cases nn : n' = n
    · subst nn; rw [hq] at h3; cases h3; simp at h4
    · exact ⟨w'', ws, by rw [hip]; simp [upd, nn, h3], h4⟩
  · intro n' w'' ws hn
    rw [hip] at hn
    by_cases nn : n' = n
    · subst nn; simp only [upd, ite_true] at hn; cases hn; simp
    · simp only [upd, nn, ite_false] at hn; exact h.nt_nodup n' w'' ws hn
  · intro n' w'' ws hn hne
    rw [hip] at hn
    by_cases nn : n' = n
    · subst nn; simp only [upd, ite_true] at hn; cases hn; simp at hne
    · simp only [upd, nn, ite_false] at hn; exact h.nt_idle n' w'' ws hn hne

end Synthyrion.Spec

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.IpcInv2
/-!
# The whole-kernel invariant is preserved by every transition (A1)

`Inv s` collects the capability / CDT invariant, the scheduler invariant, the IPC-queue invariant
and the address-space (W^X) invariant. `inv_step` is the central theorem of the abstract spec:
every kernel transition preserves it. Combined with `Inv initState` this makes every reachable
state well-formed.
-/
namespace Synthyrion.Spec
open Classical

/-- Address spaces never map a page both writable and executable, and only declared rights. -/
structure AsInv (s : KState) : Prop where
  wx : ∀ a asp v f r, s.aspaces a = some asp → asp v = some (f, r) →
    r.sub R_ALL ∧ ¬ (r.has R_WRITE ∧ r.has R_EXECUTE)

structure Inv (s : KState) : Prop where
  caps : CapInv s
  sched : SchedInv s
  ipc : IpcInv s
  asp : AsInv s

/-! ### Frame lemmas: components not touched by a transition -/

theorem SchedInv.of_eq {s s' : KState} (h : SchedInv s) (ht : s'.threads = s.threads)
    (hc : s'.cur = s.cur) : SchedInv s' := by
  rcases h with ⟨a, b, c⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t h1; rw [hc] at h1; rw [ht]; exact a t h1
  · intro t th h1 h2; rw [ht] at h1; rw [hc]; exact b t th h1 h2
  · intro t th h1; rw [ht] at h1; exact c t th h1

theorem IpcInv.of_eq {s s' : KState} (h : IpcInv s) (ht : s'.threads = s.threads)
    (hi : s'.ipc = s.ipc) : IpcInv s' := by
  rcases h with ⟨a, b, c, d, e, f, g⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' q y h1 h2; rw [hi] at h1; rw [ht]; exact a e' q y h1 h2
  · intro e' y th h1 h2; rw [ht] at h1; rw [hi]; exact b e' y th h1 h2
  · intro e' q h1; rw [hi] at h1; exact c e' q h1
  · intro n w ws y h1 h2; rw [hi] at h1; rw [ht]; exact d n w ws y h1 h2
  · intro n y th h1 h2; rw [ht] at h1; rw [hi]; exact e n y th h1 h2
  · intro n w ws h1; rw [hi] at h1; exact f n w ws h1
  · intro n w ws h1; rw [hi] at h1; exact g n w ws h1

theorem AsInv.of_eq {s s' : KState} (h : AsInv s) (ha : s'.aspaces = s.aspaces) : AsInv s' :=
  ⟨fun a asp v f r h1 h2 => by rw [ha] at h1; exact h.wx a asp v f r h1 h2⟩

/-- Slots, CDT and data untouched; threads and IPC objects never vanish. -/
theorem CapInv.of_tables {s s' : KState} (h : CapInv s) (hs : s'.slots = s.slots)
    (hp : s'.parent = s.parent) (hd : s'.data = s.data)
    (ht : ∀ t, (s.threads t).isSome → (s'.threads t).isSome)
    (hi : ∀ n, (s.ipc n).isSome → (s'.ipc n).isSome) : CapInv s' := by
  apply capInv_frame h hs hp _ ht
  intro k o hk
  cases k <;> simp_all [KState.objExists]

theorem isSome_upd_some {α β : Type} [DecidableEq α] (f : α → Option β) (a : α) (v : β) (n : α)
    (h : (f n).isSome) : (upd f a (some v) n).isSome := by
  by_cases e : n = a <;> simp [upd, e, h]

/-- A change of a single thread record never touches caps or address spaces. -/
theorem caps_setThread {s : KState} (h : CapInv s) (x : Nat) (f : Thread → Thread) :
    CapInv (s.setThread x f) :=
  h.of_tables rfl rfl rfl (fun t ht => by rw [KState.setThread_isSome]; exact ht) (fun n hn => hn)

theorem ipc_modify_st {s : KState} (h : IpcInv s) (x : Nat) (th : Thread) (f : Thread → Thread)
    (hx : s.threads x = some th) (hst : (f th).st = th.st) : IpcInv (s.setThread x f) := by
  refine ⟨?_, ?_, h.ep_nodup, ?_, ?_, h.nt_nodup, h.nt_idle⟩
  · intro e q y hq hy
    obtain ⟨th', h3, h4⟩ := h.ep_mem e q y hq hy
    by_cases e' : y = x
    · subst e'; rw [hx] at h3; cases h3
      exact ⟨f th, setThread_self f hx, by rw [hst]; exact h4⟩
    · exact ⟨th', by rw [setThread_ne f e']; exact h3, h4⟩
  · intro e y th' hy hb
    by_cases e' : y = x
    · subst e'; rw [setThread_self f hx] at hy; cases hy
      rw [hst] at hb; exact h.ep_blk e y th hx hb
    · rw [setThread_ne f e'] at hy; exact h.ep_blk e y th' hy hb
  · intro n w ws y hq hy
    obtain ⟨th', h3, h4⟩ := h.nt_mem n w ws y hq hy
    by_cases e' : y = x
    · subst e'; rw [hx] at h3; cases h3
      exact ⟨f th, setThread_self f hx, by rw [hst]; exact h4⟩
    · exact ⟨th', by rw [setThread_ne f e']; exact h3, h4⟩
  · intro n y th' hy hb
    by_cases e' : y = x
    · subst e'; rw [setThread_self f hx] at hy; cases hy
      rw [hst] at hb; exact h.nt_blk n y th hx hb
    · rw [setThread_ne f e'] at hy; exact h.nt_blk n y th' hy hb

/-- Modify one thread without changing its scheduling/blocking state (priority edits, message). -/
theorem inv_setThread_same {s : KState} (h : Inv s) (x : Nat) (th : Thread) (f : Thread → Thread)
    (hx : s.threads x = some th) (hst : (f th).st = th.st)
    (hp : (f th).prio ≤ 255 ∧ (f th).maxPrio ≤ 255) : Inv (s.setThread x f) :=
  ⟨caps_setThread h.caps x f,
   sched_modify h.sched x th f hx (by rw [hst]) hp,
   ipc_modify_st h.ipc x th f hx hst,
   h.asp.of_eq rfl⟩

/-- Modify one thread between two non-blocked, run-state-preserving states (wake from fault). -/
theorem inv_setThread_nb {s : KState} (h : Inv s) (x : Nat) (th : Thread) (f : Thread → Thread)
    (hx : s.threads x = some th) (h1 : NB th.st) (h2 : NB (f th).st)
    (hrun : (f th).st = .running ↔ th.st = .running)
    (hp : (f th).prio ≤ 255 ∧ (f th).maxPrio ≤ 255) : Inv (s.setThread x f) :=
  ⟨caps_setThread h.caps x f,
   sched_modify h.sched x th f hx hrun hp,
   ipc_modify_nb h.ipc x th f hx h1 h2,
   h.asp.of_eq rfl⟩

theorem inv_cur_thread {s : KState} (h : Inv s) {t : Nat} (hc : s.cur = some t) :
    ∃ th, s.threads t = some th ∧ th.st = .running := h.sched.cur_running t hc

/-- Signalling (and so IRQ delivery) preserves the invariant. -/
theorem inv_doSignal {s : KState} (h : Inv s) (n : Nat) : Inv (s.doSignal n) := by
  unfold KState.doSignal
  split
  · rename_i w hq
    refine ⟨h.caps.of_tables rfl rfl rfl (fun t ht => ht) ?_, h.sched.of_eq rfl rfl, ?_, h.asp.of_eq rfl⟩
    · intro m hm; exact isSome_upd_some _ _ _ _ hm
    · exact ipc_nt_word h.ipc n w 1 hq rfl rfl
  · rename_i w r rs hq
    -- waiter `r` is woken
    obtain ⟨thr, hr, hb⟩ := h.ipc.nt_mem n w (r :: rs) r hq (by simp)
    let g : Thread → Thread := fun th => { th with st := .ready, msg := 1 }
    have hnb : NB (g thr).st := NB_of_ready rfl
    have hip := ipc_nt_dequeue (s' := { (s.setThread r g) with ipc := upd s.ipc n (some (.ntfn w rs)) })
      h.ipc n r w rs thr g hq hr hb hnb rfl rfl
    have hprio := h.sched.prio_ok r thr hr
    refine ⟨?_, ?_, hip, h.asp.of_eq rfl⟩
    · exact (caps_setThread h.caps r g).of_tables rfl rfl rfl (fun t ht => ht)
        (fun m hm => isSome_upd_some _ _ _ _ hm)
    · have := sched_modify h.sched r thr g hr
        (by simp [g, hb]) hprio
      exact this.of_eq rfl rfl
  · exact h

end Synthyrion.Spec

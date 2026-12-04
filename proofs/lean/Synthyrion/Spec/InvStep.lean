-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Inv
/-!
# `inv_step`: every kernel transition preserves the whole-kernel invariant (A1)
-/
namespace Synthyrion.Spec
open Classical

/-- Transport `Inv` along equal components. -/
theorem Inv.congr {s s' : KState} (h : Inv s) (hth : s'.threads = s.threads) (hc : s'.cur = s.cur)
    (hi : s'.ipc = s.ipc) (hd : s'.data = s.data) (ha : s'.aspaces = s.aspaces)
    (hsl : s'.slots = s.slots) (hp : s'.parent = s.parent) : Inv s' :=
  ⟨h.caps.of_tables hsl hp hd (fun t ht => by rw [hth]; exact ht) (fun n hn => by rw [hi]; exact hn),
   h.sched.of_eq hth hc, h.ipc.of_eq hth hi, h.asp.of_eq ha⟩

/-- The head of an endpoint queue is released. -/
theorem inv_ep_wake {s : KState} (h : Inv s) (e r : Nat) (rs : List Nat) (thr : Thread)
    (g : Thread → Thread) (hq : s.ipc e = some (.ep (r :: rs))) (hr : s.threads r = some thr)
    (hb : thr.st = .blockedSend e ∨ thr.st = .blockedRecv e) (hnb : NB (g thr).st)
    (hnr : (g thr).st ≠ .running)
    (hp : (g thr).prio ≤ 255 ∧ (g thr).maxPrio ≤ 255) :
    Inv { s.setThread r g with ipc := upd s.ipc e (some (.ep rs)) } := by
  refine ⟨?_, ?_, ?_, h.asp.of_eq rfl⟩
  · exact (caps_setThread h.caps r g).of_tables rfl rfl rfl (fun t ht => ht)
      (fun m hm => isSome_upd_some _ _ _ _ hm)
  · refine (sched_modify h.sched r thr g hr ?_ hp).of_eq rfl rfl
    constructor
    · intro hh; exact absurd hh hnr
    · intro hh; rcases hb with hb | hb <;> rw [hb] at hh <;> cases hh
  · exact ipc_ep_dequeue h.ipc e r rs thr g hq hr hb hnb rfl rfl

/-- The running thread blocks on an endpoint. -/
theorem inv_ep_block {s : KState} (h : Inv s) (e t : Nat) (q : List Nat) (th : Thread)
    (f : Thread → Thread) (hcur : s.cur = some t) (hq : s.ipc e = some (.ep q))
    (hx : s.threads t = some th) (hrun : th.st = .running)
    (hnew : (f th).st = .blockedSend e ∨ (f th).st = .blockedRecv e)
    (hp : (f th).prio ≤ 255 ∧ (f th).maxPrio ≤ 255) :
    Inv { s.setThread t f with ipc := upd s.ipc e (some (.ep (q ++ [t]))), cur := none } := by
  refine ⟨?_, ?_, ?_, h.asp.of_eq rfl⟩
  · exact (caps_setThread h.caps t f).of_tables rfl rfl rfl (fun t ht => ht)
      (fun m hm => isSome_upd_some _ _ _ _ hm)
  · refine sched_demote h.sched t th f hcur hx ?_ hp rfl rfl
    rcases hnew with hn | hn <;> rw [hn] <;> simp
  · exact ipc_ep_enqueue h.ipc e t q th f hq hx (NB_of_run hrun) hnew rfl rfl

theorem inv_nt_block {s : KState} (h : Inv s) (n t : Nat) (ws : List Nat) (th : Thread)
    (f : Thread → Thread) (hcur : s.cur = some t) (hq : s.ipc n = some (.ntfn 0 ws))
    (hx : s.threads t = some th) (hrun : th.st = .running) (hnew : (f th).st = .blockedNtfn n)
    (hp : (f th).prio ≤ 255 ∧ (f th).maxPrio ≤ 255) :
    Inv { s.setThread t f with ipc := upd s.ipc n (some (.ntfn 0 (ws ++ [t]))), cur := none } := by
  refine ⟨?_, ?_, ?_, h.asp.of_eq rfl⟩
  · exact (caps_setThread h.caps t f).of_tables rfl rfl rfl (fun t ht => ht)
      (fun m hm => isSome_upd_some _ _ _ _ hm)
  · refine sched_demote h.sched t th f hcur hx ?_ hp rfl rfl
    rw [hnew]; simp
  · exact ipc_nt_enqueue h.ipc n t ws th f hq hx (NB_of_run hrun) hnew rfl rfl

/-- Preemption keeps the invariant and empties the CPU. -/
theorem inv_preempt {s : KState} (h : Inv s) : Inv s.preempt ∧ s.preempt.cur = none := by
  unfold KState.preempt
  split
  · rename_i c hc
    obtain ⟨th, hx, hrun⟩ := h.sched.cur_running c hc
    let f : Thread → Thread := fun th => { th with st := .ready }
    have hp := h.sched.prio_ok c th hx
    refine ⟨⟨?_, ?_, ?_, h.asp.of_eq rfl⟩, rfl⟩
    · exact (caps_setThread h.caps c f).of_tables rfl rfl rfl (fun t ht => ht) (fun n hn => hn)
    · exact sched_demote h.sched c th f hc hx (by simp [f]) hp rfl rfl
    · exact (ipc_modify_nb h.ipc c th f hx (NB_of_run hrun) (NB_of_ready rfl)).of_eq rfl rfl
  · rename_i hc
    exact ⟨h, hc⟩

/-- THE central theorem of the abstract spec: every transition preserves the invariant. -/
theorem inv_step {e : Event} {s s' : KState} (hstep : Step e s s') (h : Inv s) : Inv s' := by
  cases hstep with
  | @mint s t a b mask c hcur hsl hd =>
    exact ⟨capInv_add h.caps (t, a) (t, b) c mask hsl hd (h.caps.owner t a c hsl),
      h.sched.of_eq rfl rfl, h.ipc.of_eq rfl rfl, h.asp.of_eq rfl⟩
  | @delete s t a c hcur hsl =>
    exact ⟨capInv_delete h.caps (t, a) c hsl, h.sched.of_eq rfl rfl, h.ipc.of_eq rfl rfl,
      h.asp.of_eq rfl⟩
  | @revoke s t a c hcur hsl =>
    exact ⟨capInv_revoke h.caps (t, a), h.sched.of_eq rfl rfl, h.ipc.of_eq rfl rfl,
      h.asp.of_eq rfl⟩
  | @grant s t a k d mask c ct hcur hsl hg hct hk hgt hd =>
    have hv := h.caps.valid (t, k) ct hct
    rw [hk] at hv
    exact ⟨capInv_add h.caps (t, a) (ct.obj, d) c mask hsl hd hv,
      h.sched.of_eq rfl rfl, h.ipc.of_eq rfl rfl, h.asp.of_eq rfl⟩
  | @write s t a v c hcur hsl hk hw hex =>
    refine ⟨?_, h.sched.of_eq rfl rfl, h.ipc.of_eq rfl rfl, h.asp.of_eq rfl⟩
    refine capInv_frame h.caps rfl rfl ?_ (fun t ht => ht)
    intro k o hk'
    cases k <;> simp only [KState.objExists] at hk' ⊢ <;> (try split) <;> simp_all
  | @send s t a v c tr hcur hsl hk hw htr hlen hout =>
    refine ⟨?_, h.sched.of_eq rfl rfl, h.ipc.of_eq rfl rfl, h.asp.of_eq rfl⟩
    exact h.caps.of_tables rfl rfl rfl (fun t ht => ht) (fun n hn => hn)
  | @recv s t a c f v rest hcur hsl hk hr hobj hq =>
    obtain ⟨th, hx, hrun⟩ := h.sched.cur_running t hcur
    have h1 := inv_setThread_same h t th (fun th => { th with msg := v }) hx rfl (h.sched.prio_ok t th hx)
    refine ⟨?_, h1.sched.of_eq rfl rfl, h1.ipc.of_eq rfl rfl, h1.asp.of_eq rfl⟩
    exact h1.caps.of_tables rfl rfl rfl (fun t ht => ht) (fun n hn => hn)
  | @signal s t a c hcur hsl hk hw =>
    exact inv_doSignal h c.obj
  | @waitLatched s t a c w hcur hsl hk hr' hq hw =>
    obtain ⟨th, hx, hrun⟩ := h.sched.cur_running t hcur
    have h1 := inv_setThread_same h t th (fun th => { th with msg := w }) hx rfl
      (h.sched.prio_ok t th hx)
    refine ⟨?_, ?_, ?_, h.asp.of_eq rfl⟩
    · exact h1.caps.of_tables rfl rfl rfl (fun t ht => ht) (fun m hm => isSome_upd_some _ _ _ _ hm)
    · exact h1.sched.of_eq rfl rfl
    · exact ipc_nt_word h1.ipc c.obj w 0 hq rfl rfl
  | @waitBlock s t a c ws hcur hsl hk hr' hq hall =>
    obtain ⟨th, hx, hrun⟩ := h.sched.cur_running t hcur
    have hp := h.sched.prio_ok t th hx
    exact inv_nt_block h c.obj t ws th _ hcur hq hx hrun rfl hp
  | @setPrio s t ka k p ca c th tt hcur hca hcak hcaw hcao hsl hk hw hth htt hp1 =>
    have ht := h.sched.prio_ok t th hth
    have hp := h.sched.prio_ok c.obj tt htt
    exact inv_setThread_same h c.obj tt _ htt rfl ⟨by show p ≤ 255; omega, hp.2⟩
  | @setMaxPrio s t ka k m ca c th hcur hca hcak hcaw hcao hsl hk hw hth hm =>
    have hv := h.caps.valid (t, k) c hsl
    rw [hk] at hv
    obtain ⟨tt, htt⟩ := Option.isSome_iff_exists.1 hv
    have hp := h.sched.prio_ok t th hth
    have hq := h.sched.prio_ok c.obj tt htt
    exact inv_setThread_same h c.obj tt _ htt rfl ⟨hq.1, by show m ≤ 255; omega⟩
  | @map s t k f vaddr r ct cf tt asp hcur hct hk hm hcf hkf hmf hsub hwx htt hasp hnone =>
    refine ⟨?_, h.sched.of_eq rfl rfl, h.ipc.of_eq rfl rfl, ?_⟩
    · exact h.caps.of_tables rfl rfl rfl (fun t ht => ht) (fun n hn => hn)
    · refine ⟨?_⟩
      intro a asp' v f' r' ha hv
      by_cases haa : a = tt.aspace
      · subst haa
        simp only [upd, ite_true] at ha
        cases ha
        by_cases hvv : v = vaddr
        · subst hvv
          simp only [upd, ite_true] at hv
          cases hv
          exact ⟨Rights.sub_trans hsub (h.caps.wf _ _ hcf), hwx⟩
        · simp only [upd, hvv, ite_false] at hv
          exact h.asp.wx _ _ _ _ _ hasp hv
      · simp only [upd, haa, ite_false] at ha
        exact h.asp.wx _ _ _ _ _ ha hv
  | @fault s t fl hcur =>
    obtain ⟨th, hx, hrun⟩ := h.sched.cur_running t hcur
    have hp := h.sched.prio_ok t th hx
    refine ⟨?_, ?_, ?_, h.asp.of_eq rfl⟩
    · exact (caps_setThread h.caps t _).of_tables rfl rfl rfl (fun t ht => ht) (fun n hn => hn)
    · exact sched_demote h.sched t th _ hcur hx (by simp) hp rfl rfl
    · exact (ipc_modify_nb h.ipc t th _ hx (NB_of_run hrun) NB_of_faulted).of_eq rfl rfl
  | @faultReply s t k c tt fl hcur hsl hk hw htt hf =>
    have hp := h.sched.prio_ok c.obj tt htt
    exact inv_setThread_nb h c.obj tt _ htt (by rw [hf]; exact NB_of_faulted) (NB_of_ready rfl)
      (by rw [hf]; simp) hp
  | @schedule s u tu htu hrdy hdom hbest =>
    obtain ⟨hpre, hcn⟩ := inv_preempt h
    let f : Thread → Thread := fun x => { x with st := .running }
    refine ⟨?_, ?_, ?_, hpre.asp.of_eq rfl⟩
    · exact (caps_setThread hpre.caps u f).of_tables rfl rfl rfl (fun t ht => ht) (fun n hn => hn)
    · exact sched_promote hpre.sched hcn u tu htu hrdy rfl rfl
    · exact (ipc_modify_nb hpre.ipc u tu f htu (NB_of_ready hrdy) (NB_of_run rfl)).of_eq rfl rfl
  | @idle s hnone =>
    exact (inv_preempt h).1
  | @domTick s =>
    exact ((inv_preempt h).1).congr rfl rfl rfl rfl rfl rfl rfl
  | @irq s n b hb =>
    exact inv_doSignal h b

end Synthyrion.Spec

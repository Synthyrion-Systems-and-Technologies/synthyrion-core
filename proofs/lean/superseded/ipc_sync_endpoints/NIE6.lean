-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE5
/-!
# Synchronous endpoints, part 6: step consistency of send and receive

For an endpoint event the acting domain's own observation `eqvE (dom e)` already contains everything
the event reads: its capability, the endpoint's queue (it holds a capability), the records of the queued
threads (queue members are visible to holders), its own thread. So the two runs compute the same
change from equal inputs, and `eqvE u` for every observer `u` follows.
-/
namespace Synthyrion.NIE
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Synthyrion.NIX Classical

theorem thr_same_set (s p : KState) (z : Nat) (g : Thread → Thread) :
    ∀ x, s.threads x = p.threads x → (s.setThread z g).threads x = (p.setThread z g).threads x := by
  intro x hx
  by_cases e : x = z
  · subst e; exact setThread_threads_eq s p x g hx
  · rw [setThread_ne g e, setThread_ne g e]; exact hx

theorem hE2_gen (cfg : CfgX) (u : Nat) (s s' p p' : KState) (h1 : eqvE cfg u s p) (chg : Nat → Prop)
    (hin : ∀ x, chg x → s.threads x = p.threads x)
    (hun : ∀ x, ¬ chg x → s'.threads x = s.threads x ∧ p'.threads x = p.threads x) :
    ∀ x, (InTr cfg u s' x ∨ InTr cfg u p' x) → s.threads x = p.threads x := by
  intro x hx
  by_cases hc : chg x
  · exact hin x hc
  · obtain ⟨e1, e2⟩ := hun x hc
    rcases hx with ⟨th, e, hth, hb, ho⟩ | ⟨th, e, hth, hb, ho⟩
    · exact h1.2.2.2 x (Or.inl ⟨th, e, by rw [← e1]; exact hth, hb, ho⟩)
    · exact h1.2.2.2 x (Or.inr ⟨th, e, by rw [← e2]; exact hth, hb, ho⟩)

/-- Shape of step consistency for an endpoint event: the same pointwise change of thread records and the same
new queue are applied in both runs. -/
theorem eqvE_sc_ep_shape (cfg : CfgX) (u e0 : Nat) (s s' p p' : KState) (hIs : Inv s) (hIp : Inv p)
    (hCs : CompE cfg s) (hCp : CompE cfg p) (h1 : eqvE cfg u s p) (hO : eqvO cfg u s' p')
    (hsl : s'.slots = s.slots) (hip : ∀ e', e' ≠ e0 → s'.ipc e' = s.ipc e' ∧ p'.ipc e' = p.ipc e')
    (hnew : s'.ipc e0 = p'.ipc e0)
    (hsame : ∀ x, s.threads x = p.threads x → s'.threads x = p'.threads x)
    (hnewmem : ∀ q x, s'.ipc e0 = some (.ep q) → x ∈ q → s.threads x = p.threads x)
    (hE2 : ∀ x, (InTr cfg u s' x ∨ InTr cfg u p' x) → s.threads x = p.threads x) :
    eqvE cfg u s' p' := by
  refine ⟨hO, fun e he => ?_, fun e q x he hq hx => ?_, fun x hx => hsame x (hE2 x hx)⟩
  · by_cases hee : e = e0
    · subst hee; exact hnew
    · have hv : VisEp cfg u s e := (visEp_slots cfg u hsl e).1 he
      rw [(hip e hee).1, (hip e hee).2]
      exact h1.2.1 e hv
  · by_cases hee : e = e0
    · subst hee; exact hsame x (hnewmem q x hq hx)
    · have hv : VisEp cfg u s e := (visEp_slots cfg u hsl e).1 he
      have hq' : s.ipc e = some (.ep q) := by rw [← (hip e hee).1]; exact hq
      exact hsame x (h1.2.2.1 e q x hv hq' hx)

theorem scE_send (cfg : CfgX) (x0 a v u : Nat) (s s' p p' : KState) (hIs : Inv s) (hIp : Inv p)
    (hCs : CompE cfg s) (hCp : CompE cfg p) (hs : Step (.user x0 (.send a v)) s s')
    (hp : Step (.user x0 (.send a v)) p p') (h1 : eqvE cfg u s p)
    (h2 : eqvE cfg (cfg.domT x0) s p) : eqvE cfg u s' p' := by
  have hslot := h2.1.2.2.2.1 (x0, a) rfl
  have hx0 : s.threads x0 = p.threads x0 := h2.1.2.1 x0 rfl
  cases hs with
  | @sendRecvr _ _ _ _ c r rs thr hcur hsl hk hw hq hr hb =>
    cases hp with
    | @sendRecvr _ _ _ _ c' r' rs' thr' hcur' hsl' hk' hw' hq' hr' hb' =>
      rw [hsl, hsl'] at hslot
      have hcc : c = c' := Option.some.inj hslot
      subst hcc
      have hvis : VisEp cfg (cfg.domT x0) s c.obj := ⟨a, x0, c, rfl, hsl, hk, rfl⟩
      have hipc : s.ipc c.obj = p.ipc c.obj := h2.2.1 c.obj hvis
      obtain ⟨hrr, hrs⟩ := List.cons.inj (Ipc.ep.inj (Option.some.inj (hq.symm.trans (hipc.trans hq'))))
      subst hrr; subst hrs
      have hmem : ∀ x, x ∈ r :: rs → s.threads x = p.threads x := fun x hx => h2.2.2.1 c.obj _ x hvis hq hx
      refine eqvE_sc_ep_shape cfg u c.obj s _ p _ hIs hIp hCs hCp h1
        ⟨h1.1.1, thrO_set_sc cfg s p r _ u h1.1.2.1 (fun _ => hmem r (by simp)),
          ipc_upd_scO cfg s p c.obj _ _ u h1.1.2.2.1 (fun _ => rfl), h1.1.2.2.2.1, h1.1.2.2.2.2⟩
        rfl (fun e' hne => ⟨upd_other _ _ _ _ hne, upd_other _ _ _ _ hne⟩) (by simp [upd])
        (thr_same_set s p r _) (fun q x hq2 hx => ?_) ?_
      · have : q = rs := by
          have h3 : (some (Ipc.ep rs) : Option Ipc) = some (Ipc.ep q) := by
            simpa [upd] using hq2
          exact (Ipc.ep.inj (Option.some.inj h3)).symm
        subst this
        exact hmem x (List.mem_cons_of_mem _ hx)
      · refine hE2_gen cfg u s _ p _ h1 (fun x => x = r) (fun x hx => hx ▸ hmem r (by simp))
          (fun x hx => ⟨setThread_ne _ hx, setThread_ne _ hx⟩)
    | @sendBlock _ _ _ _ c' q' hcur' hsl' hk' hw' hq' hall' =>
      rw [hsl, hsl'] at hslot
      have hcc : c = c' := Option.some.inj hslot
      subst hcc
      have hvis : VisEp cfg (cfg.domT x0) s c.obj := ⟨a, x0, c, rfl, hsl, hk, rfl⟩
      have hipc : s.ipc c.obj = p.ipc c.obj := h2.2.1 c.obj hvis
      have hqq : r :: rs = q' := Ipc.ep.inj (Option.some.inj (hq.symm.trans (hipc.trans hq')))
      subst hqq
      have hth : s.threads r = p.threads r := h2.2.2.1 c.obj _ r hvis hq (by simp)
      obtain ⟨th'', hth'', hst''⟩ := hall' r (by simp)
      rw [← hth, hr] at hth''
      have := Option.some.inj hth''
      subst this
      rw [hb] at hst''
      cases hst''
  | @sendBlock _ _ _ _ c q hcur hsl hk hw hq hall =>
    cases hp with
    | @sendRecvr _ _ _ _ c' r' rs' thr' hcur' hsl' hk' hw' hq' hr' hb' =>
      rw [hsl, hsl'] at hslot
      have hcc : c = c' := Option.some.inj hslot
      subst hcc
      have hvis : VisEp cfg (cfg.domT x0) s c.obj := ⟨a, x0, c, rfl, hsl, hk, rfl⟩
      have hipc : s.ipc c.obj = p.ipc c.obj := h2.2.1 c.obj hvis
      have hqq : q = r' :: rs' := Ipc.ep.inj (Option.some.inj (hq.symm.trans (hipc.trans hq')))
      subst hqq
      have hth : s.threads r' = p.threads r' := h2.2.2.1 c.obj _ r' hvis hq (by simp)
      obtain ⟨th'', hth'', hst''⟩ := hall r' (by simp)
      rw [hth, hr'] at hth''
      have := Option.some.inj hth''
      subst this
      rw [hb'] at hst''
      cases hst''
    | @sendBlock _ _ _ _ c' q' hcur' hsl' hk' hw' hq' hall' =>
      rw [hsl, hsl'] at hslot
      have hcc : c = c' := Option.some.inj hslot
      subst hcc
      have hvis : VisEp cfg (cfg.domT x0) s c.obj := ⟨a, x0, c, rfl, hsl, hk, rfl⟩
      have hipc : s.ipc c.obj = p.ipc c.obj := h2.2.1 c.obj hvis
      have hqq : q = q' := Ipc.ep.inj (Option.some.inj (hq.symm.trans (hipc.trans hq')))
      subst hqq
      have hmem : ∀ x, x ∈ q → s.threads x = p.threads x := fun x hx => h2.2.2.1 c.obj _ x hvis hq hx
      refine eqvE_sc_ep_shape cfg u c.obj s _ p _ hIs hIp hCs hCp h1
        ⟨curViewO_none_sc cfg u h1.1.1 rfl rfl rfl rfl rfl rfl,
          thrO_set_sc cfg s p x0 _ u h1.1.2.1 (fun _ => hx0),
          ipc_upd_scO cfg s p c.obj _ _ u h1.1.2.2.1 (fun _ => rfl), h1.1.2.2.2.1, h1.1.2.2.2.2⟩
        rfl (fun e' hne => ⟨upd_other _ _ _ _ hne, upd_other _ _ _ _ hne⟩) (by simp [upd])
        (thr_same_set s p x0 _) (fun q2 x hq2 hx => ?_) ?_
      · have : q2 = q ++ [x0] := by
          have h3 : (some (Ipc.ep (q ++ [x0])) : Option Ipc) = some (Ipc.ep q2) := by
            simpa [upd] using hq2
          exact (Ipc.ep.inj (Option.some.inj h3)).symm
        subst this
        rcases List.mem_append.1 hx with hx | hx
        · exact hmem x hx
        · simp at hx; subst hx; exact hx0
      · refine hE2_gen cfg u s _ p _ h1 (fun x => x = x0) (fun x hx => hx ▸ hx0)
          (fun x hx => ⟨setThread_ne _ hx, setThread_ne _ hx⟩)

end Synthyrion.NIE

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE4
/-!
# Synchronous endpoints, part 5: local respect of send and receive
-/
namespace Synthyrion.NIE
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Synthyrion.NIX Classical

/-- Generic shape of local respect for an endpoint event: only endpoint `e0` and a few thread records change,
none of them visible to `u`. -/
theorem eqvE_of_ep_change (cfg : CfgX) (u : Nat) (s s' : KState) (e0 : Nat) (hI : Inv s)
    (hO : eqvO cfg u s s') (hnv : ¬ VisEp cfg u s e0)
    (hip : ∀ e', e' ≠ e0 → s'.ipc e' = s.ipc e')
    (hA : ∀ x th, s.threads x = some th → s'.threads x ≠ s.threads x →
      (∀ e1, th.st = .blockedSend e1 → cfg.domN e1 ≠ u) ∧ (∀ e', EpBlk th.st e' → e' = e0))
    (hB : ∀ x th, s'.threads x = some th → s'.threads x ≠ s.threads x →
      ∀ e1, th.st = .blockedSend e1 → cfg.domN e1 ≠ u) : eqvE cfg u s s' := by
  refine ⟨hO, fun e he => ?_, fun e q x he hq hx => ?_, fun x hx => ?_⟩
  · have hne : e ≠ e0 := fun h => hnv (h ▸ he)
    exact (hip e hne).symm
  · obtain ⟨th, hth, hb⟩ := hI.ipc.ep_mem e q x hq hx
    by_cases hc : s'.threads x = s.threads x
    · exact hc.symm
    · have := (hA x th hth hc).2 e hb
      exact absurd (this ▸ he) hnv
  · rcases hx with ⟨th, e, hth, hb, ho⟩ | ⟨th, e, hth, hb, ho⟩
    · by_cases hc : s'.threads x = s.threads x
      · exact hc.symm
      · exact absurd ho ((hA x th hth hc).1 e hb)
    · by_cases hc : s'.threads x = s.threads x
      · exact hc.symm
      · exact absurd ho (hB x th hth hc e hb)

theorem setThread_cases {s : KState} {x y : Nat} {g : Thread → Thread} {th' : Thread}
    (h : (s.setThread x g).threads y = some th') :
    (y = x ∧ ∃ th, s.threads x = some th ∧ th' = g th) ∨ (y ≠ x ∧ s.threads y = some th') := by
  by_cases e : y = x
  · subst e
    left
    refine ⟨rfl, ?_⟩
    rw [KState.setThread] at h
    simp only [if_true] at h
    cases hs : s.threads y with
    | none => rw [hs] at h; simp at h
    | some th0 =>
      rw [hs] at h
      simp at h
      exact ⟨th0, rfl, h.symm⟩
  · right
    refine ⟨e, ?_⟩
    rw [setThread_ne _ e] at h
    exact h

theorem lrE_send (cfg : CfgX) (t a v u : Nat) (s s' : KState) (hI : Inv s) (hC : CompE cfg s)
    (hs : Step (.user t (.send a v)) s s') (hn : ¬ cfg.fl (cfg.domT t) u) : eqvE cfg u s s' := by
  cases hs with
  | @sendRecvr _ _ _ _ c r rs thr hcur hsl hk hw hq hr hb =>
    have hcap := (hC.2.1 t a c hsl hk).2.1 hw
    have hnb : cfg.domN c.obj ≠ u := fun h => hn (h ▸ hcap.1)
    have hnv : ¬ VisEp cfg u s c.obj := by
      rintro ⟨i, y, c2, hy, hsl2, hk2, ho2⟩
      have := hC.2.2.2.2 t a c y i c2 hsl hk hsl2 hk2 ho2.symm
      rw [hy] at this
      exact hn this
    have hrd : cfg.domT r = cfg.domN c.obj := hC.2.2.2.1 r thr c.obj hr hb
    have hnr : cfg.domT r ≠ u := hrd ▸ hnb
    refine eqvE_of_ep_change cfg u s _ c.obj hI
      ⟨rfl, fun y hy => (thrO_set_lr cfg s r _ u hnr y hy).symm,
        fun n hn' => (ipc_upd_lrO cfg s c.obj _ u hnb n hn').symm, fun x _ => rfl, fun n _ => rfl⟩
      hnv (fun e' hne => upd_other _ _ _ _ hne) ?_ ?_
    · intro x th hx hne
      have hxr : x = r := Classical.byContradiction fun h => hne (setThread_ne _ h)
      subst hxr
      rw [hr] at hx
      have := Option.some.inj hx
      subst this
      refine ⟨fun e1 h => (by rw [hb] at h; cases h), fun e' h => ?_⟩
      rcases h with h | h
      · rw [hb] at h; cases h
      · rw [hb] at h; cases h; rfl
    · intro x th hx hne e1 h1
      have hxr : x = r := Classical.byContradiction fun h => hne (setThread_ne _ h)
      subst hxr
      rw [setThread_self _ hr] at hx
      have := Option.some.inj hx
      subst this
      simp at h1
  | @sendBlock _ _ _ _ c q hcur hsl hk hw hq hall =>
    have hcap := (hC.2.1 t a c hsl hk).2.1 hw
    have hnb : cfg.domN c.obj ≠ u := fun h => hn (h ▸ hcap.1)
    have hnv : ¬ VisEp cfg u s c.obj := by
      rintro ⟨i, y, c2, hy, hsl2, hk2, ho2⟩
      have := hC.2.2.2.2 t a c y i c2 hsl hk hsl2 hk2 ho2.symm
      rw [hy] at this
      exact hn this
    have hnt : cfg.domT t ≠ u := fun h => hn (h ▸ cfg.refl _)
    obtain ⟨tht, hthr, hrun⟩ := hI.sched.cur_running t hcur
    refine eqvE_of_ep_change cfg u s _ c.obj hI
      ⟨curO_none_lr cfg u t s _ hcur hnt rfl rfl rfl,
        fun y hy => (thrO_set_lr cfg s t _ u hnt y hy).symm,
        fun n hn' => (ipc_upd_lrO cfg s c.obj _ u hnb n hn').symm, fun x _ => rfl, fun n _ => rfl⟩
      hnv (fun e' hne => upd_other _ _ _ _ hne) ?_ ?_
    · intro x th hx hne
      have hxr : x = t := Classical.byContradiction fun h => hne (setThread_ne _ h)
      subst hxr
      rw [hthr] at hx
      have := Option.some.inj hx
      subst this
      refine ⟨fun e1 h => (by rw [hrun] at h; cases h), fun e' h => ?_⟩
      rcases h with h | h <;> rw [hrun] at h <;> cases h
    · intro x th hx hne e1 h1
      have hxr : x = t := Classical.byContradiction fun h => hne (setThread_ne _ h)
      subst hxr
      rw [setThread_self _ hthr] at hx
      have := Option.some.inj hx
      subst this
      simp at h1
      rw [← h1]
      exact hnb

theorem lrE_recv (cfg : CfgX) (t a u : Nat) (s s' : KState) (hI : Inv s) (hC : CompE cfg s)
    (hs : Step (.user t (.recv a)) s s') (hn : ¬ cfg.fl (cfg.domT t) u) : eqvE cfg u s s' := by
  have hnt : cfg.domT t ≠ u := fun h => hn (h ▸ cfg.refl _)
  cases hs with
  | @recvSender _ _ _ c r rs thr hcur hsl hk hrd hq hr hb =>
    have hdt : cfg.domT t = cfg.domN c.obj := ((hC.2.1 t a c hsl hk).2.2) hrd
    have hnb : cfg.domN c.obj ≠ u := hdt ▸ hnt
    have hnv : ¬ VisEp cfg u s c.obj := by
      rintro ⟨i, y, c2, hy, hsl2, hk2, ho2⟩
      have := hC.2.2.2.2 t a c y i c2 hsl hk hsl2 hk2 ho2.symm
      rw [hy] at this
      exact hn this
    obtain ⟨_, i2, y2, c2, hy2, hsl2, hk2, ho2, hw2⟩ := hC.2.2.1 r thr c.obj hr hb
    have hnr : cfg.domT r ≠ u := by
      intro h
      exact hnv ⟨i2, y2, c2, by rw [hy2]; exact h, hsl2, hk2, ho2⟩
    have htr : t ≠ r := by
      intro h; subst h
      obtain ⟨th0, hth0, hrun⟩ := hI.sched.cur_running t hcur
      rw [hr] at hth0
      have := Option.some.inj hth0
      subst this
      rw [hrun] at hb; cases hb
    obtain ⟨tht, hthr, hrun⟩ := hI.sched.cur_running t hcur
    refine eqvE_of_ep_change cfg u s _ c.obj hI
      ⟨rfl, fun y hy => ?_, fun n hn' => (ipc_upd_lrO cfg s c.obj _ u hnb n hn').symm,
        fun x _ => rfl, fun n _ => rfl⟩
      hnv (fun e' hne => upd_other _ _ _ _ hne) ?_ ?_
    · show s.threads y = ((s.setThread r _).setThread t _).threads y
      rw [thrO_set_lr cfg (s.setThread r _) t _ u hnt y hy, thrO_set_lr cfg s r _ u hnr y hy]
    · intro x th hx hne
      by_cases hxr : x = r
      · subst hxr
        rw [hr] at hx
        have := Option.some.inj hx
        subst this
        refine ⟨fun e1 h => ?_, fun e' h => ?_⟩
        · rw [hb] at h
          have : e1 = c.obj := (TState.blockedSend.inj h).symm
          rw [this]; exact hnb
        · rcases h with h | h <;> rw [hb] at h
          · exact (TState.blockedSend.inj h).symm
          · cases h
      · by_cases hxt : x = t
        · subst hxt
          rw [hthr] at hx
          have := Option.some.inj hx
          subst this
          refine ⟨fun e1 h => ?_, fun e' h => ?_⟩
          · rw [hrun] at h; cases h
          · rcases h with h | h <;> rw [hrun] at h <;> cases h
        · exact absurd (by
            show ((s.setThread r _).setThread t _).threads x = s.threads x
            rw [setThread_ne _ hxt, setThread_ne _ hxr]) hne
    · intro x th hx hne e1 h1
      rcases setThread_cases hx with ⟨hxt, th1, hth1, hth_eq⟩ | ⟨hxt, hx2⟩
      · subst hxt
        rcases setThread_cases hth1 with ⟨htr', _⟩ | ⟨_, hth1'⟩
        · exact absurd htr' htr
        · rw [hthr] at hth1'
          have := Option.some.inj hth1'
          subst this
          subst hth_eq
          rw [hrun] at h1; cases h1
      · rcases setThread_cases hx2 with ⟨hxr, th2, hth2, hth_eq2⟩ | ⟨hxr, hx3⟩
        · subst hxr
          subst hth_eq2
          simp at h1
        · exact absurd (by
            show ((s.setThread r _).setThread t _).threads x = s.threads x
            rw [setThread_ne _ hxt, setThread_ne _ hxr]) hne
  | @recvBlock _ _ _ c q hcur hsl hk hrd hq hall =>
    have hdt : cfg.domT t = cfg.domN c.obj := ((hC.2.1 t a c hsl hk).2.2) hrd
    have hnb : cfg.domN c.obj ≠ u := hdt ▸ hnt
    have hnv : ¬ VisEp cfg u s c.obj := by
      rintro ⟨i, y, c2, hy, hsl2, hk2, ho2⟩
      have := hC.2.2.2.2 t a c y i c2 hsl hk hsl2 hk2 ho2.symm
      rw [hy] at this
      exact hn this
    obtain ⟨tht, hthr, hrun⟩ := hI.sched.cur_running t hcur
    refine eqvE_of_ep_change cfg u s _ c.obj hI
      ⟨curO_none_lr cfg u t s _ hcur hnt rfl rfl rfl,
        fun y hy => (thrO_set_lr cfg s t _ u hnt y hy).symm,
        fun n hn' => (ipc_upd_lrO cfg s c.obj _ u hnb n hn').symm, fun x _ => rfl, fun n _ => rfl⟩
      hnv (fun e' hne => upd_other _ _ _ _ hne) ?_ ?_
    · intro x th hx hne
      have hxr : x = t := Classical.byContradiction fun h => hne (setThread_ne _ h)
      subst hxr
      rw [hthr] at hx
      have := Option.some.inj hx
      subst this
      refine ⟨fun e1 h => (by rw [hrun] at h; cases h), fun e' h => ?_⟩
      rcases h with h | h <;> rw [hrun] at h <;> cases h
    · intro x th hx hne e1 h1
      have hxr : x = t := Classical.byContradiction fun h => hne (setThread_ne _ h)
      subst hxr
      rw [setThread_self _ hthr] at hx
      have := Option.some.inj hx
      subst this
      simp at h1

end Synthyrion.NIE

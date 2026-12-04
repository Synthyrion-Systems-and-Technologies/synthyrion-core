-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE7
/-!
# Synchronous endpoints, part 8: the endpoint policy is preserved by every event
-/
namespace Synthyrion.NIE
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Synthyrion.NIX Classical

theorem setThread_inv (s : KState) (z : Nat) (g : Thread → Thread) (x : Nat) (th' : Thread)
    (h : (s.setThread z g).threads x = some th') :
    (x = z ∧ ∃ th, s.threads z = some th ∧ th' = g th) ∨ (x ≠ z ∧ s.threads x = some th') := by
  by_cases e : x = z
  · subst e
    left
    refine ⟨rfl, ?_⟩
    cases hs : s.threads x with
    | none => simp [KState.setThread, hs] at h
    | some th0 =>
      refine ⟨th0, rfl, ?_⟩
      simp [KState.setThread, hs] at h
      exact h.symm
  · right
    exact ⟨e, by rw [setThread_ne g e] at h; exact h⟩

/-- Generic preservation of `CompE` for an endpoint step: the new thread records are either old blocked ones,
or carry their justification. -/
theorem compE_ep_step (cfg : CfgX) (s s' : KState) (hC : CompE cfg s) (hX : CompX cfg s')
    (hsl : s'.slots = s.slots)
    (hshape : ∀ e, (∃ q, s.ipc e = some (.ep q)) → ∃ q, s'.ipc e = some (.ep q))
    (hBS : ∀ x th' e, s'.threads x = some th' → th'.st = .blockedSend e →
      (∃ th, s.threads x = some th ∧ th.st = .blockedSend e) ∨
      ((cfg.fl (cfg.domT x) (cfg.domN e) ∧ cfg.fl (cfg.domN e) (cfg.domT x)) ∧
        ∃ i y c, cfg.domT y = cfg.domT x ∧ s.slots (y, i) = some c ∧ c.kind = .endpoint ∧ c.obj = e ∧
          c.rights.has R_WRITE))
    (hBR : ∀ x th' e, s'.threads x = some th' → th'.st = .blockedRecv e →
      (∃ th, s.threads x = some th ∧ th.st = .blockedRecv e) ∨ cfg.domT x = cfg.domN e) :
    CompE cfg s' := by
  refine ⟨hX, fun t i c hc hk => ?_, fun x th e hx hb => ?_, fun x th e hx hb => ?_,
    fun t i c t' i' c' h1 k1 h2 k2 ho => ?_⟩
  · rw [hsl] at hc
    obtain ⟨hq, h2, h3⟩ := hC.2.1 t i c hc hk
    exact ⟨hshape _ hq, h2, h3⟩
  · rcases hBS x th e hx hb with ⟨th0, h0, hb0⟩ | h
    · obtain ⟨f, i, y, c, a1, a2, a3, a4, a5⟩ := hC.2.2.1 x th0 e h0 hb0
      exact ⟨f, i, y, c, a1, by rw [hsl]; exact a2, a3, a4, a5⟩
    · obtain ⟨f, i, y, c, a1, a2, a3, a4, a5⟩ := h
      exact ⟨f, i, y, c, a1, by rw [hsl]; exact a2, a3, a4, a5⟩
  · rcases hBR x th e hx hb with ⟨th0, h0, hb0⟩ | h
    · exact hC.2.2.2.1 x th0 e h0 hb0
    · exact h
  · rw [hsl] at h1 h2
    exact hC.2.2.2.2 t i c t' i' c' h1 k1 h2 k2 ho

theorem compE_of_keeps (cfg : CfgX) (s s' : KState) (hC : CompE cfg s) (hK : Keeps s s')
    (hX : CompX cfg s') : CompE cfg s' := by
  obtain ⟨hsl, hip, hth⟩ := hK
  refine compE_ep_step cfg s s' hC hX hsl ?_ ?_ ?_
  · intro e ⟨q, hq⟩
    exact ⟨q, by rw [hip e q hq]; exact hq⟩
  · intro x th' e hx hb
    left
    exact ⟨th', hth.2 x th' e hx (Or.inl hb), hb⟩
  · intro x th' e hx hb
    left
    exact ⟨th', hth.2 x th' e hx (Or.inr hb), hb⟩

theorem upd_shape (ipc : Nat → Option Ipc) (e0 : Nat) (L : List Nat) :
    ∀ e, (∃ q, ipc e = some (.ep q)) → ∃ q, upd ipc e0 (some (.ep L)) e = some (.ep q) := by
  intro e hq
  by_cases he : e = e0
  · subst he; exact ⟨L, by simp [upd]⟩
  · rw [upd_other _ _ _ _ he]; exact hq

theorem compE_send (cfg : CfgX) (x0 a v : Nat) (s s' : KState) (hI : Inv s) (hC : CompE cfg s)
    (hs : Step (.user x0 (.send a v)) s s') : CompE cfg s' := by
  have hB : Bn cfg s := hC.1.2.2.2.1
  cases hs with
  | @sendRecvr _ _ _ _ c r rs thr hcur hsl hk hw hq hr hb =>
    refine compE_ep_step cfg s _ hC ?_ rfl (upd_shape _ _ _) ?_ ?_
    · exact compX_of cfg hC.1 ⟨rfl, rfl⟩
        (bn_cast cfg (bn_set cfg s hB r _ (fun th e hb => by simp at hb)) rfl)
        (domst_cast (domst_set s r _ (by intros; rfl)) rfl) (Or.inr ⟨rfl, rfl⟩)
    · intro x th' e hx hb
      rcases setThread_inv s r _ x th' hx with ⟨_, th, _, h2⟩ | ⟨_, h2⟩
      · subst h2; simp at hb
      · exact Or.inl ⟨th', h2, hb⟩
    · intro x th' e hx hb
      rcases setThread_inv s r _ x th' hx with ⟨_, th, _, h2⟩ | ⟨_, h2⟩
      · subst h2; simp at hb
      · exact Or.inl ⟨th', h2, hb⟩
  | @sendBlock _ _ _ _ c q hcur hsl hk hw hq hall =>
    have hE := hC.2.1 x0 a c hsl hk
    refine compE_ep_step cfg s _ hC ?_ rfl (upd_shape _ _ _) ?_ ?_
    · exact compX_of cfg hC.1 ⟨rfl, rfl⟩
        (bn_cast cfg (bn_set cfg s hB x0 _ (fun th e hb => by simp at hb)) rfl)
        (domst_cast (domst_set s x0 _ (by intros; rfl)) rfl) (Or.inl rfl)
    · intro x th' e hx hb
      rcases setThread_inv s x0 _ x th' hx with ⟨h1, th, _, h2⟩ | ⟨_, h2⟩
      · subst h1; subst h2
        have he : c.obj = e := by simpa using hb
        subst he
        exact Or.inr ⟨hE.2.1 hw, a, x, c, rfl, hsl, hk, rfl, hw⟩
      · exact Or.inl ⟨th', h2, hb⟩
    · intro x th' e hx hb
      rcases setThread_inv s x0 _ x th' hx with ⟨_, th, _, h2⟩ | ⟨_, h2⟩
      · subst h2; simp at hb
      · exact Or.inl ⟨th', h2, hb⟩

theorem compE_recv (cfg : CfgX) (x0 a : Nat) (s s' : KState) (hI : Inv s) (hC : CompE cfg s)
    (hs : Step (.user x0 (.recv a)) s s') : CompE cfg s' := by
  have hB : Bn cfg s := hC.1.2.2.2.1
  cases hs with
  | @recvSender _ _ _ c r rs thr hcur hsl hk hw hq hr hb =>
    have hB1 := bn_set cfg s hB r (fun th => { th with st := TState.ready }) (fun th e hb => by simp at hb)
    refine compE_ep_step cfg s _ hC ?_ rfl (upd_shape _ _ _) ?_ ?_
    · exact compX_of cfg hC.1 ⟨rfl, rfl⟩
        (bn_cast cfg (bn_set cfg _ hB1 x0 (fun th => { th with msg := thr.msg }) (fun th e hb => hb)) rfl)
        (domst_cast (domst_trans (domst_set s r _ (by intros; rfl)) (domst_set _ x0 _ (by intros; rfl))) rfl)
        (Or.inr ⟨rfl, rfl⟩)
    · intro x th' e hx hb
      rcases setThread_inv _ x0 _ x th' hx with ⟨h1, th, hth, h2⟩ | ⟨n1, h2⟩
      · subst h1; subst h2
        rcases setThread_inv s r _ x th hth with ⟨_, th0, h0, h3⟩ | ⟨_, h3⟩
        · subst h3; simp at hb
        · exact Or.inl ⟨th, h3, hb⟩
      · rcases setThread_inv s r _ x th' h2 with ⟨_, th0, h0, h3⟩ | ⟨_, h3⟩
        · subst h3; simp at hb
        · exact Or.inl ⟨th', h3, hb⟩
    · intro x th' e hx hb
      rcases setThread_inv _ x0 _ x th' hx with ⟨h1, th, hth, h2⟩ | ⟨n1, h2⟩
      · subst h1; subst h2
        rcases setThread_inv s r _ x th hth with ⟨_, th0, h0, h3⟩ | ⟨_, h3⟩
        · subst h3; simp at hb
        · exact Or.inl ⟨th, h3, hb⟩
      · rcases setThread_inv s r _ x th' h2 with ⟨_, th0, h0, h3⟩ | ⟨_, h3⟩
        · subst h3; simp at hb
        · exact Or.inl ⟨th', h3, hb⟩
  | @recvBlock _ _ _ c q hcur hsl hk hw hq hall =>
    have hE := hC.2.1 x0 a c hsl hk
    refine compE_ep_step cfg s _ hC ?_ rfl (upd_shape _ _ _) ?_ ?_
    · exact compX_of cfg hC.1 ⟨rfl, rfl⟩
        (bn_cast cfg (bn_set cfg s hB x0 _ (fun th e hb => by simp at hb)) rfl)
        (domst_cast (domst_set s x0 _ (by intros; rfl)) rfl) (Or.inl rfl)
    · intro x th' e hx hb
      rcases setThread_inv s x0 _ x th' hx with ⟨_, th, _, h2⟩ | ⟨_, h2⟩
      · subst h2; simp at hb
      · exact Or.inl ⟨th', h2, hb⟩
    · intro x th' e hx hb
      rcases setThread_inv s x0 _ x th' hx with ⟨h1, th, _, h2⟩ | ⟨_, h2⟩
      · subst h1; subst h2
        have he : c.obj = e := by simpa using hb
        subst he
        exact Or.inr (hE.2.2 hw)
      · exact Or.inl ⟨th', h2, hb⟩

theorem nstepE_good (cfg : CfgX) (e : EvE) (s s' : KState) (h : nstepE cfg e s s') :
    Inv s' ∧ CompE cfg s' := by
  obtain ⟨hI, hC, hs, hx⟩ := h
  refine ⟨inv_step hs hI, ?_⟩
  cases e with
  | old e0 =>
    exact compE_of_keeps cfg s s' hC (old_keeps e0 s s' hI hs hx)
      (nstepX_good cfg e0 s s' ⟨hI, hC.1, hs, hx⟩).2
  | send t a v => exact compE_send cfg t a v s s' hI hC hs
  | recv t a => exact compE_recv cfg t a s s' hI hC hs

end Synthyrion.NIE

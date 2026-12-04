-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE6
/-!
# Synchronous endpoints, part 7: step consistency of receive
-/
namespace Synthyrion.NIE
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Synthyrion.NIX Classical

theorem scE_recv (cfg : CfgX) (x0 a u : Nat) (s s' p p' : KState) (hIs : Inv s) (hIp : Inv p)
    (hCs : CompE cfg s) (hCp : CompE cfg p) (hs : Step (.user x0 (.recv a)) s s')
    (hp : Step (.user x0 (.recv a)) p p') (h1 : eqvE cfg u s p)
    (h2 : eqvE cfg (cfg.domT x0) s p) : eqvE cfg u s' p' := by
  have hslot := h2.1.2.2.2.1 (x0, a) rfl
  have hx0 : s.threads x0 = p.threads x0 := h2.1.2.1 x0 rfl
  cases hs with
  | @recvSender _ _ _ c r rs thr hcur hsl hk hw hq hr hb =>
    cases hp with
    | @recvSender _ _ _ c' r' rs' thr' hcur' hsl' hk' hw' hq' hr' hb' =>
      rw [hsl, hsl'] at hslot
      have hcc : c = c' := Option.some.inj hslot
      subst hcc
      have hvis : VisEp cfg (cfg.domT x0) s c.obj := ⟨a, x0, c, rfl, hsl, hk, rfl⟩
      have hipc : s.ipc c.obj = p.ipc c.obj := h2.2.1 c.obj hvis
      obtain ⟨hrr, hrs⟩ := List.cons.inj (Ipc.ep.inj (Option.some.inj (hq.symm.trans (hipc.trans hq'))))
      subst hrr; subst hrs
      have hmem : ∀ x, x ∈ r :: rs → s.threads x = p.threads x := fun x hx => h2.2.2.1 c.obj _ x hvis hq hx
      have hthr : thr = thr' := Option.some.inj ((hr.symm.trans (hmem r (by simp))).trans hr')
      subst hthr
      have hin : ∀ y, cfg.domT y = u → (s.setThread r (fun th => { th with st := .ready })).threads y
          = (p.setThread r (fun th => { th with st := .ready })).threads y :=
        thrO_set_sc cfg s p r _ u h1.1.2.1 (fun _ => hmem r (by simp))
      refine eqvE_sc_ep_shape cfg u c.obj s _ p _ hIs hIp hCs hCp h1
        ⟨h1.1.1, thrO_set_sc cfg _ _ x0 _ u hin (fun _ => thr_same_set s p r _ x0 hx0),
          ipc_upd_scO cfg s p c.obj _ _ u h1.1.2.2.1 (fun _ => rfl), h1.1.2.2.2.1, h1.1.2.2.2.2⟩
        rfl (fun e' hne => ⟨upd_other _ _ _ _ hne, upd_other _ _ _ _ hne⟩) (by simp [upd])
        (fun x hx => thr_same_set _ _ x0 _ x (thr_same_set s p r _ x hx)) (fun q x hq2 hx => ?_) ?_
      · have : q = rs := by
          have h3 : (some (Ipc.ep rs) : Option Ipc) = some (Ipc.ep q) := by
            simpa [upd] using hq2
          exact (Ipc.ep.inj (Option.some.inj h3)).symm
        subst this
        exact hmem x (List.mem_cons_of_mem _ hx)
      · refine hE2_gen cfg u s _ p _ h1 (fun x => x = r ∨ x = x0)
          (fun x hx => by
            rcases hx with hx | hx
            · subst hx; exact hmem x (List.mem_cons_self ..)
            · subst hx; exact hx0)
          (fun x hx => ?_)
        have n1 : x ≠ r := fun h => hx (Or.inl h)
        have n2 : x ≠ x0 := fun h => hx (Or.inr h)
        exact ⟨Eq.trans (setThread_ne _ n2) (setThread_ne _ n1), Eq.trans (setThread_ne _ n2) (setThread_ne _ n1)⟩
    | @recvBlock _ _ _ c' q' hcur' hsl' hk' hw' hq' hall' =>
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
  | @recvBlock _ _ _ c q hcur hsl hk hw hq hall =>
    cases hp with
    | @recvSender _ _ _ c' r' rs' thr' hcur' hsl' hk' hw' hq' hr' hb' =>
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
    | @recvBlock _ _ _ c' q' hcur' hsl' hk' hw' hq' hall' =>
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

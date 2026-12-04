-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE2
/-!
# Synchronous endpoints, part 3: lifting the notification system, and the shared lemmas for send / recv
-/
namespace Synthyrion.NIE
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Synthyrion.NIX Classical

theorem visEp_slots (cfg : CfgX) (u : Nat) {s s' : KState} (h : s'.slots = s.slots) (e : Nat) :
    VisEp cfg u s' e ↔ VisEp cfg u s e := by
  unfold VisEp; rw [h]

theorem ep_shape (cfg : CfgX) (u : Nat) (s : KState) (hC : CompE cfg s) (e : Nat)
    (h : VisEp cfg u s e) : ∃ q, s.ipc e = some (.ep q) := by
  obtain ⟨i, y, c, hy, hsl, hk, ho⟩ := h
  obtain ⟨q, hq⟩ := (hC.2.1 y i c hsl hk).1
  exact ⟨q, by rw [← ho]; exact hq⟩

/-- A step that keeps endpoints and blocked records, and is `eqvO`-invisible to `u`, is `eqvE`-invisible. -/
theorem eqvE_of_keeps (cfg : CfgX) (u : Nat) (s s' : KState) (hI : Inv s) (hC : CompE cfg s)
    (hO : eqvO cfg u s s') (hK : Keeps s s') : eqvE cfg u s s' := by
  refine ⟨hO, fun e he => ?_, fun e q x he hq hx => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq⟩ := ep_shape cfg u s hC e he
    exact (hK.2.1 e q hq).symm
  · obtain ⟨th, hth, hb⟩ := hI.ipc.ep_mem e q x hq hx
    exact (hK.2.2.1 x th e hth hb).symm ▸ hth
  · rcases hx with ⟨th, e, hth, hb, _⟩ | ⟨th, e, hth, hb, _⟩
    · rw [hK.2.2.1 x th e hth (Or.inl hb)] at *; exact hth.symm ▸ rfl
    · have := hK.2.2.2 x th e hth (Or.inl hb)
      rw [this, hth]

end Synthyrion.NIE

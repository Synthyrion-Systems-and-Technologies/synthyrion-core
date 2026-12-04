-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIFault2
open Synthyrion.Spec Synthyrion.NIFault
-- PLANT: a fault reply with NO policy link between the replier's domain and the target's domain.
-- Local respect must fail: the target's thread record may be observed by a domain the replier cannot reach.
theorem plant_reply_no_policy (cfg : Cfg) (s : KState) (t k : Nat) (c : Cap) (u : Nat)
    (hn : ¬ cfg.fl (cfg.domT t) u) (hsl : s.slots (t, k) = some c) (hk : c.kind = .task) :
    eqvC cfg u s (s.setThread c.obj (fun x => { x with st := .ready })) := by
  refine ⟨rfl, fun x hx => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hx' : x ≠ c.obj := by
    intro e; subst e
    done
  exact (setThread_ne _ hx').symm

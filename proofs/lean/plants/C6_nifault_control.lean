-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIFault2
open Synthyrion.Spec Synthyrion.NIFault
-- CONTROL: the same reply claim WITH the compliance link (holder ~> target) is accepted.
theorem control_reply (cfg : Cfg) (s : KState) (t k : Nat) (c : Cap) (u : Nat)
    (hn : ¬ cfg.fl (cfg.domT t) u) (hlink : cfg.fl (cfg.domT t) (cfg.domT c.obj)) :
    eqvC cfg u s (s.setThread c.obj (fun x => { x with st := .ready })) := by
  refine ⟨rfl, fun x hx => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hx' : x ≠ c.obj := fun e => hn (cfg.trans _ _ _ hlink (e ▸ hx))
  exact (setThread_ne _ hx').symm

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.PartNI
open Synthyrion.PartNI
-- PLANT: a send that needs no channel (policy bypass). The unwinding "local respect" claim for the
-- receiver b, with no flow a -> b, must be unprovable: b's incoming mailbox visibly changes.
theorem plant_send_nochan (chan : Nat → Nat → Prop) (a b v : Nat) (s : St)
    (hn : ¬ flowD chan (.part a) (.part b)) :
    eqvD (.part b) s { s with box := fun x y => if x = a ∧ y = b then some v else s.box x y } := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  simp

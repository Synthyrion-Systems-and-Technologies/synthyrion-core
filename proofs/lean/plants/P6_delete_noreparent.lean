-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.InvStep
open Synthyrion.Spec
-- PLANT: delete forgets to re-parent the children of the deleted slot (dangling CDT edges).
theorem plant_delete_noreparent {s : KState} (h : CapInv s) (a : SlotRef) (c : Cap)
    (hc : s.slots a = some c) :
    CapInv { s with slots := upd s.slots a none,
                    parent := fun x => if x = a then none else s.parent x } :=
  capInv_delete h a c hc

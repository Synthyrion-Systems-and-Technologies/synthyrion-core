-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Reach
open Synthyrion.Spec
-- PLANT: "no user step ever changes object data". False: `write` changes it.
theorem plant_data_frozen {t : Nat} {op : Op} {s s' : KState} (h : Step (.user t op) s s') :
    s'.data = s.data := by
  cases h <;> first | rfl | skip

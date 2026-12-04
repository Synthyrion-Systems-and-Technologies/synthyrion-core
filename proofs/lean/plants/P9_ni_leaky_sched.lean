-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.PartNI
open Synthyrion.PartNI
-- PLANT: a scheduler whose next slice depends on partition 0's private state (a timing channel).
-- Two states that partition 1 cannot tell apart must NOT stay indistinguishable. Unprovable.
theorem plant_leaky_sched (s t : St) (h : eqvD (.part 1) s t) :
    eqvD .sched { s with cur := s.loc 0 } { t with cur := t.loc 0 } := by
  simp only [eqvD]

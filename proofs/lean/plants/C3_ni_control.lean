-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.PartNI
open Synthyrion.PartNI
-- CONTROL: the real (static, state-independent) schedule keeps partitions indistinguishable.
theorem control_sched (next : Nat → Nat) (s t : St) (h : eqvD (.part 1) s t) :
    eqvD .sched { s with cur := next s.cur } { t with cur := next t.cur } := by
  simp only [eqvD]; rw [h.1]

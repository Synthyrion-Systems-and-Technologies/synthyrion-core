-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Reach
open Synthyrion.Spec
-- PLANT: the scheduler's choice dominates EVERY ready thread, including those of other domains
-- (the old global scheduler). That is the timing channel A6 forbids; the domain scheduler only
-- guarantees dominance within the running domain, so this must be rejected.
theorem plant_global_dominance {s s' : KState} {u : Nat} (h : Step .sched s s') (hc : s'.cur = some u) :
    ∃ tu, s.preempt.threads u = some tu ∧ tu.st = .ready ∧
      ∀ v tv, s.preempt.threads v = some tv → tv.st = .ready → tu.dominates tv := by
  obtain ⟨tu, hu, hr, _, hb⟩ := schedule_best h hc
  exact ⟨tu, hu, hr, hb⟩

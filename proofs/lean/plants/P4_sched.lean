-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Reach
open Synthyrion.Spec
-- PLANT: "the scheduler picks the LOWEST strict priority". False.
theorem plant_sched_lowest {s s' : KState} {u : Nat} (h : Step .sched s s') (hc : s'.cur = some u) :
    ∃ tu, s.preempt.threads u = some tu ∧
      ∀ v tv, s.preempt.threads v = some tv → tv.st = .ready → tv.dom = s.curDom →
        tu.tier = .strict → tv.tier = .strict → tu.prio ≤ tv.prio := by
  obtain ⟨tu, hu, h1, _⟩ := schedule_strict_prio h hc
  exact ⟨tu, hu, h1⟩

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NISched4
import Synthyrion.Spec.Reach
open Synthyrion.Spec Synthyrion.NIFault Synthyrion.NISched
-- CONTROL: with CurDomOK (and the within-domain restriction) both claims are accepted.
theorem control_curdom (cfg : Cfg) (s : KState) (hI : Inv s) (hD : DomOK cfg s) (hCD : CurDomOK s)
    (c : Nat) (hc : s.cur = some c) : cfg.domT c = s.curDom := cur_dom_eq cfg s hI hD hCD c hc
theorem control_dominance {s s' : KState} {u : Nat} (h : Step .sched s s') (hc : s'.cur = some u) :
    ∃ tu, s.preempt.threads u = some tu ∧ tu.st = .ready ∧
      ∀ v tv, s.preempt.threads v = some tv → tv.st = .ready → tv.dom = s.curDom → tu.dominates tv := by
  obtain ⟨tu, hu, hr, _, hb⟩ := schedule_best h hc
  exact ⟨tu, hu, hr, hb⟩

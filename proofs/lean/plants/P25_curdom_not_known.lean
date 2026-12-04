-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NISched4
open Synthyrion.Spec Synthyrion.NIFault Synthyrion.NISched
-- PLANT: the running thread belongs to the running domain, WITHOUT the invariant CurDomOK that the
-- scheduler's own premise establishes. The claim is not derivable from Inv and DomOK alone.
theorem plant_curdom (cfg : Cfg) (s : KState) (hI : Inv s) (hD : DomOK cfg s) (c : Nat)
    (hc : s.cur = some c) : cfg.domT c = s.curDom := by
  obtain ⟨th, hth, _⟩ := hI.sched.cur_running c hc
  rw [← hD c th hth]
  done

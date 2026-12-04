-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIX6
import Synthyrion.Spec.Reach
open Synthyrion.Spec Synthyrion.NIX
-- PLANT: the client (domain 0) holds a WRITE capability to a notification owned by the server
-- (domain 2): a DIRECT BYPASS of the guard. The policy must forbid it: the chain has no 0 -> 2 edge.
def cfgB : CfgX := chainCfg (fun t => t) (fun n => if n = 5 then 2 else 1) (fun n => n)
def sB : KState := { initState with
  slots := fun x => if x = (0, 0) then some ⟨.notification, 5, R_WRITE⟩ else none }
theorem plant_bypass_allowed (c : Cap) (hc : sB.slots (0, 0) = some c) :
    cfgB.fl (cfgB.domT 0) (cfgB.domN c.obj) := by
  simp [sB] at hc
  subst hc
  simp [cfgB, chainCfg, chainFl]
  done

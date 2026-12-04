-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE9
import Synthyrion.Spec.Reach
open Synthyrion.Spec Synthyrion.NIX Synthyrion.NIE
-- PLANT: the client (domain 0) and the server (domain 2) both hold WRITE capabilities to ONE endpoint (7).
-- A shared queue is shared state: two senders could signal each other through it. The policy must forbid
-- this: the chain has no 0 <-> 2 edge. (CompE's clause Ed demands the flow; the claim below drops it.)
def cfgP : CfgX := epChainCfg (fun t => t) (fun n => if n = 7 then 1 else 3) (fun n => n)
def sP : KState := { initState with
  slots := fun x => if x = (0, 0) ∨ x = (2, 0) then some ⟨.endpoint, 7, R_WRITE⟩ else none }
theorem plant_shared_ep_allowed (c c' : Cap) (h1 : sP.slots (0, 0) = some c) (h2 : sP.slots (2, 0) = some c') :
    cfgP.fl (cfgP.domT 0) (cfgP.domT 2) := by
  simp [sP] at h1 h2
  simp [cfgP, epChainCfg, epChainFl]
  done

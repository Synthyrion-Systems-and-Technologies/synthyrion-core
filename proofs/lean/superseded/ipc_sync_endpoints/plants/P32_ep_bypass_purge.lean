-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE9
open Synthyrion.Spec Synthyrion.NIX Synthyrion.NIE Synthyrion.InfoFlowI
-- PLANT: a client send (domain 0) is claimed to REACH the server (domain 2) on its own, i.e. the purge
-- keeps it. It does not: the chain has no 0 -> 2 edge, so with no guard event after it the purge drops it.
theorem plant_client_send_reaches_server (domT domN domI : Nat → Nat) (t a v : Nat) (ht : domT t = 0) :
    (sysE (epChainCfg domT domN domI)).ipurge (2 : Nat) [EvE.send t a v] = [EvE.send t a v] := by
  have k : ∃ w, (sysE (epChainCfg domT domN domI)).Src [] (2 : Nat) w ∧
      (sysE (epChainCfg domT domN domI)).flow ((sysE (epChainCfg domT domN domI)).dom (EvE.send t a v)) w := by
    refine ⟨(2 : Nat), rfl, ?_⟩
    show epChainFl (domT t) 2
    rw [ht]
    done
  simp only [NISysI.ipurge, if_pos k]
  rfl

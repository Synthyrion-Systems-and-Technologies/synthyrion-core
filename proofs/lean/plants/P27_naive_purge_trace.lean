-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.PartNII
open Synthyrion.PartNI Synthyrion.InfoFlowI
-- PLANT: the client's send is claimed purged from the server's view EVEN THOUGH the filter forwards
-- it afterwards (the naive "drop every event that cannot flow directly" purge). False.
theorem plant_client_dropped (next : Nat → Nat) (v w : Nat) :
    (sysI next chainChan).ipurge (.part 2) [Ev.send 0 1 v, Ev.send 1 2 w] = [Ev.send 1 2 w] := by
  have h2 : ∃ x, (sysI next chainChan).Src [] (.part 2) x ∧
      (sysI next chainChan).flow ((sysI next chainChan).dom (Ev.send 1 2 w)) x :=
    ⟨.part 2, rfl, chain_flows.2⟩
  have h1 : ∃ x, (sysI next chainChan).Src [Ev.send 1 2 w] (.part 2) x ∧
      (sysI next chainChan).flow ((sysI next chainChan).dom (Ev.send 0 1 v)) x :=
    ⟨.part 1, Or.inr ⟨rfl, h2⟩, chain_flows.1⟩
  simp only [NISysI.ipurge, if_pos h1, if_pos h2]
  done

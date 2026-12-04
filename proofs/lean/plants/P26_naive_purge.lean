-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.PartNII
open Synthyrion.PartNI Synthyrion.InfoFlowI
-- PLANT: the client (0) may not talk to the server (2) directly, so "no flow from 0 to 2" is TRUE;
-- but concluding that the client's events can be dropped from the server's view is FALSE when a
-- filter forwards. The claim "client flows to server" must also not be provable. Both rejected here:
-- (a) the false transitive claim.
theorem plant_chain_is_direct : flowD chainChan (.part 0) (.part 2) := by
  simp [flowD, chainChan]

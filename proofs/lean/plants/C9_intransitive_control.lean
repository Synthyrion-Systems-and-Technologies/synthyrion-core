-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.PartNII
open Synthyrion.PartNI Synthyrion.InfoFlowI
-- CONTROL: the true statements about the chain are accepted.
theorem control_no_direct : ¬ flowD chainChan (.part 0) (.part 2) := client_not_server
theorem control_alone (next : Nat → Nat) (v : Nat) :
    (sysI next chainChan).ipurge (.part 2) [Ev.send 0 1 v] = [] := client_alone_invisible next v

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIX6
open Synthyrion.Spec Synthyrion.NIX
-- PLANT: a signal into the server's notification (5, domain 2) is claimed invisible to the server.
-- It is not: the server owns what changed. Local respect must not hold without the policy link.
def cfgB2 : CfgX := chainCfg (fun t => t) (fun n => if n = 5 then 2 else 1) (fun n => n)
theorem plant_bypass_lr (s : KState) (hr : ∀ r w rs, s.ipc 5 = some (.ntfn w (r :: rs)) → cfgB2.domT r ≠ 2) :
    eqvO cfgB2 2 s (s.doSignal 5) :=
  doSignalO_lr cfgB2 s 5 2 (by decide) hr

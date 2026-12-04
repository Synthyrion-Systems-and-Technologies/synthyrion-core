-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIX6
open Synthyrion.Spec Synthyrion.NIX
-- CONTROL: a signal into the GUARD's notification (6, domain 1) IS invisible to the server (domain 2).
def cfgG : CfgX := chainCfg (fun t => t) (fun n => if n = 5 then 2 else 1) (fun n => n)
theorem control_guard_lr (s : KState) (hr : ∀ r w rs, s.ipc 6 = some (.ntfn w (r :: rs)) → cfgG.domT r ≠ 2) :
    eqvO cfgG 2 s (s.doSignal 6) :=
  doSignalO_lr cfgG s 6 2 (by decide) hr
theorem control_chain_no_bypass : ¬ cfgG.fl 0 2 := chain_no_bypass

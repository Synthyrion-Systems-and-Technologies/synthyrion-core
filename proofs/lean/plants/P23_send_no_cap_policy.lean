-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIComb4
open Synthyrion.Spec Synthyrion.NIFault Synthyrion.NIComb
-- PLANT: local respect of a blocking send whose endpoint is in a domain the sender has NO link to.
theorem plant_send_no_cap_policy (cfg : Cfg) (s : KState) (u e x0 : Nat) (q : List Nat)
    (hn : ¬ cfg.fl (cfg.domT x0) u) :
    ∀ n, cfg.fl (cfg.domN n) u → s.ipc n = upd s.ipc e (some (.ep (q ++ [x0]))) n :=
  fun n hn' => (ipc_upd_lr cfg s e _ u (by done) n hn').symm

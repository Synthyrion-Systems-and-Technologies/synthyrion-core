-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIComb4
open Synthyrion.Spec Synthyrion.NIFault Synthyrion.NIComb
-- PLANT: step consistency of a blocking send WITHOUT the fact that the two states agree on the queue
-- (that fact comes from the policy link between the endpoint's domain and the sender's domain).
theorem plant_send_no_queue (cfg : Cfg) (s t : KState) (u e x0 : Nat) (q q' : List Nat)
    (h1 : eqvC cfg u s t) (hf : cfg.fl (cfg.domT x0) u)
    (hq : s.ipc e = some (.ep q)) (hq' : t.ipc e = some (.ep q')) :
    ∀ n, cfg.fl (cfg.domN n) u →
      upd s.ipc e (some (.ep (q ++ [x0]))) n = upd t.ipc e (some (.ep (q' ++ [x0]))) n :=
  ipc_upd_sc cfg s t e _ _ u h1.2.2.1 (fun _ => by done)

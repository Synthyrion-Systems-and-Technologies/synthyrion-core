-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIComb4
open Synthyrion.Spec Synthyrion.NIFault Synthyrion.NIComb
-- CONTROL: the same two claims WITH the policy facts are accepted.
theorem control_send_queue (cfg : Cfg) (s t : KState) (u e x0 : Nat) (q q' : List Nat)
    (h1 : eqvC cfg u s t) (hqq : q = q') :
    ∀ n, cfg.fl (cfg.domN n) u →
      upd s.ipc e (some (.ep (q ++ [x0]))) n = upd t.ipc e (some (.ep (q' ++ [x0]))) n :=
  ipc_upd_sc cfg s t e _ _ u h1.2.2.1 (fun _ => by rw [hqq])
theorem control_send_lr (cfg : Cfg) (s : KState) (u e x0 : Nat) (q : List Nat)
    (hlink : cfg.fl (cfg.domT x0) (cfg.domN e)) (hn : ¬ cfg.fl (cfg.domT x0) u) :
    ∀ n, cfg.fl (cfg.domN n) u → s.ipc n = upd s.ipc e (some (.ep (q ++ [x0]))) n :=
  fun n hn' => (ipc_upd_lr cfg s e _ u (fun h => hn (cfg.trans _ _ _ hlink h)) n hn').symm

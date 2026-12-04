-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE9
open Synthyrion.Spec Synthyrion.NIX Synthyrion.NIE
-- PLANT: "a send is invisible to every other domain" -- stated without the policy hypothesis
-- `¬ cfg.fl (cfg.domT t) u`. A send changes the endpoint queue and wakes a receiver; whoever may be
-- affected (the holder / owner side) can see it. The real theorem `lrE_send` needs the hypothesis.
theorem plant_send_always_invisible (cfg : CfgX) (t a v u : Nat) (s s' : KState) (hI : Inv s)
    (hC : CompE cfg s) (hs : Step (.user t (.send a v)) s s') : eqvE cfg u s s' :=
  lrE_send cfg t a v u s s' hI hC hs

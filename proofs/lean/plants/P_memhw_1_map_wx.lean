-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.VSpace
open Synthyrion.Spec
-- PLANT (PROOF-MEM-HW): `map` without the W^X premise. The VSpace invariant must not survive: the real lemma `vinv_map` needs `hnx`.
theorem plant_vs_map_wx {s : VS} (h : VInv s) {a0 : Nat} {asp : AS} {vaddr f : Nat} {r : Rights}
    (hasp : s.k.aspaces a0 = some asp) (hnone : asp vaddr = none) (hr : r.sub R_ALL) :
    VInv { s with k := { s.k with aspaces := upd s.k.aspaces a0 (some (upd asp vaddr (some (f, r)))) } } :=
  vinv_map h hasp hnone hr

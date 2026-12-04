-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.VSpace
open Synthyrion.Spec
-- PLANT (PROOF-MEM-HW): ASID assignment without the "this vspace has no ASID yet" premise. Injectivity must not survive.
theorem plant_vs_asid_dup {s : VS} (h : VInv s) {a vs0 : Nat} (hfree : s.asids a = none) :
    VInv { s with asids := upd s.asids a (some vs0) } :=
  vinv_assign h hfree

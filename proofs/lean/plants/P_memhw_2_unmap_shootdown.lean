-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.VSpace
open Synthyrion.Spec
-- PLANT (PROOF-MEM-HW): `unmap` that leaves the TLB alone. A cached translation of the removed page would survive: coherence is lost.
theorem plant_vs_unmap_no_shootdown {s : VS} (h : VInv s) {a0 : Nat} {asp : AS} {vaddr : Nat}
    (hasp : s.k.aspaces a0 = some asp) :
    VInv { s with k := { s.k with aspaces := upd s.k.aspaces a0 (some (upd asp vaddr none)) }, tlb := s.tlb } :=
  vinv_unmap h hasp

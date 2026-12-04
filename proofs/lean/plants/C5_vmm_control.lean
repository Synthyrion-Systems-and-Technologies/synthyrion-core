-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Vmm
open Aeneas Aeneas.Std Synthyrion.Refine.Vmm
-- CONTROL: true statements are accepted.
theorem control_pml4 (v : Std.U64) :
    synthyrion_vmm.pml4_index v ⦃ r => r.val = idx v.bv 39 ⦄ := pml4_index_refines v
theorem control_disjoint (pte : BitVec 64) :
    (pte &&& physMask) &&& (pte &&& ~~~physMask) = 0#64 := pte_addr_flags_disjoint pte

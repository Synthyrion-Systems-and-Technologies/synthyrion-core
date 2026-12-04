-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Vmm
open Aeneas Aeneas.Std Synthyrion.Refine.Vmm
-- PLANT: the PML4 index is taken at shift 38 instead of 39. False.
theorem plant_pml4_shift (v : Std.U64) :
    synthyrion_vmm.pml4_index v ⦃ r => r.val = idx v.bv 38 ⦄ := pml4_index_refines v

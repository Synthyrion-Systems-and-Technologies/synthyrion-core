-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Vmm
open Aeneas Aeneas.Std Synthyrion.Refine.Vmm
-- PLANT: pte_addr keeps ALL high bits (including the NX bit 63) instead of only bits 12..51. False.
theorem plant_pte_addr_nx (pte : Std.U64) :
    synthyrion_vmm.pte_addr pte ⦃ r => r.bv = pte.bv &&& 0xFFFFFFFFFFFFF000#64 ⦄ := pte_addr_refines pte

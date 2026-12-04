-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Vmm
open Aeneas Aeneas.Std Synthyrion.Refine.Vmm
-- PLANT: "canonical means below 2^48" (forgets the sign-extended upper half and the 47-bit boundary). False.
theorem plant_canonical_48 (v : Std.U64) :
    synthyrion_vmm.is_canonical v ⦃ b => b = true ↔ v.val < 281474976710656 ⦄ := is_canonical_refines v

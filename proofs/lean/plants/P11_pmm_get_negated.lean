-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Pmm
open Aeneas Aeneas.Std Synthyrion.Refine.Pmm
-- PLANT: the translated `FrameAllocator::get` returns the NEGATION of the bitmap bit. False.
theorem plant_get_negated (a : synthyrion_pmm.FrameAllocator) (frame : Std.Usize) :
    synthyrion_pmm.FrameAllocator.get a frame ⦃ b => b = !(bmGet (absBm a) frame.val) ⦄ :=
  get_refines a frame

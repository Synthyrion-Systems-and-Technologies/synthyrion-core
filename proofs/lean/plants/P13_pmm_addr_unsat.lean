-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Pmm
open Aeneas Aeneas.Std Synthyrion.Refine.Pmm
-- PLANT: `Frame::addr` is the plain (wrapping/unsaturated) product. False: it saturates.
theorem plant_addr_unsat (f : synthyrion_pmm.Frame) :
    synthyrion_pmm.Frame.addr f ⦃ r => r.val = f.val * 4096 ⦄ := addr_refines f

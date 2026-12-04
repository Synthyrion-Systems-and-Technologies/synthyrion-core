-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Pmm
open Synthyrion.Refine.Pmm
-- PLANT: "set f also marks every other frame allocated". False: set changes only frame f.
theorem plant_set_marks_all (bm : List (BitVec 64)) (f g : Nat) (hne : g ≠ f) :
    bmGet (bmSet bm f) g = true := bmGet_bmSet_ne bm f g hne

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Pmm
open Synthyrion.Refine.Pmm
-- CONTROL: the true statements are accepted.
theorem control_set_other (bm : List (BitVec 64)) (f g : Nat) (hne : g ≠ f) :
    bmGet (bmSet bm f) g = bmGet bm g := bmGet_bmSet_ne bm f g hne
theorem control_set_same (bm : List (BitVec 64)) (f : Nat) (h : f / 64 < bm.length) :
    bmGet (bmSet bm f) f = true := bmGet_bmSet_same bm f h

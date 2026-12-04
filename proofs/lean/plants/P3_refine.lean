-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Caps
open Synthyrion.Refine.Caps
-- PLANT: "Cap::attenuate returns the capability unchanged". False.
theorem plant_atten_id (c : synthyrion_caps.Cap) (keep : synthyrion_caps.Rights) :
    ∃ c', synthyrion_caps.Cap.attenuate c keep = Aeneas.Std.Result.ok c' ∧ absCap c' = absCap c := by
  obtain ⟨c', h, h2⟩ := attenuate_refines c keep
  exact ⟨c', h, h2⟩

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.VmmPerms
open Aeneas Aeneas.Std Synthyrion.Refine.VmmPerms
-- PLANT: a 3-entry walk (2 MiB page) is claimed to map a 4 KiB page. False.
theorem plant_pagesize (walk : Slice Std.U64) (h : walk.val.length = 3) :
    synthyrion_vmm.effective_perms walk ⦃ r => r = effSpec 4096#u64 walk.val true true false ⦄ := by
  have := effective_perms_refines walk
  simpa [effTop, h] using this

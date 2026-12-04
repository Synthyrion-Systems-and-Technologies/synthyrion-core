-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.AbiReal
open Synthyrion.Spec
-- PLANT (PROOF-MEM-HW): "the decoder accepts a capability-presenting call with depth 257". It refuses it (an 8-bit narrowing would have made it depth 1).
theorem plant_abi_depth_257_accepted (r : Regs) (h1 : r.rax = 1) (h2 : r.r9 = 257) : ∃ c, decode abiRows 1 r = .ok c :=
  (abi_decode_exact 1 r).mpr ⟨⟨1, 1, 1, true, true⟩, by decide +kernel, rfl, rfl, by rw [h1]; rfl,
    fun _ => by rw [h2]; exact ⟨by decide, by decide⟩⟩

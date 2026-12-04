-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.AbiReal
import Synthyrion.Spec.VSpace
import Synthyrion.Spec.HwAuth
open Synthyrion.Spec
-- CONTROLS (PROOF-MEM-HW): the same statements as the plants P_memhw_*, with their premises, must be accepted.
theorem ctl_vs_map_wx {s : VS} (h : VInv s) {a0 : Nat} {asp : AS} {vaddr f : Nat} {r : Rights}
    (hasp : s.k.aspaces a0 = some asp) (hnone : asp vaddr = none) (hr : r.sub R_ALL) (hnx : ¬ (r.has R_WRITE ∧ r.has R_EXECUTE)) :
    VInv { s with k := { s.k with aspaces := upd s.k.aspaces a0 (some (upd asp vaddr (some (f, r)))) } } :=
  vinv_map h hasp hnone hr hnx
theorem ctl_vs_asid {s : VS} (h : VInv s) {a vs0 : Nat} (hfree : s.asids a = none) (hnone : ∀ b, s.asids b ≠ some vs0) :
    VInv { s with asids := upd s.asids a (some vs0) } :=
  vinv_assign h hfree hnone
theorem ctl_abi_depth_64 (r : Regs) (h1 : r.rax = 1) (h2 : r.r9 = 64) : ∃ c, decode abiRows 1 r = .ok c :=
  (abi_decode_exact 1 r).mpr ⟨⟨1, 1, 1, true, true⟩, by decide +kernel, rfl, rfl, by rw [h1]; rfl,
    fun _ => by rw [h2]; exact ⟨by decide, by decide⟩⟩

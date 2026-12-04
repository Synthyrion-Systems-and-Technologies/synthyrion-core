-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Abi
import Synthyrion.Spec.AbiTable
/-!
# F28a on the real table: the generic ABI theorems instantiated at `abiRows` (generated from `synthyrion_abi/src/def.rs`)

The three side conditions of `Abi.lean` are DECIDED by the Lean kernel on the real 131-row table (`decide +kernel`: kernel evaluation, no
extra axiom): at most one row per (gate, selector), at most four arguments per row, every selector below 2^32.
-/
namespace Synthyrion.Spec

theorem abi_unique : Unique abiRows := by
  unfold Unique; decide +kernel

theorem abi_max_four : MaxFour abiRows := by
  unfold MaxFour; decide +kernel

theorem abi_selectors_small : ∀ x ∈ abiRows, x.sel < 2 ^ 32 := by
  decide +kernel

/-- **abi_decode_roundtrip (F28a, unbounded over calls, real table).** encode then decode is the identity on every valid call. -/
theorem abi_decode_roundtrip {c : DCall} (hc : ValidCall abiRows c) : decode abiRows c.gate (encode c) = .ok c :=
  decode_roundtrip abi_unique abi_max_four hc

/-- **abi_decode_exact (F28a, real table).** `decode` answers `ok` on EXACTLY the register images the ABI definition serves. -/
theorem abi_decode_exact (g : Nat) (r : Regs) : (∃ c, decode abiRows g r = .ok c) ↔ ValidRegs abiRows g r :=
  decode_valid_iff abi_unique g r

/-- **abi_invalid_refused (F28a, real table).** Every other register image is refused, with a stated reason. -/
theorem abi_invalid_refused {g : Nat} {r : Regs} (h : ¬ ValidRegs abiRows g r) : ∃ why, decode abiRows g r = .refused why :=
  decode_refuses abi_unique h

/-- **abi_ok_valid (F28a, real table).** Whatever decode returns is a valid call that round-trips. -/
theorem abi_ok_valid {g : Nat} {r : Regs} {c : DCall} (hd : decode abiRows g r = .ok c) :
    c.gate = g ∧ ValidCall abiRows c ∧ decode abiRows c.gate (encode c) = .ok c :=
  decode_ok_valid abi_unique abi_max_four hd

/-- **abi_no_selector_wrap (F28a, real table).** A selector at or above 2^32 is refused: no row can be reached by a wrapped selector. -/
theorem abi_no_selector_wrap {g : Nat} {r : Regs} (h : 2 ^ 32 ≤ r.rax.toNat) : ∃ why, decode abiRows g r = .refused why :=
  no_selector_wrap abi_unique abi_selectors_small h

/-- **abi_depth_257_refused (F28a, real table).** The kernel-gate `send` (selector 1, presents a capability) with depth 257 is refused
(an 8-bit narrowing would have turned it into depth 1). -/
theorem abi_depth_257_refused (r : Regs) (hsel : r.rax = 1) (hd : r.r9 = 257) : decode abiRows 1 r = .refused .badDepth := by
  have hr : r.rax.toNat = 1 := by rw [hsel]; rfl
  have h9 : r.r9.toNat = 257 := by rw [hd]; rfl
  refine depth_out_of_range_refused abi_unique (row := ⟨1, 1, 1, true, true⟩) ?_ rfl rfl rfl hr.symm (Or.inr (by omega))
  decide +kernel

/-- The real table has the rows the Rust ABI says: 131 rows, 117 on the kernel gate, 14 on the domain gate, 123 served. -/
theorem abi_table_counts : abiRows.length = 131 ∧ (abiRows.filter (·.gate = 1)).length = 117 ∧
    (abiRows.filter (·.gate = 2)).length = 14 ∧ (abiRows.filter (·.served)).length = 123 := by
  decide +kernel

end Synthyrion.Spec

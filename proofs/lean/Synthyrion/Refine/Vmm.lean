-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import SynthyrionVmm.Funs
/-!
# Refinement: `synthyrion_vmm` page-table arithmetic (PTE encode/decode, table indices, canonical test)

Each theorem says the machine-extracted Rust function never fails and computes exactly the stated
bit-vector expression; the closing theorems give the properties the paging code relies on (index
range, 4 KiB alignment of the encoded address, address and flag fields disjoint, canonical form).
-/
open Aeneas Aeneas.Std Result

namespace Synthyrion.Refine.Vmm

/-- Bits 12..51: the physical-address field of a PTE. -/
def physMask : BitVec 64 := 0x000FFFFFFFFFF000#64

theorem PHYS_MASK_val : synthyrion_vmm.PHYS_MASK = 4503599627366400#u64 := by
  unfold synthyrion_vmm.PHYS_MASK; rfl

theorem PHYS_MASK_bv : synthyrion_vmm.PHYS_MASK.bv = physMask := by
  rw [PHYS_MASK_val]; rfl

theorem PRESENT_val : synthyrion_vmm.PRESENT = ok 1#u64 := by
  unfold synthyrion_vmm.PRESENT; rfl

theorem make_pte_refines (phys flags : Std.U64) :
    synthyrion_vmm.make_pte phys flags ⦃ r => r.bv = (phys.bv &&& physMask) ||| (flags.bv &&& ~~~physMask) ⦄ := by
  unfold synthyrion_vmm.make_pte
  simp [lift, UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, PHYS_MASK_bv]

theorem pte_addr_refines (pte : Std.U64) :
    synthyrion_vmm.pte_addr pte ⦃ r => r.bv = pte.bv &&& physMask ⦄ := by
  unfold synthyrion_vmm.pte_addr
  simp [UScalar.bv_and, PHYS_MASK_bv]

theorem pte_flags_refines (pte : Std.U64) :
    synthyrion_vmm.pte_flags pte ⦃ r => r.bv = pte.bv &&& ~~~physMask ⦄ := by
  unfold synthyrion_vmm.pte_flags
  simp [lift, UScalar.bv_and, UScalar.bv_not, PHYS_MASK_bv]

theorem pte_present_refines (pte : Std.U64) :
    synthyrion_vmm.pte_present pte ⦃ b => b = true ↔ pte.bv &&& 1#64 ≠ 0#64 ⦄ := by
  unfold synthyrion_vmm.pte_present
  rw [PRESENT_val]
  simp [lift, bne_iff_ne, UScalar.eq_equiv_bv_eq, UScalar.bv_and]
  done

theorem page_offset_refines (v : Std.U64) :
    synthyrion_vmm.page_offset v ⦃ r => r.bv = v.bv &&& 4095#64 ⦄ := by
  unfold synthyrion_vmm.page_offset
  simp [UScalar.bv_and]
  done

/-- The index extracted at a given shift. -/
def idx (v : BitVec 64) (sh : Nat) : Nat := ((v >>> sh) &&& 511#64).toNat

theorem idx_lt (v : BitVec 64) (sh : Nat) : idx v sh < 512 := by
  unfold idx
  have := BitVec.toNat_and (v >>> sh) 511#64
  rw [this]
  exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)

theorem index_core (v : Std.U64) (sh : Nat) :
    ((v.bv >>> sh).toNat &&& 511) % 2 ^ System.Platform.numBits = v.val >>> sh &&& 511 := by
  rw [BitVec.toNat_ushiftRight]
  have h1 : ((v.bv.toNat >>> sh) &&& 511) < 512 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h2 : 512 ≤ 2 ^ System.Platform.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => simp [h]
    | inr h => simp [h]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h2)

theorem pml4_index_refines (v : Std.U64) :
    synthyrion_vmm.pml4_index v ⦃ r => r.val = idx v.bv 39 ⦄ := by
  unfold synthyrion_vmm.pml4_index
  simp [lift, core.num.U64.wrapping_shr, UScalar.wrapping_shr, UScalar.cast_val_eq]
  exact index_core v 39

theorem pdpt_index_refines (v : Std.U64) :
    synthyrion_vmm.pdpt_index v ⦃ r => r.val = idx v.bv 30 ⦄ := by
  unfold synthyrion_vmm.pdpt_index
  simp [lift, core.num.U64.wrapping_shr, UScalar.wrapping_shr, UScalar.cast_val_eq]
  exact index_core v 30

theorem pd_index_refines (v : Std.U64) :
    synthyrion_vmm.pd_index v ⦃ r => r.val = idx v.bv 21 ⦄ := by
  unfold synthyrion_vmm.pd_index
  simp [lift, core.num.U64.wrapping_shr, UScalar.wrapping_shr, UScalar.cast_val_eq]
  exact index_core v 21

theorem pt_index_refines (v : Std.U64) :
    synthyrion_vmm.pt_index v ⦃ r => r.val = idx v.bv 12 ⦄ := by
  unfold synthyrion_vmm.pt_index
  simp [lift, core.num.U64.wrapping_shr, UScalar.wrapping_shr, UScalar.cast_val_eq]
  exact index_core v 12

/-- Canonical x86-64 virtual addresses: bits 63..47 all equal. -/
theorem is_canonical_refines (v : Std.U64) :
    synthyrion_vmm.is_canonical v ⦃ b => b = true ↔
      v.val < 140737488355328 ∨ 18446603336221196288 ≤ v.val ⦄ := by
  unfold synthyrion_vmm.is_canonical
  simp [lift, core.num.U64.wrapping_shr, UScalar.wrapping_shr]
  have hv : v.val = v.bv.toNat := rfl
  split
  · rename_i h
    simp [U64.eq_equiv_bv_eq] at h ⊢
    bv_omega
  · rename_i h
    simp [U64.eq_equiv_bv_eq] at h ⊢
    bv_omega

/-! ### Properties the paging code relies on -/

/-- The encoded physical address is always 4 KiB aligned. -/
theorem pte_addr_aligned (pte : BitVec 64) : (pte &&& physMask) &&& 4095#64 = 0#64 := by
  have h : physMask &&& 4095#64 = 0#64 := by decide
  rw [BitVec.and_assoc, h, BitVec.and_zero]

/-- A PTE's address field and its flag field never overlap. -/
theorem pte_addr_flags_disjoint (pte : BitVec 64) :
    (pte &&& physMask) &&& (pte &&& ~~~physMask) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_zero]
  cases pte.getLsbD i <;> cases physMask.getLsbD i <;> simp

/-- `make_pte` keeps exactly the address bits of `phys` and the flag bits of `flags`. -/
theorem make_pte_addr (phys flags : BitVec 64) :
    ((phys &&& physMask) ||| (flags &&& ~~~physMask)) &&& physMask = phys &&& physMask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases phys.getLsbD i <;> cases flags.getLsbD i <;> cases physMask.getLsbD i <;> simp

theorem make_pte_flags (phys flags : BitVec 64) :
    ((phys &&& physMask) ||| (flags &&& ~~~physMask)) &&& ~~~physMask = flags &&& ~~~physMask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases phys.getLsbD i <;> cases flags.getLsbD i <;> cases physMask.getLsbD i <;> simp

/-- The four 9-bit table indices together determine the 36-bit virtual page number, and vice versa:
no two distinct pages share all four indices. -/
theorem idx_recombine (v : BitVec 64) :
    idx v 39 * 2 ^ 27 + idx v 30 * 2 ^ 18 + idx v 21 * 2 ^ 9 + idx v 12 =
      (v.toNat / 2 ^ 12) % 2 ^ 36 := by
  unfold idx
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e : ∀ x : Nat, x &&& (511#64).toNat = x % 512 := by
    intro x
    have := Nat.and_two_pow_sub_one_eq_mod x 9
    simpa using this
  rw [e, e, e, e]
  omega

end Synthyrion.Refine.Vmm

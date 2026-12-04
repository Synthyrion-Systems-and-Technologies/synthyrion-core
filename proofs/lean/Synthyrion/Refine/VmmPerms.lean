-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import SynthyrionVmm.Funs
import Synthyrion.Refine.Vmm
/-!
# Refinement: `synthyrion_vmm::effective_perms` (the permissions of a page-table walk)

The Rust function folds over the entries of the walk: writable = AND of the W bits, user = AND of the
U bits, no-execute = OR of the NX bits, any non-present entry gives `None`. `effSpec` is that fold on
lists; `effective_perms_refines` proves the extracted code (three identical loops, one per walk
length) equals it, by loop induction on the slice iterator.
-/
open Aeneas Aeneas.Std Result WP

namespace Synthyrion.Refine.VmmPerms
open Synthyrion.Refine.Vmm

theorem WRITABLE_val : synthyrion_vmm.WRITABLE = ok 2#u64 := by
  unfold synthyrion_vmm.WRITABLE; rfl
theorem USER_val : synthyrion_vmm.USER = ok 4#u64 := by
  unfold synthyrion_vmm.USER; rfl
theorem NO_EXECUTE_val : synthyrion_vmm.NO_EXECUTE = ok 9223372036854775808#u64 := by
  unfold synthyrion_vmm.NO_EXECUTE; rfl

/-- bit test: `e & m != 0`. -/
def bitSet (e : Std.U64) (m : BitVec 64) : Bool := decide (e.bv &&& m ≠ 0#64)

def effSpec (pb : Std.U64) : List Std.U64 → Bool → Bool → Bool → Option synthyrion_vmm.EffectivePerms
  | [], w, u, nx => some { readable := true, writable := w, executable := ¬ nx, user := u, page_bytes := pb }
  | e :: es, w, u, nx =>
      if bitSet e 1#64 then
        effSpec pb es (w && bitSet e 2#64) (u && bitSet e 4#64) (nx || bitSet e 9223372036854775808#64)
      else none

theorem bne_bitSet (e : Std.U64) (m : Std.U64) :
    ((e &&& m) != 0#u64) = bitSet e m.bv := by
  unfold bitSet
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, U64.eq_equiv_bv_eq, decide_eq_true_eq, UScalar.bv_and]
  rfl

theorem slice_len_val {T : Type} (s : Slice T) : (Slice.len s).val = s.val.length := by
  simp [Slice.len]

theorem loop0_spec (pb : Std.U64) (iter0 : core.slice.iter.Iter Std.U64) (w u nx : Bool)
    (hi : iter0.i ≤ iter0.slice.val.length) :
    synthyrion_vmm.effective_perms_loop0 iter0 pb w u nx ⦃ r =>
      r = effSpec pb (iter0.slice.val.drop iter0.i) w u nx ⦄ := by
  unfold synthyrion_vmm.effective_perms_loop0
  apply loop.spec_decr_nat
    (fun x : (core.slice.iter.Iter Std.U64 × Bool × Bool × Bool) => x.1.slice.val.length - x.1.i)
    (fun x => x.1.slice = iter0.slice ∧ x.1.i ≤ x.1.slice.val.length ∧
      effSpec pb (x.1.slice.val.drop x.1.i) x.2.1 x.2.2.1 x.2.2.2 =
        effSpec pb (iter0.slice.val.drop iter0.i) w u nx)
  · rintro ⟨it, w1, u1, nx1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold synthyrion_vmm.effective_perms_loop0.body
    simp only [core.slice.iter.IteratorSliceIter.next]
    by_cases hlt : it.i < (Slice.len it.slice).val
    · rw [slice_len_val] at hlt
      have hlt' : it.i < it.slice.val.length := hlt
      have hdrop : it.slice.val.drop it.i = it.slice[it.i] :: it.slice.val.drop (it.i + 1) := by
        rw [List.drop_eq_getElem_cons hlt']; rfl
      simp only [dif_pos (show it.i < (Slice.len it.slice).val by rw [slice_len_val]; exact hlt'),
        bind_ok]
      apply WP.spec_bind (pte_present_refines it.slice[it.i])
      intro b hb
      by_cases hbt : b = true
      · have bit1 : bitSet it.slice[it.i] 1#64 = true := by
          simp only [bitSet, decide_eq_true_eq]; exact hb.mp hbt
        rw [hdrop] at h3
        simp only [effSpec, bit1, if_true] at h3
        rw [if_pos hbt, WRITABLE_val, USER_val, NO_EXECUTE_val]
        simp only [bind_ok, lift]
        rw [WP.spec_ok]
        have c2 : (2#u64).bv = 2#64 := rfl
        have c4 : (4#u64).bv = 4#64 := rfl
        have c8 : (9223372036854775808#u64).bv = 9223372036854775808#64 := rfl
        refine ⟨⟨h1, ?_, ?_⟩, ?_⟩
        · simp only []; omega
        · simp only [bne_bitSet, c2, c4, c8]
          exact h3
        · simp only []; omega
      · have bit1 : bitSet it.slice[it.i] 1#64 = false := by
          simp only [bitSet, decide_eq_false_iff_not]
          intro h; exact hbt (hb.mpr h)
        rw [hdrop] at h3
        simp only [effSpec, bit1] at h3
        rw [if_neg hbt]
        rw [WP.spec_ok]
        simp only [Bool.false_eq_true, if_false] at h3
        exact h3
    · have hge : it.slice.val.length ≤ it.i := by
        rw [slice_len_val] at hlt; omega
      simp only [dif_neg hlt, bind_ok]
      refine (WP.spec_ok _).mpr ?_
      rw [List.drop_eq_nil_of_le hge] at h3
      simp only [effSpec] at h3
      exact h3
  · exact ⟨rfl, hi, rfl⟩

/-- The three loops (walk lengths 2, 3, 4) are the same code. -/
theorem loop1_eq : @synthyrion_vmm.effective_perms_loop1 = @synthyrion_vmm.effective_perms_loop0 := rfl
theorem loop2_eq : @synthyrion_vmm.effective_perms_loop2 = @synthyrion_vmm.effective_perms_loop0 := rfl

/-- Spec of the whole function: pick the page size from the walk length, then fold. -/
def effTop (l : List Std.U64) : Option synthyrion_vmm.EffectivePerms :=
  match l.length with
  | 2 => effSpec 1073741824#u64 l true true false
  | 3 => effSpec 2097152#u64 l true true false
  | 4 => effSpec 4096#u64 l true true false
  | _ => none

theorem into_iter_val (walk : Slice Std.U64) :
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter walk =
      ok { slice := walk, i := 0 } := by
  rfl

theorem effective_perms_refines (walk : Slice Std.U64) :
    synthyrion_vmm.effective_perms walk ⦃ r => r = effTop walk.val ⦄ := by
  unfold synthyrion_vmm.effective_perms effTop
  simp only [slice_len_val]
  split
  · rename_i heq
    have pb : (1#u64 <<< 30#i32) = ok 1073741824#u64 := by rfl
    rw [pb, into_iter_val]
    simp only [bind_ok]
    refine WP.spec_mono (loop0_spec 1073741824#u64 ⟨walk, 0⟩ true true false (Nat.zero_le _)) ?_
    intro r hr
    simp [heq] at hr ⊢
    exact hr
  · rename_i heq
    have pb : (1#u64 <<< 21#i32) = ok 2097152#u64 := by rfl
    rw [pb, into_iter_val, loop1_eq]
    simp only [bind_ok]
    refine WP.spec_mono (loop0_spec 2097152#u64 ⟨walk, 0⟩ true true false (Nat.zero_le _)) ?_
    intro r hr
    simp [heq] at hr ⊢
    exact hr
  · rename_i heq
    have pb : (1#u64 <<< 12#i32) = ok 4096#u64 := by rfl
    rw [pb, into_iter_val, loop2_eq]
    simp only [bind_ok]
    refine WP.spec_mono (loop0_spec 4096#u64 ⟨walk, 0⟩ true true false (Nat.zero_le _)) ?_
    intro r hr
    simp [heq] at hr ⊢
    exact hr
  · rename_i h2 h3 h4
    rw [WP.spec_ok]
    split <;> simp_all

end Synthyrion.Refine.VmmPerms

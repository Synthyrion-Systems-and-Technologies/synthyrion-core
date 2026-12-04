-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import SynthyrionPmm.Funs
/-!
# Refinement: `synthyrion_pmm` frame allocator (extracted by Charon + Aeneas)
-/
open Aeneas Aeneas.Std Result

namespace Synthyrion.Refine.Pmm

/-- The allocator's bitmap as a list of 64-bit words. -/
def absBm (a : synthyrion_pmm.FrameAllocator) : List (BitVec 64) := a.bitmap.val.map (·.bv)

/-- Abstract read of frame `f`: bit `f % 64` of word `f / 64`; a missing word reads as free. -/
def bmGet (bm : List (BitVec 64)) (f : Nat) : Bool :=
  match bm[f / 64]? with
  | some w => w.getLsbD (f % 64)
  | none => false

theorem slice_get_usize {T : Type} (s : Slice T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok (s.val[i.val]?) := by
  simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice]

theorem bit_test (w : BitVec 64) (k : Nat) (hk : k < 64) :
    (w &&& (1#64 <<< k) != 0#64) = w.getLsbD k := by
  by_cases h : w.getLsbD k = true
  · rw [h]
    simp only [bne_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun x => BitVec.getLsbD x k) h0
    simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk] at this
    have h2 : w[k] = true := by simpa [BitVec.getLsbD_eq_getElem hk] using h
    rw [h2] at this
    exact Bool.noConfusion this
  · have h' : w.getLsbD k = false := by simpa using h
    rw [h']
    have : w &&& (1#64 <<< k) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hik : i = k
      · subst hik; simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi]; simpa [BitVec.getLsbD_eq_getElem hi] using h'
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi]
        intro _ hle
        omega
    rw [this]; simp

theorem get_refines (a : synthyrion_pmm.FrameAllocator) (frame : Std.Usize) :
    synthyrion_pmm.FrameAllocator.get a frame ⦃ b => b = bmGet (absBm a) frame.val ⦄ := by
  unfold synthyrion_pmm.FrameAllocator.get
  step as ⟨i, hi⟩
  rw [slice_get_usize]
  simp [alloc.vec.Vec.deref, hi]
  cases hw : a.bitmap.val[frame.val / 64]? with
  | none => simp [bmGet, absBm, hw]
  | some w =>
    dsimp only
    step as ⟨i1, hi1⟩
    step as ⟨i2, hv2, hi2⟩
    simp only [Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand]
    simp
    have hk : frame.val % 64 < 64 := Nat.mod_lt _ (by decide)
    have e1 : bmGet (absBm a) frame.val = w.bv.getLsbD (frame.val % 64) := by
      simp [bmGet, absBm, List.getElem?_map, hw]
    rw [e1, ← bit_test w.bv _ hk]
    have e2 : i2.bv = 1#64 <<< (frame.val % 64) := by simpa [hi1] using hi2
    apply Bool.eq_iff_iff.2
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv_bv_eq, UScalar.bv_and, e2]
    rfl

/-- Abstract set of frame `f`'s bit (no-op when the word does not exist). -/
def bmSet (bm : List (BitVec 64)) (f : Nat) : List (BitVec 64) :=
  match bm[f / 64]? with
  | some w => bm.set (f / 64) (w ||| (1#64 <<< (f % 64)))
  | none => bm

theorem slice_get_mut_usize {T : Type} (s : Slice T) (i : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i = ok (s.val[i.val]?, s.set_opt i) := by
  simp [core.slice.Slice.get_mut]

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ j => simp [List.set_opt, ih]
theorem set_opt_none {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by  induction l generalizing i with  | nil => simp  | cons a t ih =>    cases i with    | zero => simp    | succ j => simp [List.set_opt, ih]

theorem set_refines (a : synthyrion_pmm.FrameAllocator) (frame : Std.Usize) :
    synthyrion_pmm.FrameAllocator.set a frame ⦃ a' => absBm a' = bmSet (absBm a) frame.val ⦄ := by
  unfold synthyrion_pmm.FrameAllocator.set
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨i, hi⟩
  simp only [slice_get_mut_usize, bind_tc_ok]
  cases hw : a.bitmap.val[frame.val / 64]? with
  | none =>
    have hw' : (a.bitmap.slice.val)[i.val]? = none := by rw [hi]; exact hw
    simp only [hw', bind_tc_ok]
    have hw2 : (a.bitmap.val.map (·.bv))[frame.val / 64]? = none := by simp [List.getElem?_map, hw]
    have e1 : (a.bitmap.slice.set_opt i none).val = a.bitmap.val := by
      rw [Slice.set_opt_val_eq, set_opt_none]; rfl
    simp
    unfold absBm
    simp only [bmSet, hw2]
    show ((a.bitmap.slice.set_opt i none).val.map (·.bv)) = _
    rw [e1]
  | some w =>
    have hw' : (a.bitmap.slice.val)[i.val]? = some w := by rw [hi]; exact hw
    simp only [hw', bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hv2, hi2⟩
    have hw2 : (a.bitmap.val.map (·.bv))[frame.val / 64]? = some w.bv := by
      simp [List.getElem?_map, hw]
    have e1 : (a.bitmap.slice.set_opt i (some (w ||| i2))).val =
        a.bitmap.val.set (frame.val / 64) (w ||| i2) := by
      rw [Slice.set_opt_val_eq, set_opt_some, hi]; rfl
    unfold absBm
    simp only [bmSet, hw2]
    show ((a.bitmap.slice.set_opt i (some (w ||| i2))).val.map (·.bv)) = _
    rw [e1, List.map_set]
    congr 1
    simp [hi2, hi1]

/-- Abstract clear of frame `f`'s bit. -/
def bmClear (bm : List (BitVec 64)) (f : Nat) : List (BitVec 64) :=
  match bm[f / 64]? with
  | some w => bm.set (f / 64) (w &&& ~~~(1#64 <<< (f % 64)))
  | none => bm

theorem clear_refines (a : synthyrion_pmm.FrameAllocator) (frame : Std.Usize) :
    synthyrion_pmm.FrameAllocator.clear a frame ⦃ a' => absBm a' = bmClear (absBm a) frame.val ⦄ := by
  unfold synthyrion_pmm.FrameAllocator.clear
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨i, hi⟩
  simp only [slice_get_mut_usize, bind_tc_ok]
  cases hw : a.bitmap.val[frame.val / 64]? with
  | none =>
    have hw' : (a.bitmap.slice.val)[i.val]? = none := by rw [hi]; exact hw
    simp only [hw', bind_tc_ok]
    have hw2 : (a.bitmap.val.map (·.bv))[frame.val / 64]? = none := by simp [List.getElem?_map, hw]
    have e1 : (a.bitmap.slice.set_opt i none).val = a.bitmap.val := by
      rw [Slice.set_opt_val_eq, set_opt_none]; rfl
    simp
    unfold absBm
    simp only [bmClear, hw2]
    show ((a.bitmap.slice.set_opt i none).val.map (·.bv)) = _
    rw [e1]
  | some w =>
    have hw' : (a.bitmap.slice.val)[i.val]? = some w := by rw [hi]; exact hw
    simp only [hw', bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hv2, hi2⟩
    have hw2 : (a.bitmap.val.map (·.bv))[frame.val / 64]? = some w.bv := by
      simp [List.getElem?_map, hw]
    have e1 : (a.bitmap.slice.set_opt i (some (w &&& ~~~i2))).val =
        a.bitmap.val.set (frame.val / 64) (w &&& ~~~i2) := by
      rw [Slice.set_opt_val_eq, set_opt_some, hi]; rfl
    unfold absBm
    simp only [bmClear, hw2]
    show ((a.bitmap.slice.set_opt i (some (w &&& ~~~i2))).val.map (·.bv)) = _
    rw [e1, List.map_set]
    congr 1
    simp [hi2, hi1]

/-- `Frame::addr` is the saturating product with the 4 KiB frame size (and cannot fail). -/
theorem addr_refines (f : synthyrion_pmm.Frame) :
    synthyrion_pmm.Frame.addr f ⦃ r => r.val = min (f.val * 4096) (2 ^ 64 - 1) ⦄ := by
  unfold synthyrion_pmm.Frame.addr
  simp only [lift, bind_tc_ok]
  have hF : synthyrion_pmm.FRAME_SIZE.val = 4096 := by
    unfold synthyrion_pmm.FRAME_SIZE; rfl
  have hc : (UScalar.cast .U64 f).val = f.val := by
    rw [UScalar.cast_val_eq]
    have hb := f.hBounds
    cases System.Platform.numBits_eq with
    | inl h => simp [h] at hb ⊢; omega
    | inr h => simp [h] at hb ⊢; exact hb
  unfold core.num.U64.saturating_mul
  simp
  rw [hF]
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

/-- `Frame::containing` is the page number of the address. -/
theorem containing_refines (addr : Std.U64) :
    synthyrion_pmm.Frame.containing addr ⦃ r => r.val = (addr.val / 4096) % 2 ^ System.Platform.numBits ⦄ := by
  unfold synthyrion_pmm.Frame.containing
  have hF : synthyrion_pmm.FRAME_SIZE.val = 4096 := by
    unfold synthyrion_pmm.FRAME_SIZE; rfl
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  simp [UScalar.cast_val_eq, hi, hF]

/-! ### The abstract bitmap operations do what an allocator needs -/

theorem or_bit_same (w : BitVec 64) (k : Nat) (hk : k < 64) :
    (w ||| (1#64 <<< k)).getLsbD k = true := by
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hk]

theorem or_bit_ne (w : BitVec 64) (k j : Nat) (hjk : j ≠ k) :
    (w ||| (1#64 <<< k)).getLsbD j = w.getLsbD j := by
  have h1 : j < k ∨ j - k ≠ 0 := by omega
  rcases h1 with h | h <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, h]

theorem and_not_bit_same (w : BitVec 64) (k : Nat) (hk : k < 64) :
    (w &&& ~~~(1#64 <<< k)).getLsbD k = false := by
  simp [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hk]

theorem and_not_bit_ne (w : BitVec 64) (k j : Nat) (hjk : j ≠ k) :
    (w &&& ~~~(1#64 <<< k)).getLsbD j = w.getLsbD j := by
  have h1 : j < k ∨ j - k ≠ 0 := by omega
  by_cases hj : j < 64
  · rcases h1 with h | h <;> simp [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hj, h]
  · simp [BitVec.getLsbD_and, BitVec.getLsbD_not, hj]
    exact BitVec.getLsbD_of_ge w j (by omega)

theorem bmSet_length (bm : List (BitVec 64)) (f : Nat) : (bmSet bm f).length = bm.length := by
  unfold bmSet; split <;> simp

theorem bmClear_length (bm : List (BitVec 64)) (f : Nat) : (bmClear bm f).length = bm.length := by
  unfold bmClear; split <;> simp

/-- After `set f`, frame `f` reads as allocated. -/
theorem bmGet_bmSet_same (bm : List (BitVec 64)) (f : Nat) (h : f / 64 < bm.length) :
    bmGet (bmSet bm f) f = true := by
  have hw : bm[f / 64]? = some bm[f / 64] := by simp [h]
  have e : (bm.set (f / 64) (bm[f / 64] ||| (1#64 <<< (f % 64))))[f / 64]? =
      some (bm[f / 64] ||| (1#64 <<< (f % 64))) := by simp [h]
  unfold bmSet bmGet
  rw [hw]
  simp only []
  rw [e]
  exact or_bit_same _ _ (Nat.mod_lt _ (by decide))

/-- `set f` changes no other frame. -/
theorem bmGet_bmSet_ne (bm : List (BitVec 64)) (f g : Nat) (hne : g ≠ f) :
    bmGet (bmSet bm f) g = bmGet bm g := by
  unfold bmSet
  cases hw : bm[f / 64]? with
  | none => simp only []
  | some w =>
    simp only []
    unfold bmGet
    by_cases hd : g / 64 = f / 64
    · have hm : g % 64 ≠ f % 64 := by omega
      have hlen : f / 64 < bm.length := (List.getElem?_eq_some_iff.1 hw).1
      have e : (bm.set (f / 64) (w ||| (1#64 <<< (f % 64))))[f / 64]? =
          some (w ||| (1#64 <<< (f % 64))) := by simp [hlen]
      rw [hd, e, hw]
      exact or_bit_ne w _ _ hm
    · rw [List.getElem?_set_ne (Ne.symm hd)]

/-- After `clear f`, frame `f` reads as free. -/
theorem bmGet_bmClear_same (bm : List (BitVec 64)) (f : Nat) (h : f / 64 < bm.length) :
    bmGet (bmClear bm f) f = false := by
  have hw : bm[f / 64]? = some bm[f / 64] := by simp [h]
  have e : (bm.set (f / 64) (bm[f / 64] &&& ~~~(1#64 <<< (f % 64))))[f / 64]? =
      some (bm[f / 64] &&& ~~~(1#64 <<< (f % 64))) := by simp [h]
  unfold bmClear bmGet
  rw [hw]
  simp only []
  rw [e]
  exact and_not_bit_same _ _ (Nat.mod_lt _ (by decide))

/-- `clear f` changes no other frame. -/
theorem bmGet_bmClear_ne (bm : List (BitVec 64)) (f g : Nat) (hne : g ≠ f) :
    bmGet (bmClear bm f) g = bmGet bm g := by
  unfold bmClear
  cases hw : bm[f / 64]? with
  | none => simp only []
  | some w =>
    simp only []
    unfold bmGet
    by_cases hd : g / 64 = f / 64
    · have hm : g % 64 ≠ f % 64 := by omega
      have hlen : f / 64 < bm.length := (List.getElem?_eq_some_iff.1 hw).1
      have e : (bm.set (f / 64) (w &&& ~~~(1#64 <<< (f % 64))))[f / 64]? =
          some (w &&& ~~~(1#64 <<< (f % 64))) := by simp [hlen]
      rw [hd, e, hw]
      exact and_not_bit_ne w _ _ hm
    · rw [List.getElem?_set_ne (Ne.symm hd)]

end Synthyrion.Refine.Pmm

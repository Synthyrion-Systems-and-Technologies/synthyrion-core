-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
/-!
# F28a: the syscall ABI decode is a total function with a proven round trip (PROOF-MEM-HW)

The ABI definition (`crates/synthyrion_abi/src/def.rs`, the `CALLS` table; table generated into `AbiTable.lean` by
`extract/gen_abi_table.py`, which also fails on drift and cross-checks the append-only golden list) fixes the register convention:

* kernel gate (the `syscall` instruction; it has no software-interrupt vector): `rax` = selector, `rdi` = the presented capability's address (`cptr`), `r9` = its depth in bits (1 ..= 64),
  `rsi, rdx, r10, r8` = arguments; a row that presents no capability ignores `rdi` and `r9`;
* domain gate (`int 0x81`): `rax` = selector, `rdi, rsi, rdx, r10` = arguments.

`decode` reads a register image into a call or REFUSES it; it is a Lean function, hence total: it answers on every one of the
2^448 register images. `encode` writes the canonical image of a call. Proven (UNBOUNDED, spec level, for ANY table satisfying the
two decidable side conditions `Unique` and `MaxFour`, then instantiated to the real table with the kernel checking both):

* `decode_roundtrip`      decode (encode c) = ok c for every valid call (so `encode` is injective on valid calls);
* `decode_valid_iff`      decode answers `ok` EXACTLY on the register images the definition serves: a selector of a served row of that
  gate (matched on all 64 bits of `rax`, so a selector above 2^32 never wraps onto a small one), and for a capability-presenting
  kernel row a depth 1 ..= 64 (so 0, 65 and 257 are refused, never narrowed);
* `decode_ok_valid`       every call decode returns is a valid call, and decoding its canonical image gives the same call.

What this is NOT: it does not prove the Rust dispatcher (`microkernel/src/gate.rs`) implements the convention (that is
`synthyrion_abi/tests/wired_matches_dispatcher.rs` plus the gate tests), and "served" is the table's `Status::Wired`.
-/
namespace Synthyrion.Spec

/-- One row of the ABI definition (generated). -/
structure AbiRow where
  gate : Nat
  sel : Nat
  nargs : Nat
  hasCap : Bool
  served : Bool
  deriving DecidableEq

/-- The register image of a trap. -/
structure Regs where
  rax : BitVec 64
  rdi : BitVec 64
  rsi : BitVec 64
  rdx : BitVec 64
  r10 : BitVec 64
  r8 : BitVec 64
  r9 : BitVec 64

/-- A decoded call. -/
structure DCall where
  gate : Nat
  sel : Nat
  cptr : BitVec 64
  depth : BitVec 64
  args : List (BitVec 64)

inductive Refusal | notServed | badDepth
  deriving DecidableEq

inductive Decoded
  | ok (c : DCall)
  | refused (why : Refusal)

/-- The argument registers of a gate, in order. -/
def argRegs (g : Nat) (r : Regs) : List (BitVec 64) :=
  if g = 1 then [r.rsi, r.rdx, r.r10, r.r8] else [r.rdi, r.rsi, r.rdx, r.r10]

def isKernelCap (g : Nat) (row : AbiRow) : Prop := g = 1 ∧ row.hasCap = true

instance (g : Nat) (row : AbiRow) : Decidable (isKernelCap g row) := inferInstanceAs (Decidable (_ ∧ _))

/-- The served row a register image selects: gate, served, and ALL 64 bits of `rax` equal the selector. -/
def rowOf (rows : List AbiRow) (g : Nat) (r : Regs) : Option AbiRow :=
  rows.find? (fun row => row.gate == g && row.served && row.sel == r.rax.toNat)

/-- **decode**: total; every register image is either a call or a named refusal. -/
def decode (rows : List AbiRow) (g : Nat) (r : Regs) : Decoded :=
  match rowOf rows g r with
  | none => .refused .notServed
  | some row =>
      if isKernelCap g row ∧ (r.r9.toNat = 0 ∨ 64 < r.r9.toNat) then .refused .badDepth
      else .ok { gate := g, sel := row.sel,
                 cptr := if isKernelCap g row then r.rdi else 0,
                 depth := if isKernelCap g row then r.r9 else 0,
                 args := (argRegs g r).take row.nargs }

/-- The canonical register image of a call. -/
def encode (c : DCall) : Regs :=
  let a0 := c.args.getD 0 0
  let a1 := c.args.getD 1 0
  let a2 := c.args.getD 2 0
  let a3 := c.args.getD 3 0
  if c.gate = 1 then
    { rax := BitVec.ofNat 64 c.sel, rdi := c.cptr, r9 := c.depth, rsi := a0, rdx := a1, r10 := a2, r8 := a3 }
  else
    { rax := BitVec.ofNat 64 c.sel, rdi := a0, rsi := a1, rdx := a2, r10 := a3, r8 := 0, r9 := 0 }

/-- The table side conditions: at most one row per (gate, selector); at most four arguments. -/
def Unique (rows : List AbiRow) : Prop :=
  ∀ y ∈ rows, ∀ x ∈ rows, y.gate = x.gate → y.sel = x.sel → y = x

def MaxFour (rows : List AbiRow) : Prop := ∀ x ∈ rows, x.nargs ≤ 4

/-- A valid call: a served row of its gate, exactly that many arguments, a canonical capability address and a depth in 1 ..= 64
when the row presents a capability (zero otherwise). -/
def ValidCall (rows : List AbiRow) (c : DCall) : Prop :=
  c.sel < 2 ^ 64 ∧ ∃ row ∈ rows, row.gate = c.gate ∧ row.served = true ∧ row.sel = c.sel ∧
    c.args.length = row.nargs ∧
    (isKernelCap c.gate row → 1 ≤ c.depth.toNat ∧ c.depth.toNat ≤ 64) ∧
    (¬ isKernelCap c.gate row → c.cptr = 0 ∧ c.depth = 0)

/-- A register image the definition serves, stated WITHOUT `decode` or `find?`. -/
def ValidRegs (rows : List AbiRow) (g : Nat) (r : Regs) : Prop :=
  ∃ row ∈ rows, row.gate = g ∧ row.served = true ∧ row.sel = r.rax.toNat ∧
    (isKernelCap g row → 1 ≤ r.r9.toNat ∧ r.r9.toNat ≤ 64)

/-! ## Lemmas on `find?` -/

theorem find_unique {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α), x ∈ l → p x = true →
    (∀ y ∈ l, p y = true → y = x) → l.find? p = some x := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
      intro x hx hpx huniq
      by_cases hpa : p a = true
      · have := huniq a (List.mem_cons_self) hpa
        subst this
        simp [hpa]
      · have hax : a ≠ x := by intro e; subst e; exact hpa hpx
        have hxt : x ∈ t := by
          rcases List.mem_cons.mp hx with e | e
          · exact absurd e.symm hax
          · exact e
        have hpa' : p a = false := by simpa using hpa
        show (match p a with | true => some a | false => t.find? p) = some x
        rw [hpa']
        exact ih x hxt hpx (fun y hy hpy => huniq y (List.mem_cons_of_mem _ hy) hpy)

theorem rowOf_eq {rows : List AbiRow} (hu : Unique rows) {g : Nat} {r : Regs} {row : AbiRow}
    (hm : row ∈ rows) (hg : row.gate = g) (hs : row.served = true) (hsel : row.sel = r.rax.toNat) :
    rowOf rows g r = some row := by
  unfold rowOf
  apply find_unique _ rows row hm
  · simp [hg, hs, hsel]
  · intro y hy hpy
    simp only [Bool.and_eq_true, beq_iff_eq] at hpy
    exact hu y hy row hm (by rw [hpy.1.1, hg]) (by rw [hpy.2, hsel])

theorem take_pad (l : List (BitVec 64)) (h : l.length ≤ 4) :
    [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0].take l.length = l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;> simp_all

/-! ## The theorems -/

/-- **decode_roundtrip (unbounded).** Encoding a valid call and decoding it gives the call back. -/
theorem decode_roundtrip {rows : List AbiRow} (hu : Unique rows) (h4 : MaxFour rows) {c : DCall}
    (hc : ValidCall rows c) : decode rows c.gate (encode c) = .ok c := by
  obtain ⟨hlt, row, hm, hg, hs, hsel, hlen, hdep, hcan⟩ := hc
  have hsel' : row.sel = (encode c).rax.toNat := by
    simp only [encode]; split <;> simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hsel]
  have hrow := rowOf_eq (r := encode c) hu hm hg hs hsel'
  have hn4 := h4 row hm
  have hargs : (argRegs c.gate (encode c)).take row.nargs = c.args := by
    unfold argRegs encode
    by_cases hg1 : c.gate = 1
    · simp only [hg1, if_true]; rw [← hlen]; exact take_pad c.args (by omega)
    · simp only [hg1, if_false]; rw [← hlen]; exact take_pad c.args (by omega)
  have hrdi : isKernelCap c.gate row → (encode c).rdi = c.cptr := fun hk => by
    have : c.gate = 1 := hk.1
    simp [encode, this]
  have hr9 : isKernelCap c.gate row → (encode c).r9 = c.depth := fun hk => by
    have : c.gate = 1 := hk.1
    simp [encode, this]
  simp only [decode, hrow]
  by_cases hk : isKernelCap c.gate row
  · have hd := hdep hk
    have hr9' : ¬ ((encode c).r9.toNat = 0 ∨ 64 < (encode c).r9.toNat) := by
      rw [hr9 hk]; omega
    have hcn : ¬ (isKernelCap c.gate row ∧ ((encode c).r9.toNat = 0 ∨ 64 < (encode c).r9.toNat)) :=
      fun h => hr9' h.2
    rw [if_neg hcn]
    simp only [hk, ite_true, hargs, hrdi hk, hr9 hk, hsel]
  · have hcn : ¬ (isKernelCap c.gate row ∧ ((encode c).r9.toNat = 0 ∨ 64 < (encode c).r9.toNat)) :=
      fun h => hk h.1
    obtain ⟨h0, h1⟩ := hcan hk
    rw [if_neg hcn]
    simp only [hk, ite_false, hargs, hsel]
    cases c with
    | mk g s cp d a => simp_all


/-- **decode_valid_iff (unbounded).** `decode` answers `ok` exactly on the register images the definition serves; every other
image is refused (`notServed` when no served row of that gate has that selector in all 64 bits, `badDepth` when a capability-
presenting kernel row has a depth outside 1 ..= 64). -/
theorem decode_valid_iff {rows : List AbiRow} (hu : Unique rows) (g : Nat) (r : Regs) :
    (∃ c, decode rows g r = .ok c) ↔ ValidRegs rows g r := by
  constructor
  · rintro ⟨c, hc⟩
    unfold decode at hc
    cases hro : rowOf rows g r with
    | none => rw [hro] at hc; cases hc
    | some row =>
        rw [hro] at hc; dsimp only at hc
        have hfind : rows.find? (fun row => row.gate == g && row.served && row.sel == r.rax.toNat) = some row := hro
        have hp := List.find?_some hfind
        have hm := List.mem_of_find?_eq_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        refine ⟨row, hm, hp.1.1, hp.1.2, hp.2, ?_⟩
        intro hk
        by_cases hb : (r.r9.toNat = 0 ∨ 64 < r.r9.toNat)
        · rw [if_pos ⟨hk, hb⟩] at hc; cases hc
        · omega
  · rintro ⟨row, hm, hg, hs, hsel, hdep⟩
    have hrow := rowOf_eq (r := r) hu hm hg hs hsel
    unfold decode
    rw [hrow]
    by_cases hk : isKernelCap g row
    · have hd := hdep hk
      have : ¬ (isKernelCap g row ∧ (r.r9.toNat = 0 ∨ 64 < r.r9.toNat)) := fun h => by omega
      simp only [this, if_false]
      exact ⟨_, rfl⟩
    · have : ¬ (isKernelCap g row ∧ (r.r9.toNat = 0 ∨ 64 < r.r9.toNat)) := fun h => hk h.1
      simp only [this, if_false]
      exact ⟨_, rfl⟩

/-- **decode_refuses (unbounded).** Every register image the definition does not serve is refused, with a stated reason. -/
theorem decode_refuses {rows : List AbiRow} (hu : Unique rows) {g : Nat} {r : Regs}
    (h : ¬ ValidRegs rows g r) : ∃ why, decode rows g r = .refused why := by
  cases hd : decode rows g r with
  | refused why => exact ⟨why, rfl⟩
  | ok c => exact absurd ((decode_valid_iff hu g r).mp ⟨c, hd⟩) h

/-- **decode_ok_valid (unbounded).** Every call decode returns is a valid call (of the gate it was decoded on), and re-encoding
and decoding it returns the same call. -/
theorem decode_ok_valid {rows : List AbiRow} (hu : Unique rows) (h4 : MaxFour rows) {g : Nat} {r : Regs} {c : DCall}
    (hd : decode rows g r = .ok c) : c.gate = g ∧ ValidCall rows c ∧ decode rows c.gate (encode c) = .ok c := by
  have hv : ValidCall rows c ∧ c.gate = g := by
    unfold decode at hd
    cases hro : rowOf rows g r with
    | none => rw [hro] at hd; cases hd
    | some row =>
        rw [hro] at hd; dsimp only at hd
        have hfind : rows.find? (fun row => row.gate == g && row.served && row.sel == r.rax.toNat) = some row := hro
        have hp := List.find?_some hfind
        have hm := List.mem_of_find?_eq_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        by_cases hb : isKernelCap g row ∧ (r.r9.toNat = 0 ∨ 64 < r.r9.toNat)
        · rw [if_pos hb] at hd; cases hd
        · rw [if_neg hb] at hd
          cases hd
          have hn4 := h4 row hm
          refine ⟨⟨?_, row, hm, hp.1.1, hp.1.2, rfl, ?_, ?_, ?_⟩, rfl⟩
          · have : r.rax.toNat < 2 ^ 64 := r.rax.isLt
            simpa [hp.2] using this
          · have hl4 : (argRegs g r).length = 4 := by unfold argRegs; split <;> rfl
            simp only [List.length_take, hl4]; omega
          · intro hk; simp only [hk, ite_true]; exact Classical.byContradiction fun hc => hb ⟨hk, by omega⟩
          · intro hk; simp [hk]
  exact ⟨hv.2, hv.1, hv.2 ▸ decode_roundtrip hu h4 hv.1⟩

/-- **encode_injective (unbounded).** Distinct valid calls have distinct canonical images (so no two calls share a register image). -/
theorem encode_injective {rows : List AbiRow} (hu : Unique rows) (h4 : MaxFour rows) {c d : DCall}
    (hc : ValidCall rows c) (hd : ValidCall rows d) (hg : c.gate = d.gate) (h : encode c = encode d) : c = d := by
  have h1 := decode_roundtrip hu h4 hc
  have h2 := decode_roundtrip hu h4 hd
  have h2' : decode rows c.gate (encode c) = .ok d := by rw [h, hg]; exact h2
  rw [h1] at h2'
  cases h2'; rfl

/-- **no_selector_wrap (unbounded).** A selector at or above 2^32 (so one that a 32-bit narrowing would alias onto a small row) is
refused whenever the table's selectors are all below 2^32 (checked on the real table). -/
theorem no_selector_wrap {rows : List AbiRow} (hu : Unique rows) (hsmall : ∀ x ∈ rows, x.sel < 2 ^ 32) {g : Nat} {r : Regs}
    (h : 2 ^ 32 ≤ r.rax.toNat) : ∃ why, decode rows g r = .refused why := by
  apply decode_refuses hu
  rintro ⟨row, hm, _, _, hsel, _⟩
  have := hsmall row hm
  omega

/-- **depth_out_of_range_refused (unbounded).** A capability-presenting kernel call with depth 0 or above 64 (257, which an 8-bit
narrowing would turn into 1, included) is refused. -/
theorem depth_out_of_range_refused {rows : List AbiRow} (hu : Unique rows) {r : Regs} {row : AbiRow}
    (hm : row ∈ rows) (hs : row.served = true) (hg : row.gate = 1) (hc : row.hasCap = true)
    (hsel : row.sel = r.rax.toNat) (hbad : r.r9.toNat = 0 ∨ 64 < r.r9.toNat) :
    decode rows 1 r = .refused .badDepth := by
  have hrow := rowOf_eq (r := r) hu hm hg hs hsel
  unfold decode
  rw [hrow]
  have hk : isKernelCap 1 row := ⟨rfl, hc⟩
  simp [hk, hbad]

end Synthyrion.Spec

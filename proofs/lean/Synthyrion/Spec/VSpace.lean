-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Inv
import Synthyrion.Spec.Rights
/-!
# VSpace: map / unmap, ASIDs and the TLB in the abstract specification (PROOF-MEM-HW, F21)

The equivalence document's A6 gap read "no VSpace in either spec". `Spec.Step` has a `map` but no `unmap`, no ASID and no
translation cache, and its `map` silently overwrites a mapped page (the implementation refuses it: `ALREADY_MAPPED`). This file adds
the missing half as its OWN transition relation `VStep` over `VS = KState + ASID table + TLB`, so that the 5,900 lines of existing
theorems over `Spec.Step` are untouched, and ties the two together (`step_map_is_vmap`, `asInv_iff_wx`).

Model (spec level, NOT a refinement of `synthyrion_vmm`):
* `k.aspaces`  : vspace id -> page table (vaddr -> (frame, rights)); a vspace is named only through a Task capability with MAP
  (the thread's `aspace`), exactly as `Step.map`.
* `asids`      : ASID -> the vspace it names (an ASID pool slot).
* `tlb`        : ASID -> vaddr -> cached translation; filled by the hardware (`fill`), dropped by `evict`, shot down by `unmap`.
* ASID assignment and release need the ASID-control authority: a Device capability with WRITE.

Invariants `VInv` (all UNBOUNDED, inductive over every `VStep`): W^X and declared rights only, ASID injectivity (a vspace has at most
one ASID), TLB coherence (every cached translation is backed by the page table of the vspace its ASID names, so after an unmap no
stale translation survives anywhere).
-/
namespace Synthyrion.Spec
open Classical

/-- A translation cache entry. -/
abbrev TlbEntry := Nat × Rights

structure VS where
  k : KState
  /-- ASID -> vspace id -/
  asids : Nat → Option Nat
  /-- ASID -> vaddr -> cached translation -/
  tlb : Nat → Nat → Option TlbEntry

inductive VOp
  | map (k f vaddr : Nat) (r : Rights)
  | unmap (k vaddr : Nat)
  | assign (kc kv a : Nat)
  | release (kc a : Nat)

inductive VEvent
  | user (t : Nat) (op : VOp)
  | fill (a vaddr : Nat)
  | evict (a vaddr : Nat)

/-- Shoot down `vaddr` in every ASID that names vspace `vs`. -/
def shootdown (asids : Nat → Option Nat) (tlb : Nat → Nat → Option TlbEntry) (vs vaddr : Nat) :
    Nat → Nat → Option TlbEntry :=
  fun a v => if asids a = some vs ∧ v = vaddr then none else tlb a v

inductive VStep : VEvent → VS → VS → Prop
  /-- Map a frame: the vspace is named by a Task capability with MAP, the frame by a Memory capability with MAP whose rights
      contain `r`; never writable and executable at once; the page must be unmapped (no silent overwrite). -/
  | map {s : VS} {t k f vaddr r ct cf tt asp} :
      s.k.cur = some t → s.k.slots (t, k) = some ct → ct.kind = .task → ct.rights.has R_MAP →
      s.k.slots (t, f) = some cf → cf.kind = .memory → cf.rights.has R_MAP →
      r.sub cf.rights → ¬ (r.has R_WRITE ∧ r.has R_EXECUTE) →
      s.k.threads ct.obj = some tt → s.k.aspaces tt.aspace = some asp → asp vaddr = none →
      VStep (.user t (.map k f vaddr r)) s
        { s with k := { s.k with aspaces := upd s.k.aspaces tt.aspace (some (upd asp vaddr (some (cf.obj, r)))) } }
  /-- Unmap a page: MAP on the Task capability; the translation is removed from the page table AND from every ASID of that vspace. -/
  | unmap {s : VS} {t k vaddr ct tt asp} :
      s.k.cur = some t → s.k.slots (t, k) = some ct → ct.kind = .task → ct.rights.has R_MAP →
      s.k.threads ct.obj = some tt → s.k.aspaces tt.aspace = some asp → (asp vaddr).isSome →
      VStep (.user t (.unmap k vaddr)) s
        { s with k := { s.k with aspaces := upd s.k.aspaces tt.aspace (some (upd asp vaddr none)) },
                 tlb := shootdown s.asids s.tlb tt.aspace vaddr }
  /-- Name a vspace by a free ASID: ASID-control authority (Device, WRITE) and MAP on the Task capability; the vspace has none yet. -/
  | assign {s : VS} {t kc kv a cc ct tt} :
      s.k.cur = some t → s.k.slots (t, kc) = some cc → cc.kind = .device → cc.rights.has R_WRITE →
      s.k.slots (t, kv) = some ct → ct.kind = .task → ct.rights.has R_MAP →
      s.k.threads ct.obj = some tt → (s.k.aspaces tt.aspace).isSome →
      s.asids a = none → (∀ b, s.asids b ≠ some tt.aspace) →
      VStep (.user t (.assign kc kv a)) s { s with asids := upd s.asids a (some tt.aspace) }
  /-- Release an ASID: authority as above; its cached translations are dropped. -/
  | release {s : VS} {t kc a cc v} :
      s.k.cur = some t → s.k.slots (t, kc) = some cc → cc.kind = .device → cc.rights.has R_WRITE →
      s.asids a = some v →
      VStep (.user t (.release kc a)) s
        { s with asids := upd s.asids a none, tlb := fun b w => if b = a then none else s.tlb b w }
  /-- Hardware: a table walk caches the translation the page table holds. -/
  | fill {s : VS} {a vs asp e vaddr} :
      s.asids a = some vs → s.k.aspaces vs = some asp → asp vaddr = some e →
      VStep (.fill a vaddr) s { s with tlb := upd s.tlb a (upd (s.tlb a) vaddr (some e)) }
  /-- Hardware: a cache line is dropped. -/
  | evict {s : VS} {a vaddr} :
      VStep (.evict a vaddr) s { s with tlb := upd s.tlb a (upd (s.tlb a) vaddr none) }

/-! ## The invariant -/

structure VInv (s : VS) : Prop where
  /-- W^X and only declared rights in every page table -/
  wx : ∀ a asp v f r, s.k.aspaces a = some asp → asp v = some (f, r) →
    r.sub R_ALL ∧ ¬ (r.has R_WRITE ∧ r.has R_EXECUTE)
  /-- a vspace has at most one ASID -/
  inj : ∀ a b vs, s.asids a = some vs → s.asids b = some vs → a = b
  /-- every cached translation is backed by the page table of its ASID's vspace -/
  coh : ∀ a v e, s.tlb a v = some e → ∃ vs asp, s.asids a = some vs ∧ s.k.aspaces vs = some asp ∧ asp v = some e
  /-- every held capability carries declared rights only -/
  wfc : ∀ x c, s.k.slots x = some c → c.rights.sub R_ALL

theorem asInv_iff_wx (s : KState) : AsInv s ↔
    ∀ a asp v f r, s.aspaces a = some asp → asp v = some (f, r) → r.sub R_ALL ∧ ¬ (r.has R_WRITE ∧ r.has R_EXECUTE) :=
  ⟨fun h => h.wx, fun h => ⟨h⟩⟩

theorem VInv.asInv {s : VS} (h : VInv s) : AsInv s.k := ⟨h.wx⟩


/-! ## Preservation (the inductive step), one lemma per transition -/

theorem vinv_map {s : VS} (h : VInv s) {a0 : Nat} {asp : AS} {vaddr f : Nat} {r : Rights}
    (hasp : s.k.aspaces a0 = some asp) (hnone : asp vaddr = none) (hr : r.sub R_ALL)
    (hnx : ¬ (r.has R_WRITE ∧ r.has R_EXECUTE)) :
    VInv { s with k := { s.k with aspaces := upd s.k.aspaces a0 (some (upd asp vaddr (some (f, r)))) } } := by
  refine ⟨?_, h.inj, ?_, h.wfc⟩
  · intro a asp' v f' r' ha hv
    by_cases haa : a = a0
    · subst haa
      simp only [upd, ite_true] at ha
      cases ha
      by_cases hvv : v = vaddr
      · subst hvv
        simp only [upd, ite_true] at hv
        cases hv
        exact ⟨hr, hnx⟩
      · simp only [upd, hvv, ite_false] at hv
        exact h.wx _ _ _ _ _ hasp hv
    · simp only [upd, haa, ite_false] at ha
      exact h.wx _ _ _ _ _ ha hv
  · intro a v e hte
    obtain ⟨vs, asp1, has, hvs, hv⟩ := h.coh a v e hte
    refine ⟨vs, ?_⟩
    by_cases hvv : vs = a0
    · subst hvv
      rw [hasp] at hvs; cases hvs
      have hvne : v ≠ vaddr := by
        intro e'; subst e'; rw [hnone] at hv; cases hv
      exact ⟨upd asp vaddr (some (f, r)), has, by simp [upd], by simp [upd, hvne, hv]⟩
    · exact ⟨asp1, has, by simp [upd, hvv, hvs], hv⟩

theorem vinv_unmap {s : VS} (h : VInv s) {a0 : Nat} {asp : AS} {vaddr : Nat}
    (hasp : s.k.aspaces a0 = some asp) :
    VInv { s with k := { s.k with aspaces := upd s.k.aspaces a0 (some (upd asp vaddr none)) },
                  tlb := shootdown s.asids s.tlb a0 vaddr } := by
  refine ⟨?_, h.inj, ?_, h.wfc⟩
  · intro a asp' v f' r' ha hv
    by_cases haa : a = a0
    · subst haa
      simp only [upd, ite_true] at ha
      cases ha
      by_cases hvv : v = vaddr
      · subst hvv; simp only [upd, ite_true] at hv; cases hv
      · simp only [upd, hvv, ite_false] at hv
        exact h.wx _ _ _ _ _ hasp hv
    · simp only [upd, haa, ite_false] at ha
      exact h.wx _ _ _ _ _ ha hv
  · intro a v e hte
    simp only [shootdown] at hte
    by_cases hc : s.asids a = some a0 ∧ v = vaddr
    · simp only [hc, and_self, ite_true] at hte; cases hte
    · simp only [hc, ite_false] at hte
      obtain ⟨vs, asp1, has, hvs, hv⟩ := h.coh a v e hte
      refine ⟨vs, ?_⟩
      by_cases hvv : vs = a0
      · subst hvv
        rw [hasp] at hvs; cases hvs
        have hvne : v ≠ vaddr := fun e' => hc ⟨has, e'⟩
        exact ⟨upd asp vaddr none, has, by simp [upd], by simp [upd, hvne, hv]⟩
      · exact ⟨asp1, has, by simp [upd, hvv, hvs], hv⟩

theorem vinv_assign {s : VS} (h : VInv s) {a vs0 : Nat} (hfree : s.asids a = none)
    (hnone : ∀ b, s.asids b ≠ some vs0) :
    VInv { s with asids := upd s.asids a (some vs0) } := by
  refine ⟨h.wx, ?_, ?_, h.wfc⟩
  · intro a1 b1 vs h1 h2
    by_cases ha1 : a1 = a <;> by_cases hb1 : b1 = a
    · rw [ha1, hb1]
    · subst ha1
      simp only [upd, ite_true] at h1
      simp only [upd, hb1, ite_false] at h2
      cases h1; exact absurd h2 (hnone b1)
    · subst hb1
      simp only [upd, ite_true] at h2
      simp only [upd, ha1, ite_false] at h1
      cases h2; exact absurd h1 (hnone a1)
    · simp only [upd, ha1, hb1, ite_false] at h1 h2
      exact h.inj a1 b1 vs h1 h2
  · intro a' v e hte
    obtain ⟨vs, asp1, has, hvs, hv⟩ := h.coh a' v e hte
    have hne : a' ≠ a := by intro e'; subst e'; rw [hfree] at has; cases has
    exact ⟨vs, asp1, by simp [upd, hne, has], hvs, hv⟩

theorem vinv_release {s : VS} (h : VInv s) (a : Nat) :
    VInv { s with asids := upd s.asids a none, tlb := fun b w => if b = a then none else s.tlb b w } := by
  refine ⟨h.wx, ?_, ?_, h.wfc⟩
  · intro a1 b1 vs h1 h2
    by_cases ha1 : a1 = a
    · subst ha1; simp only [upd, ite_true] at h1; cases h1
    · by_cases hb1 : b1 = a
      · subst hb1; simp only [upd, ite_true] at h2; cases h2
      · simp only [upd, ha1, hb1, ite_false] at h1 h2
        exact h.inj a1 b1 vs h1 h2
  · intro a' v e hte
    by_cases hb : a' = a
    · simp only [hb, ite_true] at hte; cases hte
    · simp only [hb, ite_false] at hte
      obtain ⟨vs, asp1, has, hvs, hv⟩ := h.coh a' v e hte
      exact ⟨vs, asp1, by simp [upd, hb, has], hvs, hv⟩

theorem vinv_fill {s : VS} (h : VInv s) {a vs vaddr : Nat} {asp : AS} {e : TlbEntry}
    (hs : s.asids a = some vs) (hasp : s.k.aspaces vs = some asp) (he : asp vaddr = some e) :
    VInv { s with tlb := upd s.tlb a (upd (s.tlb a) vaddr (some e)) } := by
  refine ⟨h.wx, h.inj, ?_, h.wfc⟩
  intro a' v e' hte
  by_cases ha : a' = a
  · subst ha
    simp only [upd, ite_true] at hte
    by_cases hv : v = vaddr
    · subst hv; simp only [ite_true] at hte; cases hte; exact ⟨vs, asp, hs, hasp, he⟩
    · simp only [hv, ite_false] at hte; exact h.coh _ _ _ hte
  · simp only [upd, ha, ite_false] at hte
    exact h.coh _ _ _ hte

theorem vinv_evict {s : VS} (h : VInv s) (a vaddr : Nat) :
    VInv { s with tlb := upd s.tlb a (upd (s.tlb a) vaddr none) } := by
  refine ⟨h.wx, h.inj, ?_, h.wfc⟩
  intro a' v e' hte
  by_cases ha : a' = a
  · subst ha
    simp only [upd, ite_true] at hte
    by_cases hv : v = vaddr
    · subst hv; simp only [ite_true] at hte; cases hte
    · simp only [hv, ite_false] at hte; exact h.coh _ _ _ hte
  · simp only [upd, ha, ite_false] at hte
    exact h.coh _ _ _ hte

/-- **vinv_step (unbounded, spec level).** EVERY VSpace transition preserves the invariant: W^X and declared rights in every
page table, at most one ASID per vspace, every cached translation backed by its page table. -/
theorem vinv_step {e : VEvent} {s s' : VS} (hs : VStep e s s') (h : VInv s) : VInv s' := by
  cases hs with
  | map hcur hct hk hr hcf hkf hmap hsub hnx htt hasp hnone =>
      exact vinv_map h hasp hnone (Rights.sub_trans hsub (h.wfc _ _ hcf)) hnx
  | unmap _ _ _ _ _ hasp _ => exact vinv_unmap h hasp
  | assign _ _ _ _ _ _ _ _ _ hfree hnone => exact vinv_assign h hfree hnone
  | release => exact vinv_release h _
  | fill hs hasp he => exact vinv_fill h hs hasp he
  | evict => exact vinv_evict h _ _

/-- Reachability of the VSpace system from a state satisfying the invariant (every event is a `VStep`). -/
inductive VReach (s0 : VS) : VS → Prop
  | refl : VReach s0 s0
  | step {e s s'} : VReach s0 s → VStep e s s' → VReach s0 s'

/-- **vinv_reach (unbounded).** Every state reachable from an invariant state has the invariant: no reachable page table ever maps
a frame both writable and executable, no vspace ever has two ASIDs, no cached translation is ever stale. -/
theorem vinv_reach {s0 s : VS} (h0 : VInv s0) (hr : VReach s0 s) : VInv s := by
  induction hr with
  | refl => exact h0
  | step _ hs ih => exact vinv_step hs ih

/-- **vspace_wx (unbounded).** In every reachable state no page of any address space is both writable and executable. -/
theorem vspace_wx {s0 s : VS} (h0 : VInv s0) (hr : VReach s0 s) {a : Nat} {asp : AS} {v f : Nat} {r : Rights}
    (ha : s.k.aspaces a = some asp) (hv : asp v = some (f, r)) : ¬ (r.has R_WRITE ∧ r.has R_EXECUTE) :=
  ((vinv_reach h0 hr).wx a asp v f r ha hv).2

/-- **asid_unique (unbounded).** In every reachable state a vspace has at most one ASID. -/
theorem asid_unique {s0 s : VS} (h0 : VInv s0) (hr : VReach s0 s) {a b vs : Nat}
    (ha : s.asids a = some vs) (hb : s.asids b = some vs) : a = b :=
  (vinv_reach h0 hr).inj a b vs ha hb

/-- **no_stale_translation (unbounded).** In every reachable state every cached translation is the one the page table holds. -/
theorem no_stale_translation {s0 s : VS} (h0 : VInv s0) (hr : VReach s0 s) {a v : Nat} {e : TlbEntry}
    (he : s.tlb a v = some e) : ∃ vs asp, s.asids a = some vs ∧ s.k.aspaces vs = some asp ∧ asp v = some e :=
  (vinv_reach h0 hr).coh a v e he

/-! ## Authority: mappings only through a held capability -/

/-- **vspace_change_needs_map_cap (integrity, per step).** A step that changes any page table is performed by the current thread
`t` through a Task capability it holds in its own CNode with MAP, and changes ONLY the page table of the vspace that capability
names. Every other address space is untouched. -/
theorem vspace_change_needs_map_cap {e : VEvent} {s s' : VS} (hs : VStep e s s')
    (hch : s'.k.aspaces ≠ s.k.aspaces) :
    ∃ t k c tt, s.k.cur = some t ∧ s.k.slots (t, k) = some c ∧ c.kind = .task ∧ c.rights.has R_MAP ∧
      s.k.threads c.obj = some tt ∧ ∀ a, a ≠ tt.aspace → s'.k.aspaces a = s.k.aspaces a := by
  cases hs with
  | map hcur hct hk hr hcf hkf hmap hsub hnx htt hasp hnone =>
      exact ⟨_, _, _, _, hcur, hct, hk, hr, htt, fun a ha => by simp [upd, ha]⟩
  | unmap hcur hct hk hr htt hasp hsome =>
      exact ⟨_, _, _, _, hcur, hct, hk, hr, htt, fun a ha => by simp [upd, ha]⟩
  | assign => exact absurd rfl hch
  | release => exact absurd rfl hch
  | fill => exact absurd rfl hch
  | evict => exact absurd rfl hch

/-- **map_through_held_frame_cap (per step).** A map installs exactly `(frame, r)` where the frame is the object of a Memory
capability with MAP that the actor holds in its own CNode and `r` is contained in that capability's rights; the page was unmapped. -/
theorem map_through_held_frame_cap {s s' : VS} {t k f vaddr : Nat} {r : Rights}
    (hs : VStep (.user t (.map k f vaddr r)) s s') :
    ∃ ct cf tt asp, s.k.cur = some t ∧ s.k.slots (t, k) = some ct ∧ ct.kind = .task ∧ ct.rights.has R_MAP ∧
      s.k.slots (t, f) = some cf ∧ cf.kind = .memory ∧ cf.rights.has R_MAP ∧ r.sub cf.rights ∧
      s.k.threads ct.obj = some tt ∧ s.k.aspaces tt.aspace = some asp ∧ asp vaddr = none ∧
      s'.k.aspaces tt.aspace = some (upd asp vaddr (some (cf.obj, r))) := by
  cases hs with
  | map hcur hct hk hr hcf hkf hmap hsub hnx htt hasp hnone =>
      exact ⟨_, _, _, _, hcur, hct, hk, hr, hcf, hkf, hmap, hsub, htt, hasp, hnone, by simp [upd]⟩

/-- **unmap_removes_every_translation (per step).** After an unmap of `vaddr` in the vspace named by the Task capability, the page
table has no translation for `vaddr` AND no ASID that names that vspace caches one; every other cached translation is unchanged and
every other address space is untouched. -/
theorem unmap_removes_every_translation {s s' : VS} {t k vaddr : Nat}
    (hs : VStep (.user t (.unmap k vaddr)) s s') :
    ∃ vs asp', s'.k.aspaces vs = some asp' ∧ asp' vaddr = none ∧
      (∀ a, s.asids a = some vs → s'.tlb a vaddr = none) ∧
      (∀ a w, ¬ (s.asids a = some vs ∧ w = vaddr) → s'.tlb a w = s.tlb a w) ∧
      (∀ a, a ≠ vs → s'.k.aspaces a = s.k.aspaces a) ∧ s'.asids = s.asids := by
  cases hs with
  | @unmap s0 t0 k0 v0 ct0 tt0 asp0 hcur hct hk hr htt hasp hsome =>
      refine ⟨tt0.aspace, upd asp0 vaddr none, by simp [upd], by simp [upd], ?_, ?_, ?_, rfl⟩
      · intro a ha; simp [shootdown, ha]
      · intro a w hn; simp [shootdown, hn]
      · intro a ha; simp [upd, ha]

/-- **unmap_leaves_no_reachable_translation (unbounded).** Combined with the invariant: after an unmap, in the successor state no
ASID anywhere caches a translation for that page of that vspace. -/
theorem unmap_leaves_no_reachable_translation {s s' : VS} {t k vaddr : Nat}
    (hs : VStep (.user t (.unmap k vaddr)) s s') :
    ∃ vs, ∀ a, s'.asids a = some vs → s'.tlb a vaddr = none := by
  obtain ⟨vs, asp', _, _, hz, _, _, hid⟩ := unmap_removes_every_translation hs
  exact ⟨vs, fun a ha => hz a (by rw [hid] at ha; exact ha)⟩

/-! ## The tie to `Spec.Step.map` -/

/-- Since `Spec.Step.map` itself refuses an already mapped page (corrected 2026-11-04: it used to replace it silently), a
`Spec.Step.map` IS the VSpace `map` (same successor `KState`; ASIDs and TLB untouched, which is sound because a page that was
unmapped has no cached translation). -/
theorem step_map_is_vmap {s s' : KState} {t k f vaddr : Nat} {r : Rights}
    (hst : Step (.user t (.map k f vaddr r)) s s') (asids : Nat → Option Nat) (tlb : Nat → Nat → Option TlbEntry) :
    VStep (.user t (.map k f vaddr r)) ⟨s, asids, tlb⟩ ⟨s', asids, tlb⟩ := by
  cases hst with
  | map hcur hct hk hr hcf hkf hmap hsub hnx htt hasp hnone =>
      exact VStep.map hcur hct hk hr hcf hkf hmap hsub hnx htt hasp hnone

end Synthyrion.Spec

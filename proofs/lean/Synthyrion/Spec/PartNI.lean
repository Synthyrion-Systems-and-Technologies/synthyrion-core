-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.InfoFlow
/-!
# A6, first instance: the partition scheduler with inter-partition IPC is non-interfering

A deliberately small model of exactly the two mechanisms the owner named:

* **partition scheduler**: a static schedule `next` (state-independent) hands the CPU to one
  partition at a time; only the partition owning the current slice can act (`cur`), so no
  partition's behaviour changes when, or for how long, another runs;
* **IPC**: a one-slot mailbox per ordered pair `(a, b)`, usable only when the policy lets `a` send to
  `b`; the receiver clears its own incoming mailbox, so a sender never learns whether it was read.

The information-flow policy is the reflexive closure of `chan`, required transitive. The scheduler is
its own domain: it flows to everyone and nothing flows to it. `partni` is the non-interference
theorem, obtained from the generic unwinding theorem `NISys.ni` by proving local respect and step
consistency for every event.

Scope: this is the model of the two mechanisms, not yet a refinement of the full kernel spec
(`Synthyrion.Spec.Step`); tying the two together is the next A6 step.
-/
namespace Synthyrion.PartNI
open InfoFlow

inductive Dom | sched | part (i : Nat)
  deriving DecidableEq

structure St where
  cur : Nat                      -- partition whose slice is running
  loc : Nat → Nat                -- partition-local state
  box : Nat → Nat → Option Nat   -- box a b: mailbox from a to b (observed by b)

inductive Ev
  | tick
  | work (a v : Nat)
  | send (a b v : Nat)
  | recv (a b : Nat)          -- a receives from b

/-- The policy: the scheduler flows to all; partitions flow along `chan` (reflexively). -/
def flowD (chan : Nat → Nat → Prop) : Dom → Dom → Prop
  | .sched, _ => True
  | .part a, .part b => a = b ∨ chan a b
  | .part _, .sched => False

def domE : Ev → Dom
  | .tick => .sched
  | .work a _ => .part a
  | .send a _ _ => .part a
  | .recv a _ => .part a

inductive PStep (next : Nat → Nat) (chan : Nat → Nat → Prop) : Ev → St → St → Prop
  | tick {s} : PStep next chan .tick s { s with cur := next s.cur }
  | work {s a v} : s.cur = a →
      PStep next chan (.work a v) s { s with loc := fun x => if x = a then s.loc a + v else s.loc x }
  | send {s a b v} : s.cur = a → chan a b →
      PStep next chan (.send a b v) s
        { s with box := fun x y => if x = a ∧ y = b then some v else s.box x y }
  | recv {s a b m} : s.cur = a → chan b a → s.box b a = some m →
      PStep next chan (.recv a b) s
        { s with loc := fun x => if x = a then s.loc a + m else s.loc x,
                 box := fun x y => if x = b ∧ y = a then none else s.box x y }

/-- What a domain observes: the (public, static) schedule position, and for a partition its own
state and its incoming mailboxes. -/
def eqvD : Dom → St → St → Prop
  | .sched, s, t => s.cur = t.cur
  | .part a, s, t => s.cur = t.cur ∧ s.loc a = t.loc a ∧ ∀ x, s.box x a = t.box x a

def ChanTrans (chan : Nat → Nat → Prop) : Prop :=
  ∀ a b c, (a = b ∨ chan a b) → (b = c ∨ chan b c) → (a = c ∨ chan a c)

variable (next : Nat → Nat) (chan : Nat → Nat → Prop)

theorem eqvD_refl (d : Dom) (s : St) : eqvD d s s := by
  cases d <;> simp [eqvD]

theorem eqvD_symm (d : Dom) (s t : St) (h : eqvD d s t) : eqvD d t s := by
  cases d with
  | sched => exact h.symm
  | part a => exact ⟨h.1.symm, h.2.1.symm, fun x => (h.2.2 x).symm⟩

theorem eqvD_trans (d : Dom) (s t u : St) (h1 : eqvD d s t) (h2 : eqvD d t u) : eqvD d s u := by
  cases d with
  | sched => exact h1.trans h2
  | part a => exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun x => (h1.2.2 x).trans (h2.2.2 x)⟩

theorem flowD_refl (d : Dom) : flowD chan d d := by
  cases d <;> simp [flowD]

theorem flowD_trans (hch : ChanTrans chan) (a b c : Dom) (h1 : flowD chan a b) (h2 : flowD chan b c) : flowD chan a c := by
  cases a with
  | sched => simp [flowD]
  | part x =>
    cases b with
    | sched => simp [flowD] at h1
    | part y =>
      cases c with
      | sched => simp [flowD] at h2
      | part z => exact hch x y z h1 h2

theorem local_respect_P (e : Ev) (s s' : St) (d : Dom) (h : PStep next chan e s s')
    (hn : ¬ flowD chan (domE e) d) : eqvD d s s' := by
  cases h with
  | tick => simp [domE, flowD] at hn
  | @work s a v hc =>
    cases d with
    | sched => simp [eqvD]
    | part b =>
      have hb : b ≠ a := by
        intro hba; subst hba; exact hn (by simp [domE, flowD])
      refine ⟨rfl, ?_, fun x => rfl⟩
      simp [hb]
  | @send s a b v hc hch' =>
    cases d with
    | sched => simp [eqvD]
    | part c =>
      have hcb : c ≠ b := by
        intro hcb; subst hcb; exact hn (by simp [domE, flowD, hch'])
      refine ⟨rfl, rfl, fun x => ?_⟩
      simp [hcb]
  | @recv s a b m hc hch' hm =>
    cases d with
    | sched => simp [eqvD]
    | part c =>
      have hca : c ≠ a := by
        intro hca; subst hca; exact hn (by simp [domE, flowD])
      refine ⟨rfl, ?_, fun x => ?_⟩
      · simp [hca]
      · simp [hca]

theorem step_consistent_P (e : Ev) (s s' t t' : St) (d : Dom) (hs : PStep next chan e s s')
    (ht : PStep next chan e t t') (hf : flowD chan (domE e) d) (hd : eqvD d s t)
    (he : eqvD (domE e) s t) : eqvD d s' t' := by
  cases hs with
  | tick =>
    cases ht
    cases d with
    | sched => simp [eqvD] at hd ⊢; rw [hd]
    | part c =>
      obtain ⟨h1, h2, h3⟩ := hd
      exact ⟨by simp only []; rw [h1], h2, h3⟩
  | @work s a v hc =>
    cases ht with
    | work hc2 =>
      obtain ⟨he1, he2, he3⟩ := he
      cases d with
      | sched => simpa [eqvD] using hd
      | part c =>
        obtain ⟨h1, h2, h3⟩ := hd
        refine ⟨h1, ?_, h3⟩
        by_cases hca : c = a
        · subst hca; simp [he2]
        · simp [hca, h2]
  | @send s a b v hc hch' =>
    cases ht with
    | send hc2 hch2 =>
      cases d with
      | sched => simpa [eqvD] using hd
      | part c =>
        obtain ⟨h1, h2, h3⟩ := hd
        refine ⟨h1, h2, fun x => ?_⟩
        by_cases hx : x = a ∧ c = b
        · simp [hx]
        · simp [hx, h3 x]
  | @recv s a b m hc hch' hm =>
    cases ht with
    | recv hc2 hch2 hm2 =>
      obtain ⟨he1, he2, he3⟩ := he
      cases d with
      | sched => simpa [eqvD] using hd
      | part c =>
        obtain ⟨h1, h2, h3⟩ := hd
        refine ⟨h1, ?_, fun x => ?_⟩
        · by_cases hca : c = a
          · subst hca
            have := he3 b
            rw [hm, hm2] at this
            have hmeq := Option.some.inj this
            simp [he2, hmeq]
          · simp [hca, h2]
        · by_cases hx : x = b ∧ c = a
          · simp [hx]
          · simp [hx, h3 x]

/-- The partitioned system as an `NISys`. -/
def sys (hch : ChanTrans chan) : NISys where
  S := St
  E := Ev
  D := Dom
  step := PStep next chan
  dom := domE
  flow := flowD chan
  eqv := eqvD
  flow_refl := flowD_refl chan
  flow_trans := flowD_trans chan hch
  eqv_refl := eqvD_refl
  eqv_symm := eqvD_symm
  eqv_trans := eqvD_trans
  local_respect := local_respect_P next chan
  step_consistent := step_consistent_P next chan

/-- **Non-interference of the partition scheduler with IPC.** Two runs whose event sequences agree
once everything that cannot influence `d` is purged, started from states `d`-indistinguishable on
every domain that may flow to `d`, end `d`-indistinguishable: nothing a partition does, or how long
it runs, is visible to a partition it has no channel to. -/
theorem partni (hch : ChanTrans chan) (d : Dom) (α β : List Ev) (s t s' t' : St)
    (hα : (sys next chan hch).Run α s s') (hβ : (sys next chan hch).Run β t t')
    (hp : (sys next chan hch).purge d α = (sys next chan hch).purge d β)
    (hst : ∀ u, flowD chan u d → eqvD u s t) : eqvD d s' t' :=
  (sys next chan hch).ni d α β s t s' t' hα hβ hp hst

end Synthyrion.PartNI

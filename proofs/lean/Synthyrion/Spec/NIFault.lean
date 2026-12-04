-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.InvStep
import Synthyrion.Spec.InfoFlow
/-!
# A6 over the kernel `Step`: faults, fault replies and IRQ delivery are non-interfering

This ties the generic unwinding theorem (`InfoFlow.NISys.ni`) to the REAL kernel transition relation
`Synthyrion.Spec.Step` (not a model), for the three event kinds PROOF-ISABELLE's A6 leaves out and
that need no capability change:

* `fault`: a thread faults (it stops running, `cur` becomes empty);
* `reply` (`faultReply`): a holder of a WRITE Task capability resumes a faulted thread
  (this is also the restart path of the spec);
* `irq`: an interrupt line signals its bound notification (waking the first waiter).

Capability operations (mint/delete/revoke/grant, retype) are NOT here: PROOF-ISABELLE owns them first;
the Lean route re-proves them afterwards as the second checker (see `LEAN_PROGRESS.md`).

The security configuration `Cfg` labels threads, IPC objects and IRQ lines with domains and gives a
reflexive transitive flow relation. `Compliant` is the policy the kernel state must satisfy:
* a Task capability links the holder's domain and the target thread's domain in BOTH directions
  (resuming a thread reads whether it is faulted, so authority is a two-way channel);
* an IRQ line and its bound notification are linked in both directions;
* a thread blocked on a notification is linked in both directions with that notification.
None of the three events changes slots, the IRQ binding or any blocking relation that creates a flow,
so `Compliant` is preserved by every event of this system.
-/
namespace Synthyrion.NIFault
open Synthyrion.Spec Synthyrion.InfoFlow Classical

structure Cfg where
  fl : Nat → Nat → Prop
  domT : Nat → Nat        -- thread -> domain
  domN : Nat → Nat        -- IPC object -> domain
  domI : Nat → Nat        -- IRQ line -> domain
  kdom : Nat              -- the kernel domain (runs the static domain switch)
  refl : ∀ d, fl d d
  trans : ∀ a b c, fl a b → fl b c → fl a c
  kflow : ∀ d, fl kdom d  -- the kernel flows to everyone: its schedule is public

def Compliant (cfg : Cfg) (s : KState) : Prop :=
  (∀ t i c, s.slots (t, i) = some c → c.kind = .task →
      cfg.fl (cfg.domT t) (cfg.domT c.obj) ∧ cfg.fl (cfg.domT c.obj) (cfg.domT t)) ∧
  (∀ n b, s.irqBind n = some b →
      cfg.fl (cfg.domI n) (cfg.domN b) ∧ cfg.fl (cfg.domN b) (cfg.domI n)) ∧
  (∀ r th n, s.threads r = some th → th.st = .blockedNtfn n →
      cfg.fl (cfg.domT r) (cfg.domN n) ∧ cfg.fl (cfg.domN n) (cfg.domT r))

@[simp] theorem setThread_curDom (s : KState) (x : Nat) (f : Thread → Thread) :
    (s.setThread x f).curDom = s.curDom := rfl
@[simp] theorem setThread_domNext (s : KState) (x : Nat) (f : Thread → Thread) :
    (s.setThread x f).domNext = s.domNext := rfl
@[simp] theorem setThread_cur (s : KState) (x : Nat) (f : Thread → Thread) :
    (s.setThread x f).cur = s.cur := rfl

/-- The scheduler position a domain `u` can see: the current domain slice (public: the static schedule) and the
running thread, only if it may flow to `u`. -/
noncomputable def curView (cfg : Cfg) (u : Nat) (s : KState) : Nat × (Nat → Nat) × Option Nat :=
  (s.curDom, s.domNext, match s.cur with
    | some c => if cfg.fl (cfg.domT c) u then some c else none
    | none => none)

def eqvC (cfg : Cfg) (u : Nat) (s t : KState) : Prop :=
  curView cfg u s = curView cfg u t ∧
  (∀ x, cfg.fl (cfg.domT x) u → s.threads x = t.threads x) ∧
  (∀ n, cfg.fl (cfg.domN n) u → s.ipc n = t.ipc n) ∧
  (∀ x : SlotRef, cfg.fl (cfg.domT x.1) u → s.slots x = t.slots x) ∧
  (∀ n, cfg.fl (cfg.domI n) u → s.irqBind n = t.irqBind n)

inductive Ev
  | fault (t : Nat) (f : Fault)
  | reply (t k : Nat)
  | irq (n : Nat)

def Ev.toE : Ev → Event
  | .fault t f => .user t (.fault f)
  | .reply t k => .user t (.faultReply k)
  | .irq n => .irq n

def domE (cfg : Cfg) : Ev → Nat
  | .fault t _ => cfg.domT t
  | .reply t _ => cfg.domT t
  | .irq n => cfg.domI n

/-- A step of the system: the real kernel step, taken from an invariant, policy-compliant state. -/
def nstep (cfg : Cfg) (e : Ev) (s s' : KState) : Prop :=
  Inv s ∧ Compliant cfg s ∧ Step e.toE s s'

theorem eqvC_refl (cfg : Cfg) (u : Nat) (s : KState) : eqvC cfg u s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem eqvC_symm (cfg : Cfg) (u : Nat) (s t : KState) (h : eqvC cfg u s t) : eqvC cfg u t s :=
  ⟨h.1.symm, fun x hx => (h.2.1 x hx).symm, fun n hn => (h.2.2.1 n hn).symm,
   fun x hx => (h.2.2.2.1 x hx).symm, fun n hn => (h.2.2.2.2 n hn).symm⟩

theorem eqvC_trans (cfg : Cfg) (u : Nat) (s t r : KState) (h1 : eqvC cfg u s t)
    (h2 : eqvC cfg u t r) : eqvC cfg u s r :=
  ⟨h1.1.trans h2.1, fun x hx => (h1.2.1 x hx).trans (h2.2.1 x hx),
   fun n hn => (h1.2.2.1 n hn).trans (h2.2.2.1 n hn),
   fun x hx => (h1.2.2.2.1 x hx).trans (h2.2.2.2.1 x hx),
   fun n hn => (h1.2.2.2.2 n hn).trans (h2.2.2.2.2 n hn)⟩

/-- Threads other than `x` are untouched by `setThread x`. -/
theorem setThread_threads_ne (s : KState) (x y : Nat) (f : Thread → Thread) (h : y ≠ x) :
    (s.setThread x f).threads y = s.threads y := setThread_ne f h

theorem setThread_threads_eq (s t : KState) (x : Nat) (f : Thread → Thread)
    (h : s.threads x = t.threads x) :
    (s.setThread x f).threads x = (t.setThread x f).threads x := by
  simp [KState.setThread, h]

end Synthyrion.NIFault

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NISched4
import Synthyrion.Spec.InfoFlowI
/-!
# A6 over the kernel `Step` with an INTRANSITIVE policy: modelling the acting domain

The transitive systems (`NIComb`, `NISched`) observe, for a domain `u`, everything owned by any domain
that flows into `u`. That is the wrong observation for a guard/filter: the server would "see" the
guard's private state. Here the observation is OWNERSHIP only: `u` observes its own threads, the
notifications it owns, its own capability slots, its own IRQ lines, the running thread when it is its
own, and the public static schedule. Information reaches `u` only when another domain writes into
something `u` owns, which the policy limits to explicit edges.

Acting domain of an event = the domain that owns the acting thread (the replier, signaller, waiter,
faulting thread) or the IRQ line, or the running slice for scheduler events. Its effects stay inside the
domains it may flow to:

* `signal`: writes a notification owned by a domain it may flow to (WRITE right), and wakes a waiter
  that, by policy, lives in the notification's own domain;
* `wait`: only the notification's owner may hold the READ right, so a wait touches only its own domain;
* `fault`: the thread's own domain; `reply`: the target's domain, which a Task capability links one way;
* `irq`: the notification's owner; `sched` / `idle`: the running domain; `domTick`: public (kernel domain).

Synchronous endpoints are NOT in this system: a receive unblocks a SENDER owned by another domain
(an acknowledgement channel) and copies the sender's in-transit record, which needs two-way edges and a
richer observation. See `LEAN_PROGRESS.md`.
-/
namespace Synthyrion.NIX
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Classical

structure CfgX where
  fl : Nat → Nat → Prop      -- NOT required transitive
  domT : Nat → Nat
  domN : Nat → Nat
  domI : Nat → Nat
  kdom : Nat
  refl : ∀ d, fl d d
  kflow : ∀ d, fl kdom d

/-- The policy the kernel state must satisfy. -/
def CompX (cfg : CfgX) (s : KState) : Prop :=
  -- a notification capability: WRITE only towards a domain the holder may flow to; READ only in the
  -- holder's own domain
  (∀ t i c, s.slots (t, i) = some c → c.kind = .notification →
      (c.rights.has R_WRITE → cfg.fl (cfg.domT t) (cfg.domN c.obj)) ∧
      (c.rights.has R_READ → cfg.domT t = cfg.domN c.obj)) ∧
  -- a Task capability links the holder one way to the target thread's domain
  (∀ t i c, s.slots (t, i) = some c → c.kind = .task → cfg.fl (cfg.domT t) (cfg.domT c.obj)) ∧
  -- an IRQ line may write the notification it is bound to
  (∀ n b, s.irqBind n = some b → cfg.fl (cfg.domI n) (cfg.domN b)) ∧
  -- a thread blocked on a notification lives in the notification's domain
  (∀ r th e, s.threads r = some th → th.st = .blockedNtfn e → cfg.domT r = cfg.domN e) ∧
  -- scheduling domain = policy domain; the running thread belongs to the running slice
  (∀ t th, s.threads t = some th → th.dom = cfg.domT t) ∧
  (∀ c th, s.cur = some c → s.threads c = some th → th.dom = s.curDom)

/-- What `u` can see: its own state only, plus the public static schedule. -/
noncomputable def curViewO (cfg : CfgX) (u : Nat) (s : KState) : Nat × (Nat → Nat) × Option Nat :=
  (s.curDom, s.domNext, match s.cur with
    | some c => if cfg.domT c = u then some c else none
    | none => none)

def eqvO (cfg : CfgX) (u : Nat) (s t : KState) : Prop :=
  curViewO cfg u s = curViewO cfg u t ∧
  (∀ x, cfg.domT x = u → s.threads x = t.threads x) ∧
  (∀ n, cfg.domN n = u → s.ipc n = t.ipc n) ∧
  (∀ x : SlotRef, cfg.domT x.1 = u → s.slots x = t.slots x) ∧
  (∀ n, cfg.domI n = u → s.irqBind n = t.irqBind n)

theorem eqvO_refl (cfg : CfgX) (u : Nat) (s : KState) : eqvO cfg u s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem eqvO_symm (cfg : CfgX) (u : Nat) (s t : KState) (h : eqvO cfg u s t) : eqvO cfg u t s :=
  ⟨h.1.symm, fun x hx => (h.2.1 x hx).symm, fun n hn => (h.2.2.1 n hn).symm,
   fun x hx => (h.2.2.2.1 x hx).symm, fun n hn => (h.2.2.2.2 n hn).symm⟩

theorem eqvO_trans (cfg : CfgX) (u : Nat) (s t r : KState) (h1 : eqvO cfg u s t)
    (h2 : eqvO cfg u t r) : eqvO cfg u s r :=
  ⟨h1.1.trans h2.1, fun x hx => (h1.2.1 x hx).trans (h2.2.1 x hx),
   fun n hn => (h1.2.2.1 n hn).trans (h2.2.2.1 n hn),
   fun x hx => (h1.2.2.2.1 x hx).trans (h2.2.2.2.1 x hx),
   fun n hn => (h1.2.2.2.2 n hn).trans (h2.2.2.2.2 n hn)⟩

inductive EvX
  | signal (t a : Nat)
  | wait (t a : Nat)
  | fault (t : Nat) (f : Fault)
  | reply (t k : Nat)
  | irq (n : Nat)
  | sched (d u : Nat)
  | idle (d : Nat)
  | domTick

def EvX.toE : EvX → Event
  | .signal t a => .user t (.signal a)
  | .wait t a => .user t (.wait a)
  | .fault t f => .user t (.fault f)
  | .reply t k => .user t (.faultReply k)
  | .irq n => .irq n
  | .sched _ _ => .sched
  | .idle _ => .sched
  | .domTick => .domTick

def domX (cfg : CfgX) : EvX → Nat
  | .signal t _ => cfg.domT t
  | .wait t _ => cfg.domT t
  | .fault t _ => cfg.domT t
  | .reply t _ => cfg.domT t
  | .irq n => cfg.domI n
  | .sched d _ => d
  | .idle d => d
  | .domTick => cfg.kdom

def extraX : EvX → KState → KState → Prop
  | .sched d u, s, s' => s.curDom = d ∧ s'.cur = some u
  | .idle d, s, s' => s.curDom = d ∧ s'.cur = none
  | _, _, _ => True

def nstepX (cfg : CfgX) (e : EvX) (s s' : KState) : Prop :=
  Inv s ∧ CompX cfg s ∧ Step e.toE s s' ∧ extraX e s s'

/-! ### Building blocks (ownership observation) -/

theorem thrO_set_lr (cfg : CfgX) (s : KState) (x : Nat) (f : Thread → Thread) (u : Nat)
    (hx : cfg.domT x ≠ u) :
    ∀ y, cfg.domT y = u → (s.setThread x f).threads y = s.threads y := by
  intro y hy
  have : y ≠ x := fun e => hx (e ▸ hy)
  exact setThread_ne f this

theorem thrO_set_sc (cfg : CfgX) (s t : KState) (x : Nat) (f : Thread → Thread) (u : Nat)
    (h1 : ∀ y, cfg.domT y = u → s.threads y = t.threads y)
    (hx : cfg.domT x = u → s.threads x = t.threads x) :
    ∀ y, cfg.domT y = u → (s.setThread x f).threads y = (t.setThread x f).threads y := by
  intro y hy
  by_cases e : y = x
  · subst e; exact setThread_threads_eq s t y f (hx hy)
  · rw [setThread_ne f e, setThread_ne f e]; exact h1 y hy

theorem ipc_upd_lrO (cfg : CfgX) (s : KState) (e : Nat) (v : Option Ipc) (u : Nat)
    (hn : cfg.domN e ≠ u) : ∀ n, cfg.domN n = u → upd s.ipc e v n = s.ipc n := by
  intro n hn'
  have : n ≠ e := fun h => hn (h ▸ hn')
  exact upd_other _ _ _ _ this

theorem curO_none_lr (cfg : CfgX) (u t : Nat) (s s' : KState) (hcur : s.cur = some t)
    (hn : cfg.domT t ≠ u) (hc' : s'.cur = none) (hd : s'.curDom = s.curDom)
    (hdn : s'.domNext = s.domNext) : curViewO cfg u s = curViewO cfg u s' := by
  simp [curViewO, hcur, hn, hc', hd, hdn]

end Synthyrion.NIX

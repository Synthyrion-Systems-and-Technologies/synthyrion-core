-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
/-!
# Synthyrion Core abstract specification: basic types (A1)

A seL4-style abstract specification of the Synthyrion Core kernel as a state machine.
Authority is the capability; objects live in tables addressed by ids; each thread owns a CNode
(slot table); the capability derivation tree (CDT, CAPS-SEL4-MODEL-1) is a parent map over slots.
No Mathlib: core Lean + `bv_decide` only, so the specification stays small and readable.
-/
namespace Synthyrion.Spec

/-- Functional update of a partial table. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) :
    upd f a v a = v := by simp [upd]
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) (a x : α) (v : β) (h : x ≠ a) :
    upd f a v x = f x := by simp [upd, h]

/-! ## Rights: a 32-bit mask, exactly the Rust `Rights` bits. -/
abbrev Rights := BitVec 32

def R_READ    : Rights := 1#32
def R_WRITE   : Rights := 2#32
def R_EXECUTE : Rights := 4#32
def R_MAP     : Rights := 8#32
def R_GRANT   : Rights := 16#32
def R_SIGN    : Rights := 32#32
def R_DECRYPT : Rights := 64#32
/-- Every declared right. -/
def R_ALL     : Rights := 127#32

/-- `a ⊆ b`: every right in `a` is in `b`. -/
def Rights.sub (a b : Rights) : Prop := a &&& b = a
/-- `r` carries every bit of `q` (the Rust `contains`). -/
def Rights.has (r q : Rights) : Prop := q.sub r

instance (a b : Rights) : Decidable (a.sub b) := inferInstanceAs (Decidable (a &&& b = a))
instance (a b : Rights) : Decidable (a.has b) := inferInstanceAs (Decidable (_ &&& _ = _))

/-- The five object domains the kernel distinguishes (exactly the Rust `ObjKind`). -/
inductive ObjKind | memory | endpoint | notification | device | vault | task
  deriving DecidableEq, Repr

/-- A capability: a kind, an object id and exactly the rights held over it. -/
structure Cap where
  kind : ObjKind
  obj : Nat
  rights : Rights
  deriving DecidableEq

/-- Monotone attenuation: the only way a derived capability gets its rights. -/
def Cap.attenuate (c : Cap) (keep : Rights) : Cap := { c with rights := c.rights &&& keep }

/-- A slot address: (owning thread's CNode, index). -/
abbrev SlotRef := Nat × Nat

/-! ## Threads, scheduling (stride + RT + strict priorities, SCHED-PRIO-1) -/
inductive Tier | rt | strict | stride
  deriving DecidableEq

inductive Fault | vm | cap | undef | user
  deriving DecidableEq

inductive TState
  | inactive
  | running
  | ready
  | blockedSend (e : Nat)
  | blockedRecv (e : Nat)
  | blockedNtfn (n : Nat)
  | faulted (f : Fault)
  deriving DecidableEq

structure Thread where
  tier : Tier
  prio : Nat        -- 0..255, strict tier
  maxPrio : Nat     -- max controlled priority
  pass : Nat        -- stride pass value
  st : TState
  aspace : Nat
  msg : Nat         -- message register
  dom : Nat         -- scheduling domain (partition); static: no operation changes it
  deriving DecidableEq

/-- IPC objects: endpoints (a queue of blocked senders OR receivers) and notifications. -/
inductive Ipc
  | ep (q : List Nat)
  | ntfn (word : Nat) (waiters : List Nat)

/-- Address space: virtual page -> (frame id, rights). -/
abbrev AS := Nat → Option (Nat × Rights)

/-- The whole kernel state. -/
structure KState where
  threads : Nat → Option Thread
  ipc     : Nat → Option Ipc
  /-- contents of memory / device / vault objects, by kind and id -/
  data    : ObjKind → Nat → Option Nat
  aspaces : Nat → Option AS
  /-- CNode slots: (thread, index) -> capability -/
  slots   : SlotRef → Option Cap
  /-- capability derivation tree: child slot -> parent slot -/
  parent  : SlotRef → Option SlotRef
  cur     : Option Nat
  /-- IRQ line -> bound notification id -/
  irqBind : Nat → Option Nat
  /-- the scheduling domain whose time slice is running (changed only by `domTick`) -/
  curDom  : Nat
  /-- the static domain schedule: the domain that follows a given one, independent of all other state -/
  domNext : Nat → Nat
  /-- per-task INBOX: the messages `(sender, word)` queued for a task, oldest first (the kernel's `Task::inbox`; an endpoint capability NAMES a task) -/
  inbox   : Nat → List (Nat × Nat)
  /-- per-sender count of messages sent and not yet received (the kernel's `outstanding`, bounded by `maxOutstanding`) -/
  outstanding : Nat → Nat

/-- Does the object a capability names exist? -/
def KState.objExists (s : KState) : ObjKind → Nat → Prop
  | .task, o => (s.threads o).isSome
  | .endpoint, o => (s.threads o).isSome
  | .notification, o => (s.ipc o).isSome
  | k, o => (s.data k o).isSome

/-- The right a mutation of a memory/device/vault object needs. -/
def writeRight : ObjKind → Rights
  | .vault => R_SIGN
  | _ => R_WRITE

/-! ## The capability derivation tree -/

/-- `Desc par x a`: `x` is a strict descendant of `a` in the derivation tree. -/
inductive Desc (par : SlotRef → Option SlotRef) : SlotRef → SlotRef → Prop
  | step {x a} : par x = some a → Desc par x a
  | trans {x y a} : par x = some y → Desc par y a → Desc par x a

end Synthyrion.Spec

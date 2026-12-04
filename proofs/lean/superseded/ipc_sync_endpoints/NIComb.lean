-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIFault2
/-!
# A6 over the kernel `Step`, combined system: fault / reply / IRQ together with send / recv / signal / wait

One non-interference system whose events are the three of `NIFault` plus synchronous IPC
(`send`, `recv`) and notifications (`signal`, `wait`), all over the real `Spec.Step`.

Policy (`CompliantC`): a capability of Task kind links holder and target domains in both
directions; a capability of endpoint / notification kind links the holder's domain and the object's
domain in both directions; an IRQ line and its bound notification are linked both ways; a thread blocked on
an endpoint or notification is linked both ways with it. Two-way links are the conservative, honest
reading: a blocking operation both reads and writes the object's queue.
-/
namespace Synthyrion.NIComb
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.NIFault Classical

def CompliantC (cfg : Cfg) (s : KState) : Prop :=
  (∀ t i c, s.slots (t, i) = some c →
      (c.kind = .task → cfg.fl (cfg.domT t) (cfg.domT c.obj) ∧ cfg.fl (cfg.domT c.obj) (cfg.domT t)) ∧
      ((c.kind = .endpoint ∨ c.kind = .notification) →
        cfg.fl (cfg.domT t) (cfg.domN c.obj) ∧ cfg.fl (cfg.domN c.obj) (cfg.domT t))) ∧
  (∀ n b, s.irqBind n = some b →
      cfg.fl (cfg.domI n) (cfg.domN b) ∧ cfg.fl (cfg.domN b) (cfg.domI n)) ∧
  (∀ r th e, s.threads r = some th →
      (th.st = .blockedNtfn e ∨ th.st = .blockedSend e ∨ th.st = .blockedRecv e) →
      cfg.fl (cfg.domT r) (cfg.domN e) ∧ cfg.fl (cfg.domN e) (cfg.domT r))

theorem compliant_restrict (cfg : Cfg) (s : KState) (h : CompliantC cfg s) : Compliant cfg s :=
  ⟨fun t i c hc hk => (h.1 t i c hc).1 hk, h.2.1,
   fun r th n hth hst => h.2.2 r th n hth (Or.inl hst)⟩

inductive Ev
  | fault (t : Nat) (f : Fault)
  | reply (t k : Nat)
  | irq (n : Nat)
  | send (t a v : Nat)
  | recv (t a : Nat)
  | signal (t a : Nat)
  | wait (t a : Nat)

def Ev.toE : Ev → Event
  | .fault t f => .user t (.fault f)
  | .reply t k => .user t (.faultReply k)
  | .irq n => .irq n
  | .send t a v => .user t (.send a v)
  | .recv t a => .user t (.recv a)
  | .signal t a => .user t (.signal a)
  | .wait t a => .user t (.wait a)

def domE (cfg : Cfg) : Ev → Nat
  | .fault t _ => cfg.domT t
  | .reply t _ => cfg.domT t
  | .irq n => cfg.domI n
  | .send t _ _ => cfg.domT t
  | .recv t _ => cfg.domT t
  | .signal t _ => cfg.domT t
  | .wait t _ => cfg.domT t

def nstep (cfg : Cfg) (e : Ev) (s s' : KState) : Prop :=
  Inv s ∧ CompliantC cfg s ∧ Step e.toE s s'

/-! ### Building blocks -/

theorem thr_set_lr (cfg : Cfg) (s : KState) (x : Nat) (f : Thread → Thread) (u : Nat)
    (hx : ¬ cfg.fl (cfg.domT x) u) :
    ∀ y, cfg.fl (cfg.domT y) u → (s.setThread x f).threads y = s.threads y := by
  intro y hy
  have : y ≠ x := fun e => hx (e ▸ hy)
  exact setThread_ne f this

theorem thr_set_sc (cfg : Cfg) (s t : KState) (x : Nat) (f : Thread → Thread) (u : Nat)
    (h1 : ∀ y, cfg.fl (cfg.domT y) u → s.threads y = t.threads y)
    (hx : cfg.fl (cfg.domT x) u → s.threads x = t.threads x) :
    ∀ y, cfg.fl (cfg.domT y) u → (s.setThread x f).threads y = (t.setThread x f).threads y := by
  intro y hy
  by_cases e : y = x
  · subst e; exact setThread_threads_eq s t y f (hx hy)
  · rw [setThread_ne f e, setThread_ne f e]; exact h1 y hy

theorem ipc_upd_lr (cfg : Cfg) (s : KState) (e : Nat) (v : Option Ipc) (u : Nat)
    (hn : ¬ cfg.fl (cfg.domN e) u) :
    ∀ n, cfg.fl (cfg.domN n) u → upd s.ipc e v n = s.ipc n := by
  intro n hn'
  have : n ≠ e := fun h => hn (h ▸ hn')
  exact upd_other _ _ _ _ this

theorem ipc_upd_sc (cfg : Cfg) (s t : KState) (e : Nat) (vs vt : Option Ipc) (u : Nat)
    (h : ∀ n, cfg.fl (cfg.domN n) u → s.ipc n = t.ipc n)
    (hv : cfg.fl (cfg.domN e) u → vs = vt) :
    ∀ n, cfg.fl (cfg.domN n) u → upd s.ipc e vs n = upd t.ipc e vt n := by
  intro n hn
  by_cases e' : n = e
  · subst e'; simp [upd]; exact hv hn
  · rw [upd_other _ _ _ _ e', upd_other _ _ _ _ e']; exact h n hn

/-- The running thread is invisible to `u` when its domain cannot flow to `u`; `cur := none` is invisible. -/
theorem curView_none (cfg : Cfg) (u : Nat) (s : KState) (h : s.cur = none) :
    curView cfg u s = (s.curDom, s.domNext, none) := by
  simp [curView, h]

theorem curView_hidden (cfg : Cfg) (u t : Nat) (s : KState) (h : s.cur = some t)
    (hn : ¬ cfg.fl (cfg.domT t) u) : curView cfg u s = (s.curDom, s.domNext, none) := by
  simp [curView, h, hn]

theorem curView_none_sc (cfg : Cfg) (u : Nat) {s s' t t' : KState} (h : curView cfg u s = curView cfg u t)
    (hs : s'.cur = none) (ht : t'.cur = none) (hds : s'.curDom = s.curDom) (hdt : t'.curDom = t.curDom)
    (hns : s'.domNext = s.domNext) (hnt : t'.domNext = t.domNext) :
    curView cfg u s' = curView cfg u t' := by
  have hd : s.curDom = t.curDom := by simpa [curView] using congrArg Prod.fst h
  have hn : s.domNext = t.domNext := by simpa [curView] using congrArg (fun p => p.2.1) h
  simp [curView, hs, ht, hds, hdt, hns, hnt, hd, hn]

end Synthyrion.NIComb

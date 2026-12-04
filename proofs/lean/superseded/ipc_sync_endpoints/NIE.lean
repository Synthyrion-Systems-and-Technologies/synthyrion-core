-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIX6
/-!
# Synchronous endpoints under an intransitive policy (A6), part 1: observation and policy

Synchronous IPC is a two-way channel by nature: a sender learns whether a receiver was waiting (it
blocks or it does not), and a receive wakes a sender owned by another domain and copies the sender's
in-transit message. A faithful intransitive observation therefore lets a domain see, besides what it
owns (`eqvO`):

* the queue of every endpoint it holds a capability to (`VisEp`), and the records of the threads
  queued there (their kind -- sender or receiver -- decides the branch of the next send / receive);
* the records of senders blocked on endpoints it OWNS (`InTr`): their in-transit message.

Policy (`CompE`): an endpoint capability points at an endpoint object; WRITE links holder and owner in
BOTH directions (the acknowledgement channel is explicit); READ only in the owner's domain; a thread
blocked sending on `e` is linked both ways to the owner and still holds a WRITE capability to `e`;
a blocked receiver lives in the owner's domain; and ALL holders of capabilities to one endpoint flow to
each other (a shared queue is shared state: two senders cannot be kept apart through it).
-/
namespace Synthyrion.NIE
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Synthyrion.NIX Classical

/-- `u` holds an endpoint capability to `e` in one of its own threads. -/
def VisEp (cfg : CfgX) (u : Nat) (s : KState) (e : Nat) : Prop :=
  ∃ i y c, cfg.domT y = u ∧ s.slots (y, i) = some c ∧ c.kind = .endpoint ∧ c.obj = e

/-- Thread `x` is a sender blocked on an endpoint owned by `u`. -/
def InTr (cfg : CfgX) (u : Nat) (s : KState) (x : Nat) : Prop :=
  ∃ th e, s.threads x = some th ∧ th.st = .blockedSend e ∧ cfg.domN e = u

def eqvE (cfg : CfgX) (u : Nat) (s t : KState) : Prop :=
  eqvO cfg u s t ∧
  (∀ e, VisEp cfg u s e → s.ipc e = t.ipc e) ∧
  (∀ e q x, VisEp cfg u s e → s.ipc e = some (.ep q) → x ∈ q → s.threads x = t.threads x) ∧
  (∀ x, InTr cfg u s x ∨ InTr cfg u t x → s.threads x = t.threads x)

def CompE (cfg : CfgX) (s : KState) : Prop :=
  CompX cfg s ∧
  (∀ t i c, s.slots (t, i) = some c → c.kind = .endpoint →
      (∃ q, s.ipc c.obj = some (.ep q)) ∧
      (c.rights.has R_WRITE → cfg.fl (cfg.domT t) (cfg.domN c.obj) ∧ cfg.fl (cfg.domN c.obj) (cfg.domT t)) ∧
      (c.rights.has R_READ → cfg.domT t = cfg.domN c.obj)) ∧
  (∀ x th e, s.threads x = some th → th.st = .blockedSend e →
      (cfg.fl (cfg.domT x) (cfg.domN e) ∧ cfg.fl (cfg.domN e) (cfg.domT x)) ∧
      ∃ i y c, cfg.domT y = cfg.domT x ∧ s.slots (y, i) = some c ∧ c.kind = .endpoint ∧ c.obj = e ∧
        c.rights.has R_WRITE) ∧
  (∀ x th e, s.threads x = some th → th.st = .blockedRecv e → cfg.domT x = cfg.domN e) ∧
  (∀ t i c t' i' c', s.slots (t, i) = some c → c.kind = .endpoint → s.slots (t', i') = some c' →
      c'.kind = .endpoint → c.obj = c'.obj → cfg.fl (cfg.domT t) (cfg.domT t'))

theorem visEp_iff (cfg : CfgX) (u : Nat) (s t : KState) (h : eqvO cfg u s t) (e : Nat) :
    VisEp cfg u s e ↔ VisEp cfg u t e := by
  constructor
  · rintro ⟨i, y, c, hy, hs, hk, ho⟩
    exact ⟨i, y, c, hy, by rw [← h.2.2.2.1 (y, i) hy]; exact hs, hk, ho⟩
  · rintro ⟨i, y, c, hy, hs, hk, ho⟩
    exact ⟨i, y, c, hy, by rw [h.2.2.2.1 (y, i) hy]; exact hs, hk, ho⟩

theorem inTr_of_eq (cfg : CfgX) (u : Nat) (s t : KState) (x : Nat) (h : s.threads x = t.threads x) :
    InTr cfg u s x ↔ InTr cfg u t x := by
  unfold InTr; rw [h]

theorem eqvE_refl (cfg : CfgX) (u : Nat) (s : KState) : eqvE cfg u s s :=
  ⟨eqvO_refl cfg u s, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem eqvE_symm (cfg : CfgX) (u : Nat) (s t : KState) (h : eqvE cfg u s t) : eqvE cfg u t s := by
  obtain ⟨ho, h1, h3, h2⟩ := h
  refine ⟨eqvO_symm cfg u s t ho, fun e he => ?_, fun e q x he hq hx => ?_, fun x hx => ?_⟩
  · exact (h1 e ((visEp_iff cfg u s t ho e).2 he)).symm
  · have hs := (visEp_iff cfg u s t ho e).2 he
    have hipc := h1 e hs
    exact (h3 e q x hs (by rw [hipc]; exact hq) hx).symm
  · exact (h2 x hx.symm).symm

theorem eqvE_trans (cfg : CfgX) (u : Nat) (s t r : KState) (h : eqvE cfg u s t) (h' : eqvE cfg u t r) :
    eqvE cfg u s r := by
  obtain ⟨ho, h1, h3, h2⟩ := h
  obtain ⟨ho', h1', h3', h2'⟩ := h'
  refine ⟨eqvO_trans cfg u s t r ho ho', fun e he => ?_, fun e q x he hq hx => ?_, fun x hx => ?_⟩
  · exact (h1 e he).trans (h1' e ((visEp_iff cfg u s t ho e).1 he))
  · have ht := (visEp_iff cfg u s t ho e).1 he
    have hq' : t.ipc e = some (.ep q) := by rw [← h1 e he]; exact hq
    exact (h3 e q x he hq hx).trans (h3' e q x ht hq' hx)
  · rcases hx with hs | hr
    · have e1 := h2 x (Or.inl hs)
      have ht : InTr cfg u t x := (inTr_of_eq cfg u s t x e1).1 hs
      exact e1.trans (h2' x (Or.inl ht))
    · have e1 := h2' x (Or.inr hr)
      have ht : InTr cfg u t x := (inTr_of_eq cfg u t r x e1).2 hr
      exact (h2 x (Or.inr ht)).trans e1

end Synthyrion.NIE

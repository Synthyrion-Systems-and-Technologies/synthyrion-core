-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE3
/-!
# Synchronous endpoints, part 4: the combined event set, and lifting the old events
-/
namespace Synthyrion.NIE
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Synthyrion.NIX Classical

inductive EvE
  | old (e : EvX)
  | send (t a v : Nat)
  | recv (t a : Nat)

def EvE.toE : EvE → Event
  | .old e => e.toE
  | .send t a v => .user t (.send a v)
  | .recv t a => .user t (.recv a)

def domEE (cfg : CfgX) : EvE → Nat
  | .old e => domX cfg e
  | .send t _ _ => cfg.domT t
  | .recv t _ => cfg.domT t

def extraE : EvE → KState → KState → Prop
  | .old e, s, s' => extraX e s s'
  | _, _, _ => True

def nstepE (cfg : CfgX) (e : EvE) (s s' : KState) : Prop :=
  Inv s ∧ CompE cfg s ∧ Step e.toE s s' ∧ extraE e s s'

theorem eqvE_sc_keeps (cfg : CfgX) (u : Nat) (s s' t t' : KState) (hIs : Inv s) (hIt : Inv t)
    (hCs : CompE cfg s) (hCt : CompE cfg t) (h1 : eqvE cfg u s t) (hKs : Keeps s s') (hKt : Keeps t t')
    (hO : eqvO cfg u s' t') : eqvE cfg u s' t' := by
  obtain ⟨hs1, hs2, hs3⟩ := hKs
  obtain ⟨ht1, ht2, ht3⟩ := hKt
  have hvis : ∀ e, VisEp cfg u s' e → VisEp cfg u s e ∧ VisEp cfg u t e := by
    intro e he
    have he' := (visEp_slots cfg u hs1 e).1 he
    exact ⟨he', (visEp_iff cfg u s t h1.1 e).1 he'⟩
  refine ⟨hO, fun e he => ?_, fun e q x he hq hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hvs, hvt⟩ := hvis e he
    obtain ⟨q, hq⟩ := ep_shape cfg u s hCs e hvs
    obtain ⟨q', hq'⟩ := ep_shape cfg u t hCt e hvt
    rw [hs2 e q hq, ht2 e q' hq', h1.2.1 e hvs]
  · obtain ⟨hvs, hvt⟩ := hvis e he
    obtain ⟨q0, hq0⟩ := ep_shape cfg u s hCs e hvs
    have hsame : s'.ipc e = s.ipc e := hs2 e q0 hq0
    have hq1 : s.ipc e = some (.ep q) := by rw [← hsame]; exact hq
    have hq2 : t.ipc e = some (.ep q) := by rw [← h1.2.1 e hvs]; exact hq1
    obtain ⟨th, hth, hb⟩ := hIs.ipc.ep_mem e q x hq1 hx
    obtain ⟨th', hth', hb'⟩ := hIt.ipc.ep_mem e q x hq2 hx
    have e1 := hs3.1 x th e hth hb
    have e2 := ht3.1 x th' e hth' hb'
    have e3 := h1.2.2.1 e q x hvs hq1 hx
    have hth_eq : th = th' := Option.some.inj (hth.symm.trans (e3.trans hth'))
    rw [e1, e2, hth_eq]
  · rcases hx with ⟨th, e, hth, hb, ho⟩ | ⟨th, e, hth, hb, ho⟩
    · have hs0 := hs3.2 x th e hth (Or.inl hb)
      have hin : InTr cfg u s x := ⟨th, e, hs0, hb, ho⟩
      have e3 := h1.2.2.2 x (Or.inl hin)
      have ht1' : t.threads x = some th := by rw [← e3]; exact hs0
      have := ht3.1 x th e ht1' (Or.inl hb)
      rw [hth, this]
    · have ht0 := ht3.2 x th e hth (Or.inl hb)
      have hin : InTr cfg u t x := ⟨th, e, ht0, hb, ho⟩
      have e3 := h1.2.2.2 x (Or.inr hin)
      have hs1' : s.threads x = some th := by rw [e3]; exact ht0
      have := hs3.1 x th e hs1' (Or.inl hb)
      rw [hth, this]

theorem lrE_old (cfg : CfgX) (e0 : EvX) (s s' : KState) (u : Nat) (h : nstepE cfg (.old e0) s s')
    (hn : ¬ cfg.fl (domX cfg e0) u) : eqvE cfg u s s' :=
  eqvE_of_keeps cfg u s s' h.1 h.2.1
    (lrX cfg e0 s s' u ⟨h.1, h.2.1.1, h.2.2.1, h.2.2.2⟩ hn)
    (old_keeps e0 s s' h.1 h.2.2.1 h.2.2.2)

theorem scE_old (cfg : CfgX) (e0 : EvX) (s s' t t' : KState) (u : Nat) (hs : nstepE cfg (.old e0) s s')
    (ht : nstepE cfg (.old e0) t t') (hf : cfg.fl (domX cfg e0) u) (h1 : eqvE cfg u s t)
    (h2 : eqvE cfg (domX cfg e0) s t) : eqvE cfg u s' t' :=
  eqvE_sc_keeps cfg u s s' t t' hs.1 ht.1 hs.2.1 ht.2.1 h1
    (old_keeps e0 s s' hs.1 hs.2.2.1 hs.2.2.2) (old_keeps e0 t t' ht.1 ht.2.2.1 ht.2.2.2)
    (scX cfg e0 s s' t t' u ⟨hs.1, hs.2.1.1, hs.2.2.1, hs.2.2.2⟩ ⟨ht.1, ht.2.1.1, ht.2.2.1, ht.2.2.2⟩
      hf h1.1 h2.1)

end Synthyrion.NIE

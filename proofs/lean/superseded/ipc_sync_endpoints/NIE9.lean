-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE8
/-!
# Intransitive A6 over the kernel `Step`, with synchronous endpoints

`sysE cfg` extends `sysIX` by the two synchronous IPC events, send and receive, under the endpoint
policy `CompE`. `guardE_ni` is the intransitive non-interference theorem for ANY policy `cfg` meeting
`CompE`: the final view of a domain `d` after a trace equals its view after the trace purged of the
events that cannot reach `d`.

`epChainCfg` is the cross-domain-solution instance: client (0) -> guard (1) -> server (2), the kernel
(3) flows to everyone. A client holding a send capability on a guard-owned endpoint has a two-way link
to the guard (the acknowledgement channel) but NO flow to the server.

Scope (honest): the observation `eqvE` is richer than `eqvO` (it adds queue and in-transit records of
endpoints a domain holds), and the policy forces all holders of one endpoint to flow to each other, so
a domain cannot be kept apart from a peer that shares an endpoint with it. Capability operations
(copy, mint, revoke, ...) are NOT in this system; PROOF-ISABELLE owns them first.
-/
namespace Synthyrion.NIE
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Synthyrion.NIX Classical

theorem lrE (cfg : CfgX) (e : EvE) (s s' : KState) (u : Nat) (h : nstepE cfg e s s')
    (hn : ¬ cfg.fl (domEE cfg e) u) : eqvE cfg u s s' := by
  cases e with
  | old e0 => exact lrE_old cfg e0 s s' u h hn
  | send t a v => exact lrE_send cfg t a v u s s' h.1 h.2.1 h.2.2.1 hn
  | recv t a => exact lrE_recv cfg t a u s s' h.1 h.2.1 h.2.2.1 hn

theorem scE (cfg : CfgX) (e : EvE) (s s' t t' : KState) (u : Nat) (hs : nstepE cfg e s s')
    (ht : nstepE cfg e t t') (hf : cfg.fl (domEE cfg e) u) (h1 : eqvE cfg u s t)
    (h2 : eqvE cfg (domEE cfg e) s t) : eqvE cfg u s' t' := by
  cases e with
  | old e0 => exact scE_old cfg e0 s s' t t' u hs ht hf h1 h2
  | send x a v => exact scE_send cfg x a v u s s' t t' hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2.1 ht.2.2.1 h1 h2
  | recv x a => exact scE_recv cfg x a u s s' t t' hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2.1 ht.2.2.1 h1 h2

noncomputable def sysE (cfg : CfgX) : NISysI where
  S := KState
  E := EvE
  D := Nat
  step := nstepE cfg
  dom := domEE cfg
  flow := cfg.fl
  eqv := eqvE cfg
  flow_refl := cfg.refl
  eqv_refl := eqvE_refl cfg
  eqv_symm := eqvE_symm cfg
  eqv_trans := eqvE_trans cfg
  local_respect := lrE cfg
  step_consistent := fun e s s' t t' d hs ht hf h1 h2 => scE cfg e s s' t t' d hs ht hf h1 h2

/-- **Intransitive non-interference with synchronous endpoints**, for any policy meeting `CompE`. -/
theorem guardE_ni (cfg : CfgX) (d : Nat) (α : List EvE) (s s' t' : KState)
    (h1 : (sysE cfg).Run α s s') (h2 : (sysE cfg).Run ((sysE cfg).ipurge d α) s t') :
    eqvE cfg d s' t' :=
  (sysE cfg).ini d α s s' t' h1 h2

/-- Every event lands in a good state, so runs never get stuck on the policy. -/
theorem sysE_good (cfg : CfgX) (e : EvE) (s s' : KState) (h : nstepE cfg e s s') :
    Inv s' ∧ CompE cfg s' := nstepE_good cfg e s s' h

/-- Synchronous IPC needs a TWO-WAY link between neighbours (the acknowledgement channel), so the
endpoint chain is client <-> guard <-> server, with the kernel (3) flowing to everyone. There is still
no client <-> server edge. -/
def epChainFl (a b : Nat) : Prop :=
  a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ a = 3

def epChainCfg (domT domN domI : Nat → Nat) : CfgX where
  fl := epChainFl
  domT := domT
  domN := domN
  domI := domI
  kdom := 3
  refl := fun d => Or.inl rfl
  kflow := fun d => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem epChain_no_bypass : ¬ epChainFl 0 2 ∧ ¬ epChainFl 2 0 := by simp [epChainFl]
theorem epChain_hops : epChainFl 0 1 ∧ epChainFl 1 2 := by simp [epChainFl]

/-- The server's view of ANY run (events of all kinds, endpoints included) is its view of the purged run. -/
theorem chainE_server_view (domT domN domI : Nat → Nat) (α : List EvE) (s s' t' : KState)
    (h1 : (sysE (epChainCfg domT domN domI)).Run α s s')
    (h2 : (sysE (epChainCfg domT domN domI)).Run ((sysE (epChainCfg domT domN domI)).ipurge (2 : Nat) α) s t') :
    eqvE (epChainCfg domT domN domI) 2 s' t' :=
  guardE_ni (epChainCfg domT domN domI) 2 α s s' t' h1 h2

/-- A client send (domain 0) that the guard never forwards is purged from the server's view. -/
theorem client_send_purged (domT domN domI : Nat → Nat) (t a v : Nat)
    (ht : domT t = 0) :
    (sysE (epChainCfg domT domN domI)).ipurge (2 : Nat) [EvE.send t a v] = [] := by
  have : ¬ ∃ w, (sysE (epChainCfg domT domN domI)).Src [] (2 : Nat) w ∧
      (sysE (epChainCfg domT domN domI)).flow ((sysE (epChainCfg domT domN domI)).dom (EvE.send t a v)) w := by
    rintro ⟨w, hw, hf⟩
    have hw' : w = (2 : Nat) := hw
    subst hw'
    have hf' : epChainFl (domT t) 2 := hf
    rw [ht] at hf'
    exact epChain_no_bypass.1 hf'
  simp only [NISysI.ipurge, if_neg this]

/-- ... but if the guard (domain 1) then acts towards the server, the client's send is kept. -/
theorem client_send_then_guard_kept (domT domN domI : Nat → Nat) (t a v t2 a2 v2 : Nat)
    (h1 : domT t = 0) (h2 : domT t2 = 1) :
    (sysE (epChainCfg domT domN domI)).ipurge (2 : Nat) [EvE.send t a v, EvE.send t2 a2 v2] =
      [EvE.send t a v, EvE.send t2 a2 v2] := by
  have k2 : ∃ x, (sysE (epChainCfg domT domN domI)).Src [] (2 : Nat) x ∧
      (sysE (epChainCfg domT domN domI)).flow ((sysE (epChainCfg domT domN domI)).dom (EvE.send t2 a2 v2)) x := by
    refine ⟨(2 : Nat), rfl, ?_⟩
    show epChainFl (domT t2) 2
    rw [h2]; exact epChain_hops.2
  have k1 : ∃ x, (sysE (epChainCfg domT domN domI)).Src [EvE.send t2 a2 v2] (2 : Nat) x ∧
      (sysE (epChainCfg domT domN domI)).flow ((sysE (epChainCfg domT domN domI)).dom (EvE.send t a v)) x := by
    refine ⟨(1 : Nat), Or.inr ⟨?_, k2⟩, ?_⟩
    · show (1 : Nat) = domT t2
      rw [h2]
    · show epChainFl (domT t) 1
      rw [h1]; exact epChain_hops.1
  simp only [NISysI.ipurge, if_pos k1, if_pos k2]
  rfl

end Synthyrion.NIE

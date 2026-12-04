-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIE9
import Synthyrion.Spec.Reach
open Synthyrion.Spec Synthyrion.NIX Synthyrion.NIE
-- CONTROL: client (0) and guard (1) CAN share an endpoint owned by the guard: the policy `CompE` holds on
-- a concrete state where both hold a WRITE capability to endpoint 7 (the policy is satisfiable, not vacuous),
-- and the same chain has no client <-> server edge.
def cfgS : CfgX := epChainCfg (fun t => t) (fun n => if n = 7 then 1 else 3) (fun n => n)
def sS : KState := { initState with
  slots := fun x => if x = (0, 0) ∨ x = (1, 0) then some ⟨.endpoint, 7, R_WRITE⟩ else none
  ipc := fun e => if e = 7 then some (.ep []) else none }
theorem control_comp_ep : CompE cfgS sS := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro t i c hc hk
    simp [sS] at hc
    obtain ⟨_, rfl⟩ := hc
    simp at hk
  · intro t i c hc hk
    simp [sS] at hc
    obtain ⟨_, rfl⟩ := hc
    simp at hk
  · intro n b hb; simp [sS, initState] at hb
  · intro r th e hr; simp [sS, initState] at hr
  · intro t th ht; simp [sS, initState] at ht
  · intro c th hc; simp [sS, initState] at hc
  · intro t i c hc hk
    simp [sS] at hc
    obtain ⟨hti, rfl⟩ := hc
    refine ⟨⟨[], by simp [sS]⟩, fun _ => ?_, fun hr => ?_⟩
    · rcases hti with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [cfgS, epChainCfg, epChainFl]
    · exfalso; revert hr; decide
  · intro x th e hx hb; simp [sS, initState] at hx
  · intro x th e hx hb; simp [sS, initState] at hx
  · intro t i c t' i' c' h1 k1 h2 k2 ho
    simp [sS] at h1 h2
    obtain ⟨ht, rfl⟩ := h1
    obtain ⟨ht', rfl⟩ := h2
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [cfgS, epChainCfg, epChainFl]
theorem control_ep_chain_no_bypass : ¬ epChainFl 0 2 ∧ ¬ epChainFl 2 0 := epChain_no_bypass
theorem control_ep_hops : epChainFl 0 1 ∧ epChainFl 1 0 ∧ epChainFl 1 2 ∧ epChainFl 2 1 := by
  simp [epChainFl]

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIX5
/-!
# Intransitive A6 over the kernel `Step`: the verified guard / filter partition

`sysIX cfg` is the intransitive non-interference system over the real kernel transition relation for
signal, wait, fault, fault-reply, IRQ, the domain scheduler decision, idle and the static domain switch.
`guard_ni` is the theorem for ANY policy `cfg`; `chainCfg` instantiates it as a cross-domain solution:

    client (0) --> guard (1) --> server (2)         kernel (3) flows to everyone

The client has NO direct flow to the server. `chain_server_view` says: whatever the client does, the
server's view of any run equals its view of the run with the purged trace, so the client influences the
server only through events of the guard that come after the client's.

DOD-INTEGRATION-1 (verified guard / filter partition): this is the kernel-level half. What the guard
does with a message (filtering) is application logic outside this theorem.
-/
namespace Synthyrion.NIX
open Synthyrion.Spec Synthyrion.InfoFlow Synthyrion.InfoFlowI Synthyrion.NIFault Synthyrion.NIComb
  Synthyrion.NISched Classical

noncomputable def sysIX (cfg : CfgX) : NISysI where
  S := KState
  E := EvX
  D := Nat
  step := nstepX cfg
  dom := domX cfg
  flow := cfg.fl
  eqv := eqvO cfg
  flow_refl := cfg.refl
  eqv_refl := eqvO_refl cfg
  eqv_symm := eqvO_symm cfg
  eqv_trans := eqvO_trans cfg
  local_respect := lrX cfg
  step_consistent := fun e s s' t t' d hs ht hf h1 h2 => scX cfg e s s' t t' d hs ht hf h1 h2

/-- **Intransitive non-interference over the kernel `Step`**, for any (not necessarily transitive) policy. -/
theorem guard_ni (cfg : CfgX) (d : Nat) (α : List EvX) (s s' t' : KState)
    (h1 : (sysIX cfg).Run α s s') (h2 : (sysIX cfg).Run ((sysIX cfg).ipurge d α) s t') :
    eqvO cfg d s' t' :=
  (sysIX cfg).ini d α s s' t' h1 h2

/-- Every event of the system lands in a good state, so runs never get stuck on the policy. -/
theorem sysIX_good (cfg : CfgX) (e : EvX) (s s' : KState) (h : nstepX cfg e s s') :
    Inv s' ∧ CompX cfg s' := nstepX_good cfg e s s' h

/-- The guard / filter chain: 0 -> 1 -> 2 and nothing else except the kernel (3), which flows to all. -/
def chainFl (a b : Nat) : Prop := a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ a = 3

def chainCfg (domT domN domI : Nat → Nat) : CfgX where
  fl := chainFl
  domT := domT
  domN := domN
  domI := domI
  kdom := 3
  refl := fun d => Or.inl rfl
  kflow := fun d => Or.inr (Or.inr (Or.inr rfl))

theorem chain_no_bypass : ¬ chainFl 0 2 := by simp [chainFl]
theorem chain_hops : chainFl 0 1 ∧ chainFl 1 2 := by simp [chainFl]

/-- The server's view of ANY run is its view of the purged run: the client matters only through the guard. -/
theorem chain_server_view (domT domN domI : Nat → Nat) (α : List EvX) (s s' t' : KState)
    (h1 : (sysIX (chainCfg domT domN domI)).Run α s s')
    (h2 : (sysIX (chainCfg domT domN domI)).Run ((sysIX (chainCfg domT domN domI)).ipurge (2 : Nat) α) s t') :
    eqvO (chainCfg domT domN domI) 2 s' t' :=
  guard_ni (chainCfg domT domN domI) 2 α s s' t' h1 h2

/-- A client event (domain 0) that the guard never forwards is purged from the server's view. -/
theorem client_event_purged (domT domN domI : Nat → Nat) (e : EvX)
    (he : domX (chainCfg domT domN domI) e = 0) :
    (sysIX (chainCfg domT domN domI)).ipurge (2 : Nat) [e] = [] := by
  have : ¬ ∃ w, (sysIX (chainCfg domT domN domI)).Src [] (2 : Nat) w ∧
      (sysIX (chainCfg domT domN domI)).flow ((sysIX (chainCfg domT domN domI)).dom e) w := by
    rintro ⟨w, hw, hf⟩
    have hw' : w = (2 : Nat) := hw
    subst hw'
    have hf' : chainFl (domX (chainCfg domT domN domI) e) 2 := hf
    rw [he] at hf'
    exact chain_no_bypass hf'
  simp only [NISysI.ipurge, if_neg this]

/-- ... but if the guard (domain 1) acts afterwards towards the server, the client's event is kept. -/
theorem client_then_guard_kept (domT domN domI : Nat → Nat) (e1 e2 : EvX)
    (h1 : domX (chainCfg domT domN domI) e1 = 0) (h2 : domX (chainCfg domT domN domI) e2 = 1) :
    (sysIX (chainCfg domT domN domI)).ipurge (2 : Nat) [e1, e2] = [e1, e2] := by
  have k2 : ∃ x, (sysIX (chainCfg domT domN domI)).Src [] (2 : Nat) x ∧
      (sysIX (chainCfg domT domN domI)).flow ((sysIX (chainCfg domT domN domI)).dom e2) x := by
    refine ⟨(2 : Nat), rfl, ?_⟩
    show chainFl (domX (chainCfg domT domN domI) e2) 2
    rw [h2]; exact chain_hops.2
  have k1 : ∃ x, (sysIX (chainCfg domT domN domI)).Src [e2] (2 : Nat) x ∧
      (sysIX (chainCfg domT domN domI)).flow ((sysIX (chainCfg domT domN domI)).dom e1) x := by
    refine ⟨(1 : Nat), Or.inr ⟨?_, k2⟩, ?_⟩
    · show (1 : Nat) = domX (chainCfg domT domN domI) e2
      rw [h2]
    · show chainFl (domX (chainCfg domT domN domI) e1) 1
      rw [h1]; exact chain_hops.1
  simp only [NISysI.ipurge, if_pos k1, if_pos k2]
  rfl

end Synthyrion.NIX

-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.PartNI
import Synthyrion.Spec.InfoFlowI
/-!
# A6, intransitive instance: partition scheduler + IPC with a declassifier

The partition model of `PartNI` never needed transitivity of the channel relation for its two unwinding
conditions (a send writes only the receiver's incoming mailbox; a receive changes only the receiver),
so it is non-interfering under ANY channel relation, including a declassification chain
client -> filter -> server in which the client may not send to the server directly.
`partni_intransitive` is the Rushby-style theorem for that setting; `client_alone_invisible` and
`client_via_filter_kept` show the policy is not vacuous: a client send nobody forwards is purged from the
server's view, one the filter forwards is not.
-/
namespace Synthyrion.PartNI
open Synthyrion.InfoFlowI

variable (next : Nat → Nat) (chan : Nat → Nat → Prop)

/-- The partition system as an intransitive non-interference system: NO transitivity hypothesis. -/
def sysI : NISysI where
  S := St
  E := Ev
  D := Dom
  step := PStep next chan
  dom := domE
  flow := flowD chan
  eqv := eqvD
  flow_refl := flowD_refl chan
  eqv_refl := eqvD_refl
  eqv_symm := eqvD_symm
  eqv_trans := eqvD_trans
  local_respect := local_respect_P next chan
  step_consistent := step_consistent_P next chan

/-- **Intransitive non-interference of the partition scheduler with IPC**, for every channel relation. -/
theorem partni_intransitive (d : Dom) (α : List Ev) (s s' t' : St)
    (h1 : (sysI next chan).Run α s s') (h2 : (sysI next chan).Run ((sysI next chan).ipurge d α) s t') :
    eqvD d s' t' :=
  (sysI next chan).ini d α s s' t' h1 h2

/-- The declassification chain: partition 0 may send to 1, 1 may send to 2, nothing else. -/
def chainChan (a b : Nat) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- The client (0) has no direct flow to the server (2). -/
theorem client_not_server : ¬ flowD chainChan (.part 0) (.part 2) := by
  simp [flowD, chainChan]

/-- ...but the chain exists: the client flows to the filter and the filter to the server. -/
theorem chain_flows :
    flowD chainChan (.part 0) (.part 1) ∧ flowD chainChan (.part 1) (.part 2) := by
  simp [flowD, chainChan]

/-- A client send that nobody forwards is purged from the server's view. -/
theorem client_alone_invisible (next : Nat → Nat) (v : Nat) :
    (sysI next chainChan).ipurge (.part 2) [Ev.send 0 1 v] = [] := by
  have : ¬ ∃ w, (sysI next chainChan).Src [] (.part 2) w ∧
      (sysI next chainChan).flow ((sysI next chainChan).dom (Ev.send 0 1 v)) w := by
    rintro ⟨w, hw, hf⟩
    have hw' : w = .part 2 := hw
    subst hw'
    exact client_not_server hf
  simp only [NISysI.ipurge, if_neg this]

/-- ...but when the filter forwards to the server afterwards, the client's send is kept. -/
theorem client_via_filter_kept (next : Nat → Nat) (v w : Nat) :
    (sysI next chainChan).ipurge (.part 2) [Ev.send 0 1 v, Ev.send 1 2 w] =
      [Ev.send 0 1 v, Ev.send 1 2 w] := by
  have h2 : ∃ x, (sysI next chainChan).Src [] (.part 2) x ∧
      (sysI next chainChan).flow ((sysI next chainChan).dom (Ev.send 1 2 w)) x :=
    ⟨.part 2, rfl, chain_flows.2⟩
  have h1 : ∃ x, (sysI next chainChan).Src [Ev.send 1 2 w] (.part 2) x ∧
      (sysI next chainChan).flow ((sysI next chainChan).dom (Ev.send 0 1 v)) x :=
    ⟨.part 1, Or.inr ⟨rfl, h2⟩, chain_flows.1⟩
  simp only [NISysI.ipurge, if_pos h1, if_pos h2]
  rfl

end Synthyrion.PartNI

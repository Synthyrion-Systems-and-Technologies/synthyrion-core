(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the capability / IPC non-interference unit (PROOF-NI u1).  Each defines a
   deliberately leaky step and PROVES it violates local respect: the actor's label (client, 1) does
   not flow to label 0, yet the step changes something label 0 can see.  Must build green; the
   sessions SYNTHYRION_Plant_NICap_Attempt / SYNTHYRION_Plant_NIIpc_Attempt try to prove the real local-respect
   property for the leaky step and must FAIL. *)
theory Plant_ConvictNI
  imports SYNTHYRION_Core.Synthyrion_NI2Example
begin

section ‹Plant 9: a capability copy that bypasses the policy (writes into any CNode)›

definition bad_copy_any :: "kstate ⇒ slot ⇒ slot ⇒ kstate" where
  "bad_copy_any s src dst ≡ s⦇ caps := (caps s)(dst := caps s src), cdt := (cdt s)(dst ↦ src) ⦈"

lemma plant_capcopy_convicted:
  "ni_inv G_ex 99 (init_state d_ex) ∧ ¬ lflow G_ex (lab G_ex 11) 0
   ∧ ¬ ni_eq G_ex 99 0 (init_state d_ex) (bad_copy_any (init_state d_ex) (10, 1) (50, 0))"
proof -
  have "¬ ni_eq G_ex 99 0 (init_state d_ex) (bad_copy_any (init_state d_ex) (10, 1) (50, 0))"
  proof
    assume h: "ni_eq G_ex 99 0 (init_state d_ex) (bad_copy_any (init_state d_ex) (10, 1) (50, 0))"
    have f: "lflow G_ex (lab G_ex (fst (50::nat, 0::nat))) 0" by simp
    from ni_eqD(8)[OF h f] show False
      by (simp add: bad_copy_any_def init_state_def d_ex_def)
  qed
  then show ?thesis using boot_ni_inv ex_no_flow_1_0 by simp
qed

section ‹Plant 10: a send that delivers into a thread of another partition without any endpoint›

text ‹The real send reaches only objects named by an endpoint capability the actor holds, and the
  policy refinement makes that endpoint's label flow with the actor's.  This step writes the message
  straight into a chosen thread's message register.›
definition bad_send_direct :: "kstate ⇒ oid ⇒ nat ⇒ kstate" where
  "bad_send_direct s r m ≡ (case tcbs s r of None ⇒ s | Some tc ⇒ s⦇ tcbs := (tcbs s)(r ↦ tc⦇ tcb_msg := m ⦈) ⦈)"

lemma plant_ipcdirect_convicted:
  "let s = (init_state d_ex)⦇ tcbs := (tcbs (init_state d_ex))(41 ↦ default_tcb) ⦈
   in ¬ lflow G_ex (lab G_ex 11) 0 ∧ ¬ ni_eq G_ex 99 0 s (bad_send_direct s 41 7)"
proof -
  let ?s = "(init_state d_ex)⦇ tcbs := (tcbs (init_state d_ex))(41 ↦ default_tcb) ⦈"
  have "¬ ni_eq G_ex 99 0 ?s (bad_send_direct ?s 41 7)"
  proof
    assume h: "ni_eq G_ex 99 0 ?s (bad_send_direct ?s 41 7)"
    have f: "lflow G_ex (lab G_ex 41) 0" by simp
    from ni_eqD(3)[OF h f] show False
      by (simp add: bad_send_direct_def init_state_def d_ex_def default_tcb_def)
  qed
  then show ?thesis using ex_no_flow_1_0 by (simp add: Let_def)
qed

end

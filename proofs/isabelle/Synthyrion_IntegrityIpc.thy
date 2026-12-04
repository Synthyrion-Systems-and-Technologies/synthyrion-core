(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A5 (continued): integrity for IPC, signals, priorities, restart,
   faults, IRQ handler binding and VCPU binding, and the top-level theorem over `step`. *)
theory Synthyrion_IntegrityIpc
  imports Synthyrion_Integrity
begin

section ‹Frame lemmas for the TCB-state updates›

lemma croot_wake: "tcbs (wake s r m b) x = Some tc ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc = tcb_croot tc0"
  by (cases "tcbs s r") (auto simp: wake_def split: if_splits)
lemma croot_block: "tcbs (block s r st m b) x = Some tc ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc = tcb_croot tc0"
  by (cases "tcbs s r") (auto simp: block_def split: if_splits)
lemma croot_take: "tcbs (take_msg s r m b) x = Some tc ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc = tcb_croot tc0"
  by (cases "tcbs s r") (auto simp: take_msg_def split: if_splits)
lemma croot_setst: "tcbs (set_state s r st) x = Some tc ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc = tcb_croot tc0"
  by (cases "tcbs s r") (auto simp: set_state_def split: if_splits)

lemma wake_other: "x ≠ r ⟹ tcbs (wake s r m b) x = tcbs s x"
  by (cases "tcbs s r") (auto simp: wake_def)
lemma block_other: "x ≠ r ⟹ tcbs (block s r st m b) x = tcbs s x"
  by (cases "tcbs s r") (auto simp: block_def)
lemma take_other: "x ≠ r ⟹ tcbs (take_msg s r m b) x = tcbs s x"
  by (cases "tcbs s r") (auto simp: take_msg_def)
lemma setst_other: "x ≠ r ⟹ tcbs (set_state s r st) x = tcbs s x"
  by (cases "tcbs s r") (auto simp: set_state_def)

lemma neq_imp_eq: "⟦ a ≠ b; y ≠ t ⟹ a = b ⟧ ⟹ y = t" by blast

lemma wake_ipc_only: "ipc_only s (wake s r m b) x"
  unfolding ipc_only_def by (cases "tcbs s r"; cases "x = r") (auto simp: wake_def)
lemma block_ipc_only: "ipc_only s (block s r st m b) x"
  unfolding ipc_only_def by (cases "tcbs s r"; cases "x = r") (auto simp: block_def)
lemma take_ipc_only: "ipc_only s (take_msg s r m b) x"
  unfolding ipc_only_def by (cases "tcbs s r"; cases "x = r") (auto simp: take_msg_def)
lemma setst_ipc_only: "ipc_only s (set_state s r st) x"
  unfolding ipc_only_def by (cases "tcbs s r"; cases "x = r") (auto simp: set_state_def)

lemma wake_caps [simp]: "caps (wake s r m b) = caps s" "cdt (wake s r m b) = cdt s"
  "cnodes (wake s r m b) = cnodes s" "vcpus (wake s r m b) = vcpus s"
  "irq_ntfn (wake s r m b) = irq_ntfn s" "irq_state (wake s r m b) = irq_state s"
  "cur (wake s r m b) = cur s" "cur_dom (wake s r m b) = cur_dom s"
  "dom_sched (wake s r m b) = dom_sched s" "dom_idx (wake s r m b) = dom_idx s" "dom_left (wake s r m b) = dom_left s"
  by (cases "tcbs s r"; simp add: wake_def)+
lemma block_caps [simp]: "caps (block s r st m b) = caps s" "cdt (block s r st m b) = cdt s"
  "cnodes (block s r st m b) = cnodes s" "vcpus (block s r st m b) = vcpus s"
  "irq_ntfn (block s r st m b) = irq_ntfn s" "irq_state (block s r st m b) = irq_state s"
  "cur (block s r st m b) = cur s" "cur_dom (block s r st m b) = cur_dom s"
  "dom_sched (block s r st m b) = dom_sched s" "dom_idx (block s r st m b) = dom_idx s" "dom_left (block s r st m b) = dom_left s"
  by (cases "tcbs s r"; simp add: block_def)+
lemma take_caps [simp]: "caps (take_msg s r m b) = caps s" "cdt (take_msg s r m b) = cdt s"
  "cnodes (take_msg s r m b) = cnodes s" "vcpus (take_msg s r m b) = vcpus s"
  "irq_ntfn (take_msg s r m b) = irq_ntfn s" "irq_state (take_msg s r m b) = irq_state s"
  "cur (take_msg s r m b) = cur s" "cur_dom (take_msg s r m b) = cur_dom s"
  "dom_sched (take_msg s r m b) = dom_sched s" "dom_idx (take_msg s r m b) = dom_idx s" "dom_left (take_msg s r m b) = dom_left s"
  by (cases "tcbs s r"; simp add: take_msg_def)+
lemma setst_caps [simp]: "caps (set_state s r st) = caps s" "cdt (set_state s r st) = cdt s"
  "cnodes (set_state s r st) = cnodes s" "vcpus (set_state s r st) = vcpus s"
  "irq_ntfn (set_state s r st) = irq_ntfn s" "irq_state (set_state s r st) = irq_state s"
  "cur_dom (set_state s r st) = cur_dom s"
  "dom_sched (set_state s r st) = dom_sched s" "dom_idx (set_state s r st) = dom_idx s" "dom_left (set_state s r st) = dom_left s"
  by (cases "tcbs s r"; simp add: set_state_def)+

section ‹Authority from a capability held in the actor's CSpace›

lemma cap_auth_in:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and x: "x ∈ cap_auth (caps s sl)"
    and ob: "cap_obj (caps s sl) = Some o'"
  shows "x ∈ pol G (lab G t) (lab G o')"
proof -
  have wf: "pol_wf G" using pas_refinedD[OF R] by simp
  have cs: "Control ∈ pol G (lab G t) (lab G (fst sl))" by (rule ctl_slot[OF R ic])
  have "cap_auth (caps s sl) ⊆ pol G (lab G (fst sl)) (lab G o')"
    using pas_ok_at[OF R, of sl] ob unfolding pas_cap_ok_def by blast
  with x have "x ∈ pol G (lab G (fst sl)) (lab G o')" by blast
  then show ?thesis by (rule pol_wfD(4)[OF wf cs])
qed

lemma cr_wake_e: "tcbs (wake s r m b⦇ eps := E ⦈) x = Some tc ⟹ tcb_croot tc = Some r' ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r'"
  by (cases "tcbs s r") (auto simp: wake_def split: if_splits)

lemma cr_wake_n: "tcbs (wake s r m b⦇ ntfns := E ⦈) x = Some tc ⟹ tcb_croot tc = Some r' ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r'"
  by (cases "tcbs s r") (auto simp: wake_def split: if_splits)

lemma cr_block_e: "tcbs (block s r st m b⦇ eps := E ⦈) x = Some tc ⟹ tcb_croot tc = Some r' ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r'"
  by (cases "tcbs s r") (auto simp: block_def split: if_splits)

lemma cr_take_n: "tcbs (take_msg s r m b⦇ ntfns := E ⦈) x = Some tc ⟹ tcb_croot tc = Some r' ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r'"
  by (cases "tcbs s r") (auto simp: take_msg_def split: if_splits)

lemma cr_setst_e: "tcbs (set_state s r st⦇ eps := E ⦈) x = Some tc ⟹ tcb_croot tc = Some r' ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r'"
  by (cases "tcbs s r") (auto simp: set_state_def split: if_splits)

lemma cr_setst_n: "tcbs (set_state s r st⦇ ntfns := E ⦈) x = Some tc ⟹ tcb_croot tc = Some r' ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r'"
  by (cases "tcbs s r") (auto simp: set_state_def split: if_splits)

lemma cr_setst_take_e:
  "tcbs ((set_state (take_msg s t m b) x0 st)⦇ eps := E ⦈) x = Some tc ⟹ tcb_croot tc = Some r' ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r'"
  by (cases "tcbs s t"; cases "tcbs (take_msg s t m b) x0")
     (auto simp: set_state_def take_msg_def split: if_splits)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the fault / restart / IRQ non-interference unit (PROOF-SCHED-IPC).  Each defines a
   deliberately leaky step and PROVES it violates local respect (or the IRQ invariant): the actor's
   label does not flow to label 0, yet the step changes something label 0 can see.  Must build
   green; the sessions SYNTHYRION_Plant_NI3*_Attempt try to prove the real property for the leaky step and
   must FAIL. *)
theory Plant_ConvictNI3
  imports SYNTHYRION_NI3.Synthyrion_NI3Example SYNTHYRION_NI3.Synthyrion_SchedInv
begin

definition s_blk :: kstate where
  "s_blk ≡ (init_state d_ex)⦇ tcbs := (tcbs (init_state d_ex))(41 ↦ default_tcb⦇ tcb_state := BlockedFault ⦈) ⦈"

lemma s_blk_ni_inv: "ni3_inv G_ex 99 (init_state d_ex)" by (rule boot_ni3_inv)

section ‹Plant 11: a restart that needs no authority over the thread it restarts›

text ‹The real restart goes through a thread capability whose policy edge is `Control` of the actor's
  label over the target's label, and `Control` is a two-way flow edge.  This step restarts any thread.›
definition bad_restart_any :: "kstate ⇒ oid ⇒ kstate" where
  "bad_restart_any s tt ≡ (case tcbs s tt of None ⇒ s
      | Some tc ⇒ s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈)"

lemma plant_restart_convicted:
  "¬ lflow G_ex (lab G_ex 11) 0 ∧ ¬ ni_eq G_ex 99 0 s_blk (bad_restart_any s_blk 41)"
proof -
  have "¬ ni_eq G_ex 99 0 s_blk (bad_restart_any s_blk 41)"
  proof
    assume h: "ni_eq G_ex 99 0 s_blk (bad_restart_any s_blk 41)"
    have f: "lflow G_ex (lab G_ex 41) 0" by simp
    from ni_eqD(3)[OF h f] show False
      by (simp add: bad_restart_any_def s_blk_def init_state_def d_ex_def default_tcb_def)
  qed
  then show ?thesis using ex3_client_invisible_to_0 by simp
qed

section ‹Plant 12: a fault that blocks a thread other than the faulting one›

text ‹The real fault blocks the CURRENT thread, which is in the actor's own label.›
definition bad_fault_other :: "kstate ⇒ oid ⇒ fault ⇒ kstate" where
  "bad_fault_other s tt f ≡ (case tcbs s tt of None ⇒ s
      | Some tc ⇒ s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈)"

lemma plant_fault_convicted:
  "let s = (init_state d_ex)⦇ tcbs := (tcbs (init_state d_ex))(41 ↦ default_tcb) ⦈
   in ¬ lflow G_ex (lab G_ex 11) 0 ∧ ¬ ni_eq G_ex 99 0 s (bad_fault_other s 41 (CapFault 0))"
proof -
  let ?s = "(init_state d_ex)⦇ tcbs := (tcbs (init_state d_ex))(41 ↦ default_tcb) ⦈"
  have "¬ ni_eq G_ex 99 0 ?s (bad_fault_other ?s 41 (CapFault 0))"
  proof
    assume h: "ni_eq G_ex 99 0 ?s (bad_fault_other ?s 41 (CapFault 0))"
    have f: "lflow G_ex (lab G_ex 41) 0" by simp
    from ni_eqD(3)[OF h f] show False
      by (simp add: bad_fault_other_def init_state_def d_ex_def default_tcb_def)
  qed
  then show ?thesis using ex3_client_invisible_to_0 by (simp add: Let_def)
qed

section ‹Plant 13: a hardware IRQ delivery that masks an IRQ of another label›

text ‹The real delivery changes only the notification the IRQ is bound to, the threads waiting on it and
  the delivered IRQ's own state.  Here IRQ 5 (label 1) also masks IRQ 7 (label 0).›
definition G_irq :: aag where "G_irq ≡ G_ex⦇ ilab := (λi. if i = 5 then 1 else 0) ⦈"

definition bad_irq_mask_other :: "kstate ⇒ irq ⇒ kstate" where
  "bad_irq_mask_other s i ≡ s⦇ irq_state := (irq_state s)(i := IRQMasked, 7 := IRQMasked) ⦈"

lemma plant_irq_convicted:
  "¬ lflow G_irq (ilab G_irq 5) 0 ∧ ¬ ni_eq G_irq 99 0 (init_state d_ex) (bad_irq_mask_other (init_state d_ex) 5)"
proof -
  have nf: "¬ lflow G_irq 1 0"
  proof
    assume "lflow G_irq 1 0"
    then have "(fe G_irq)^** 1 0" by (simp add: lflow_def)
    moreover have "fe G_irq = fe G_ex" by (intro ext) (simp add: fe_def G_irq_def)
    ultimately have "lflow G_ex 1 0" by (simp add: lflow_def)
    with ex_no_flow_1_0 show False by blast
  qed
  have "¬ ni_eq G_irq 99 0 (init_state d_ex) (bad_irq_mask_other (init_state d_ex) 5)"
  proof
    assume h: "ni_eq G_irq 99 0 (init_state d_ex) (bad_irq_mask_other (init_state d_ex) 5)"
    have f: "lflow G_irq (ilab G_irq 7) 0" by (simp add: G_irq_def)
    from ni_eqD(11)[OF h f] show False by (simp add: bad_irq_mask_other_def init_state_def)
  qed
  then show ?thesis using nf by (simp add: G_irq_def)
qed

section ‹Plant 14: an IRQ binding that does not check the notification exists›

definition bad_irq_bind :: "kstate ⇒ irq ⇒ oid ⇒ kstate" where
  "bad_irq_bind s i n ≡ s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈"

lemma plant_irqlive_convicted:
  "irq_live (init_state d_ex) ∧ ¬ irq_live (bad_irq_bind (init_state d_ex) 5 77)"
proof -
  have "¬ irq_live (bad_irq_bind (init_state d_ex) 5 77)"
    by (simp add: irq_live_def bad_irq_bind_def init_state_def d_ex_def)
  then show ?thesis using boot_irq_live by blast
qed

section ‹Plant 15: a restart that makes the restarted thread Running›

text ‹The real restart makes the thread Ready; `step_inv_sched` (Synthyrion_SchedInv) depends on that.  This step
  sets the state to Running while another thread already runs: two Running threads.›
definition bad_restart_running :: "kstate ⇒ oid ⇒ kstate" where
  "bad_restart_running s tt ≡ (case tcbs s tt of None ⇒ s
      | Some tc ⇒ s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Running, tcb_fault := None ⦈) ⦈)"

definition s_two :: kstate where
  "s_two ≡ (init_state d_ex)⦇ tcbs := (tcbs (init_state d_ex))(41 ↦ default_tcb⦇ tcb_state := Running ⦈,
                                                              42 ↦ default_tcb⦇ tcb_state := BlockedFault ⦈), cur := 41 ⦈"

lemma plant_sched_convicted:
  "inv_sched s_two ∧ ¬ inv_sched (bad_restart_running s_two 42)"
proof -
  have other: "⋀t. t ≠ 41 ⟹ tstate s_two t ≠ Some Running"
    by (auto simp: s_two_def tstate_def init_state_def d_ex_def default_tcb_def split: if_splits)
  have a: "inv_sched s_two"
    unfolding inv_sched_def
  proof (intro allI impI)
    fix t assume h: "tstate s_two t = Some Running"
    show "t = cur s_two"
    proof (rule ccontr)
      assume "t ≠ cur s_two"
      then have "t ≠ 41" by (simp add: s_two_def)
      with other h show False by blast
    qed
  qed
  have b: "¬ inv_sched (bad_restart_running s_two 42)"
  proof
    assume h: "inv_sched (bad_restart_running s_two 42)"
    have r: "tstate (bad_restart_running s_two 42) 42 = Some Running" by (simp add: bad_restart_running_def s_two_def tstate_def)
    have e: "(42::nat) = cur (bad_restart_running s_two 42)" using h r unfolding inv_sched_def by blast
    then show False by (simp add: bad_restart_running_def s_two_def)
  qed
  from a b show ?thesis by blast
qed

end

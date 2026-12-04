(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A5 (completed): wait, priority, restart, fault, IRQ handler and VCPU
   binding, and the top-level integrity theorem for every user operation. *)
theory Synthyrion_IntegrityTop
  imports Synthyrion_IntegrityOps2
begin

section ‹Wait›

lemma integ_wait:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = NotificationCap n bd rt" and w: "Read ∈ rt"
    and op: "wait_op s t n = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  have wt: "Wait ∈ pol G (lab G t) (lab G n)"
    using cap_auth_in[OF R ic, of Wait n] cp w by simp
  have self: "Control ∈ pol G (lab G t) (lab G t)" by (rule ctl_self[OF R])
  from op have g: "tstate s t = Some Running" by (auto simp: wait_op_def split: if_splits)
  from op g obtain nf where nf: "ntfns s n = Some nf" by (auto simp: wait_op_def split: option.splits)
  show ?thesis
  proof (cases "∃b. nf = ActiveNtfn b")
    case True
    then obtain b where ActiveNtfn: "nf = ActiveNtfn b" by blast
    let ?S = "(take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈"
    have s': "s' = ?S" using op g nf ActiveNtfn by (simp add: wait_op_def)
    show ?thesis
    proof (intro conjI)
      show "integrity G (lab G t) s s'"
        unfolding s'
      proof (rule integ_heap_only)
        fix y assume "tcbs s y ≠ tcbs ?S y"
        then have "y = t" by (rule neq_imp_eq) (simp add: take_other)
        then show "tcb_integrity G (lab G t) s ?S y" unfolding tcb_integrity_def using self by simp
      next
        fix y assume "eps s y ≠ eps ?S y" then show "Control ∈ pol G (lab G t) (lab G y) ∨ SyncSend ∈ pol G (lab G t) (lab G y) ∨ Receive ∈ pol G (lab G t) (lab G y)" by simp
      next
        fix y assume "ntfns s y ≠ ntfns ?S y"
        then show "Control ∈ pol G (lab G t) (lab G y) ∨ Signal ∈ pol G (lab G t) (lab G y) ∨ Wait ∈ pol G (lab G t) (lab G y)"
          using wt by (auto simp: fun_upd_def split: if_splits)
      qed simp_all
      show "pas_refined G s'"
        unfolding pas_refined_def s'
      proof (intro conjI)
        show "pol_wf G" by (rule wf)
        show "pas_caps G (caps ?S)" using pc by simp
        show "pas_heap G ?S"
        proof (rule pas_heap_gen[OF ph])
          fix y tc r' assume "tcbs ?S y = Some tc" "tcb_croot tc = Some r'"
          then show "∃tc0. tcbs s y = Some tc0 ∧ tcb_croot tc0 = Some r'" by (rule cr_take_n)
        next
          fix y e' assume "y ∈ set (sendq ?S e')" then show "y ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G y) (lab G e')" by (simp add: sendq_def)
        next
          fix y e' assume "y ∈ set (recvq ?S e')" then show "y ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G y) (lab G e')" by (simp add: recvq_def)
        next
          fix y m assume "y ∈ set (ntfq ?S m)"
          then show "y ∈ set (ntfq s m) ∨ Wait ∈ pol G (lab G y) (lab G m)"
            by (cases "m = n") (auto simp: ntfq_def split: if_splits)
        next
          fix i m assume "irq_ntfn ?S i = Some m" then show "irq_ntfn s i = Some m ∨ Signal ∈ pol G (ilab G i) (lab G m)" by simp
        qed
      qed
    qed
  next
    case False
    let ?S = "(set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈"
    have s': "s' = ?S" using op g nf False by (cases nf) (auto simp: wait_op_def)
    show ?thesis
    proof (intro conjI)
      show "integrity G (lab G t) s s'"
        unfolding s'
      proof (rule integ_heap_only)
        fix y assume "tcbs s y ≠ tcbs ?S y"
        then have "y = t" by (rule neq_imp_eq) (simp add: setst_other)
        then show "tcb_integrity G (lab G t) s ?S y" unfolding tcb_integrity_def using self by simp
      next
        fix y assume "eps s y ≠ eps ?S y" then show "Control ∈ pol G (lab G t) (lab G y) ∨ SyncSend ∈ pol G (lab G t) (lab G y) ∨ Receive ∈ pol G (lab G t) (lab G y)" by simp
      next
        fix y assume "ntfns s y ≠ ntfns ?S y"
        then show "Control ∈ pol G (lab G t) (lab G y) ∨ Signal ∈ pol G (lab G t) (lab G y) ∨ Wait ∈ pol G (lab G t) (lab G y)"
          using wt by (auto simp: fun_upd_def split: if_splits)
      qed simp_all
      show "pas_refined G s'"
        unfolding pas_refined_def s'
      proof (intro conjI)
        show "pol_wf G" by (rule wf)
        show "pas_caps G (caps ?S)" using pc by simp
        show "pas_heap G ?S"
        proof (rule pas_heap_gen[OF ph])
          fix y tc r' assume "tcbs ?S y = Some tc" "tcb_croot tc = Some r'"
          then show "∃tc0. tcbs s y = Some tc0 ∧ tcb_croot tc0 = Some r'" by (rule cr_setst_n)
        next
          fix y e' assume "y ∈ set (sendq ?S e')" then show "y ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G y) (lab G e')" by (simp add: sendq_def)
        next
          fix y e' assume "y ∈ set (recvq ?S e')" then show "y ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G y) (lab G e')" by (simp add: recvq_def)
        next
          fix y m assume "y ∈ set (ntfq ?S m)"
          then show "y ∈ set (ntfq s m) ∨ Wait ∈ pol G (lab G y) (lab G m)"
            using wt by (cases "m = n") (auto simp: ntfq_def split: if_splits)
        next
          fix i m assume "irq_ntfn ?S i = Some m" then show "irq_ntfn s i = Some m ∨ Signal ∈ pol G (ilab G i) (lab G m)" by simp
        qed
      qed
    qed
  qed
qed

section ‹A single TCB record updated in place (priority, restart, fault)›

lemma integ_tcb_update:
  assumes R: "pas_refined G s" and tc: "tcbs s x0 = Some tc"
    and s': "s' = s⦇ tcbs := (tcbs s)(x0 ↦ tc') ⦈" and cr: "tcb_croot tc' = tcb_croot tc"
    and ctl: "Control ∈ pol G (lab G t) (lab G x0)"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  show ?thesis
  proof (intro conjI)
    show "integrity G (lab G t) s s'"
      unfolding s'
    proof (rule integ_heap_only)
      fix y assume "tcbs s y ≠ tcbs (s⦇ tcbs := (tcbs s)(x0 ↦ tc') ⦈) y"
      then have "y = x0" by (auto split: if_splits)
      then show "tcb_integrity G (lab G t) s (s⦇ tcbs := (tcbs s)(x0 ↦ tc') ⦈) y"
        unfolding tcb_integrity_def using ctl by simp
    qed simp_all
    show "pas_refined G s'"
      unfolding pas_refined_def s'
    proof (intro conjI)
      show "pol_wf G" by (rule wf)
      show "pas_caps G (caps (s⦇ tcbs := (tcbs s)(x0 ↦ tc') ⦈))" using pc by simp
      show "pas_heap G (s⦇ tcbs := (tcbs s)(x0 ↦ tc') ⦈)"
      proof (rule pas_heap_gen[OF ph])
        fix y tcx r' assume h: "tcbs (s⦇ tcbs := (tcbs s)(x0 ↦ tc') ⦈) y = Some tcx" "tcb_croot tcx = Some r'"
        show "∃tc0. tcbs s y = Some tc0 ∧ tcb_croot tc0 = Some r'"
        proof (cases "y = x0")
          case True with h cr tc show ?thesis by auto
        next
          case False with h show ?thesis by auto
        qed
      qed (simp_all add: sendq_def recvq_def ntfq_def)
    qed
  qed
qed

lemma integ_setprio:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = ThreadCap tt"
    and op: "set_prio_op s t tt p = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have ctl: "Control ∈ pol G (lab G t) (lab G tt)"
    using cap_auth_in[OF R ic, of Control tt] cp by simp
  from op obtain a tc where tc: "tcbs s tt = Some tc"
    and s': "s' = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_prio := p ⦈) ⦈"
    unfolding set_prio_op_def by (cases "tcbs s t"; cases "tcbs s tt") (auto split: if_splits)
  show ?thesis by (rule integ_tcb_update[OF R tc s' _ ctl]) simp
qed

lemma integ_restart:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = ThreadCap tt"
    and op: "restart_op s tt = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have ctl: "Control ∈ pol G (lab G t) (lab G tt)"
    using cap_auth_in[OF R ic, of Control tt] cp by simp
  from op obtain tc where tc: "tcbs s tt = Some tc"
    and s': "s' = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈"
    unfolding restart_op_def by (cases "tcbs s tt") (auto split: if_splits)
  show ?thesis by (rule integ_tcb_update[OF R tc s' _ ctl]) simp
qed

lemma integ_fault:
  assumes R: "pas_refined G s" and op: "fault_op s t f = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have ctl: "Control ∈ pol G (lab G t) (lab G t)" by (rule ctl_self[OF R])
  from op obtain tc where tc: "tcbs s t = Some tc"
    and s': "s' = s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈"
    unfolding fault_op_def by (cases "tcbs s t") (auto split: if_splits)
  show ?thesis by (rule integ_tcb_update[OF R tc s' _ ctl]) simp
qed

section ‹IRQ handler and VCPU binding›

lemma integ_irq_handler:
  assumes R: "pas_refined G s" and ich: "in_cspace s t hs" and cph: "caps s hs = IrqHandlerCap i"
    and icn: "in_cspace s t ns" and cpn: "caps s ns = NotificationCap n bd rt" and w: "Write ∈ rt"
    and sg2: "Signal ∈ pol G (ilab G i) (lab G n)"
    and op: "irq_set_handler_op s i n = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  have cs: "Control ∈ pol G (lab G t) (lab G (fst hs))" by (rule ctl_slot[OF R ich])
  have ci: "Control ∈ pol G (lab G t) (ilab G i)"
  proof -
    have "pas_cap_ok G (lab G (fst hs)) (caps s hs)" by (rule pas_ok_at[OF R])
    then have "Control ∈ pol G (lab G (fst hs)) (ilab G i)" using cph unfolding pas_cap_ok_def by blast
    then show ?thesis by (rule pol_wfD(4)[OF wf cs])
  qed
  from op have s': "s' = s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈"
    unfolding irq_set_handler_op_def by (auto split: if_splits)
  show ?thesis
  proof (intro conjI)
    show "integrity G (lab G t) s s'"
      unfolding integrity_def s' using ci by (auto simp: fun_upd_def split: if_splits)
    show "pas_refined G s'"
      unfolding pas_refined_def s'
    proof (intro conjI)
      show "pol_wf G" by (rule wf)
      show "pas_caps G (caps (s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈))" using pc by simp
      show "pas_heap G (s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈)"
        using ph sg2 unfolding pas_heap_def by (auto simp: sendq_def recvq_def ntfq_def split: if_splits)
    qed
  qed
qed

lemma integ_vcpu_bind:
  assumes R: "pas_refined G s" and icv: "in_cspace s t vs" and cpv: "caps s vs = VcpuCap v"
    and op: "vcpu_bind_op s v tt = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  have ctl: "Control ∈ pol G (lab G t) (lab G v)"
    using cap_auth_in[OF R icv, of Control v] cpv by simp
  from op obtain vc where s': "s' = s⦇ vcpus := (vcpus s)(v ↦ vc⦇ vcpu_tcb := Some tt ⦈) ⦈"
    unfolding vcpu_bind_op_def by (cases "vcpus s v") (auto split: if_splits)
  show ?thesis
  proof (intro conjI)
    show "integrity G (lab G t) s s'"
      unfolding integrity_def s' using ctl by (auto simp: fun_upd_def split: if_splits)
    show "pas_refined G s'"
      unfolding pas_refined_def s' using wf pc ph
      by (simp add: pas_heap_def sendq_def recvq_def ntfq_def)
  qed
qed

section ‹The top-level A5 theorem›

lemma step_forms:
  "step s t (OpSend sl m) = Some s' ⟹ ∃e bd r. in_cspace s t sl ∧ caps s sl = EndpointCap e bd r ∧ Write ∈ r ∧ send_op s t e bd m = Some s'"
  "step s t (OpRecv sl) = Some s' ⟹ ∃e bd r. in_cspace s t sl ∧ caps s sl = EndpointCap e bd r ∧ Read ∈ r ∧ recv_op s t e = Some s'"
  "step s t (OpSignal sl) = Some s' ⟹ ∃n bd r. in_cspace s t sl ∧ caps s sl = NotificationCap n bd r ∧ Write ∈ r ∧ signal_op s n bd = Some s'"
  "step s t (OpWait sl) = Some s' ⟹ ∃n bd r. in_cspace s t sl ∧ caps s sl = NotificationCap n bd r ∧ Read ∈ r ∧ wait_op s t n = Some s'"
  "step s t (OpSetPrio sl p) = Some s' ⟹ ∃tt. in_cspace s t sl ∧ caps s sl = ThreadCap tt ∧ set_prio_op s t tt p = Some s'"
  "step s t (OpRestart sl) = Some s' ⟹ ∃tt. in_cspace s t sl ∧ caps s sl = ThreadCap tt ∧ restart_op s tt = Some s'"
  "step s t (OpIrqHandler hs i ns) = Some s' ⟹ ∃n bd r. in_cspace s t hs ∧ in_cspace s t ns ∧ caps s hs = IrqHandlerCap i
        ∧ caps s ns = NotificationCap n bd r ∧ Write ∈ r ∧ irq_set_handler_op s i n = Some s'"
  "step s t (OpVcpuBind vs ts) = Some s' ⟹ ∃v tt. in_cspace s t vs ∧ caps s vs = VcpuCap v ∧ vcpu_bind_op s v tt = Some s'"
  "step s t (OpCopy src dst rs b) = Some s' ⟹ in_cspace s t src ∧ in_cspace s t dst ∧ cap_derive_op s src dst rs b = Some s'"
  "step s t (OpMove src dst) = Some s' ⟹ in_cspace s t src ∧ in_cspace s t dst ∧ cap_move_op s src dst = Some s'"
  "step s t (OpDelete sl) = Some s' ⟹ in_cspace s t sl ∧ cap_delete_op s sl = Some s'"
  "step s t (OpRevoke sl) = Some s' ⟹ in_cspace s t sl ∧ cap_revoke_op s sl = Some s'"
  "step s t (OpRetype us dst ty) = Some s' ⟹ in_cspace s t us ∧ in_cspace s t dst ∧ retype_op s us dst ty = Some s'"
  "step s t (OpFault f) = Some s' ⟹ fault_op s t f = Some s'"
  by (auto simp: step_def split: if_splits cap.splits)

theorem step_integrity:
  assumes I: "inv_caps s" and R: "pas_refined G s" and au: "authorised G s t oper"
    and op: "step s t oper = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof (cases oper)
  case (OpCopy src dst rs b)
  with op have h: "in_cspace s t src" "in_cspace s t dst" "cap_derive_op s src dst rs b = Some s'" using step_forms(9) by blast+
  moreover from au OpCopy have "lab G (fst dst) = lab G t" by (simp add: authorised_def)
  ultimately show ?thesis using integ_derive[OF R] by blast
next
  case (OpMove src dst)
  with op have h: "in_cspace s t src" "in_cspace s t dst" "cap_move_op s src dst = Some s'" using step_forms(10) by blast+
  moreover from au OpMove have "lab G (fst dst) = lab G t" by (simp add: authorised_def)
  ultimately show ?thesis using integ_move[OF R] by blast
next
  case (OpDelete sl)
  with op have h: "in_cspace s t sl" "cap_delete_op s sl = Some s'" using step_forms(11) by blast+
  then show ?thesis using integ_delete[OF R] by blast
next
  case (OpRevoke sl)
  with op have h: "in_cspace s t sl" "cap_revoke_op s sl = Some s'" using step_forms(12) by blast+
  then show ?thesis using integ_revoke[OF R] by blast
next
  case (OpRetype us dst ty)
  with op have h: "in_cspace s t us" "in_cspace s t dst" "retype_op s us dst ty = Some s'" using step_forms(13) by blast+
  moreover from au OpRetype have "lab G (fst dst) = lab G t" by (simp add: authorised_def)
  ultimately show ?thesis using integ_retype[OF I R] by blast
next
  case (OpSend sl m)
  with op obtain e bd r where "in_cspace s t sl" "caps s sl = EndpointCap e bd r" "Write ∈ r" "send_op s t e bd m = Some s'"
    using step_forms(1) by blast
  then show ?thesis using integ_send[OF R] by blast
next
  case (OpRecv sl)
  with op obtain e bd r where "in_cspace s t sl" "caps s sl = EndpointCap e bd r" "Read ∈ r" "recv_op s t e = Some s'"
    using step_forms(2) by blast
  then show ?thesis using integ_recv[OF R] by blast
next
  case (OpSignal sl)
  with op obtain n bd r where "in_cspace s t sl" "caps s sl = NotificationCap n bd r" "Write ∈ r" "signal_op s n bd = Some s'"
    using step_forms(3) by blast
  then show ?thesis using integ_signal[OF R] by blast
next
  case (OpWait sl)
  with op obtain n bd r where "in_cspace s t sl" "caps s sl = NotificationCap n bd r" "Read ∈ r" "wait_op s t n = Some s'"
    using step_forms(4) by blast
  then show ?thesis using integ_wait[OF R] by blast
next
  case (OpSetPrio sl p)
  with op obtain tt where "in_cspace s t sl" "caps s sl = ThreadCap tt" "set_prio_op s t tt p = Some s'"
    using step_forms(5) by blast
  then show ?thesis using integ_setprio[OF R] by blast
next
  case (OpRestart sl)
  with op obtain tt where "in_cspace s t sl" "caps s sl = ThreadCap tt" "restart_op s tt = Some s'"
    using step_forms(6) by blast
  then show ?thesis using integ_restart[OF R] by blast
next
  case (OpFault f)
  with op have h: "fault_op s t f = Some s'" using step_forms(14) by blast
  then show ?thesis using integ_fault[OF R] by blast
next
  case (OpIrqHandler hs i ns)
  with op obtain n bd r where "in_cspace s t hs" "in_cspace s t ns" "caps s hs = IrqHandlerCap i"
    "caps s ns = NotificationCap n bd r" "Write ∈ r" "irq_set_handler_op s i n = Some s'"
    using step_forms(7) by blast
  moreover from au OpIrqHandler have "Signal ∈ pol G (ilab G i) (lab G n)"
    using ‹caps s ns = NotificationCap n bd r› by (simp add: authorised_def)
  ultimately show ?thesis using integ_irq_handler[OF R] by blast
next
  case (OpVcpuBind vs ts)
  with op obtain v tt where "in_cspace s t vs" "caps s vs = VcpuCap v" "vcpu_bind_op s v tt = Some s'"
    using step_forms(8) by blast
  then show ?thesis using integ_vcpu_bind[OF R] by blast
qed


text ‹If the policy has no Control between different labels, every operation that runs satisfies the
  destination-label rule: a thread reaches only CNodes of its own label.  (The IRQ-handler clause is
  a property of the policy and is assumed.)›
lemma strict_policy_authorised:
  assumes R: "pas_refined G s" and strict: "∀a b. Control ∈ pol G a b ⟶ a = b"
    and ir: "⋀hs i ns. oper = OpIrqHandler hs i ns ⟹
               ∀n bd r. caps s ns = NotificationCap n bd r ⟶ Signal ∈ pol G (ilab G i) (lab G n)"
    and op: "step s t oper = Some s'"
  shows "authorised G s t oper"
proof (cases oper)
  case (OpCopy src dst rs b)
  with op have "in_cspace s t dst" using step_forms(9) by blast
  then have "Control ∈ pol G (lab G t) (lab G (fst dst))" by (rule ctl_slot[OF R])
  then have "lab G t = lab G (fst dst)" using strict by blast
  then show ?thesis using OpCopy by (simp add: authorised_def)
next
  case (OpMove src dst)
  with op have "in_cspace s t dst" using step_forms(10) by blast
  then have "Control ∈ pol G (lab G t) (lab G (fst dst))" by (rule ctl_slot[OF R])
  then have "lab G t = lab G (fst dst)" using strict by blast
  then show ?thesis using OpMove by (simp add: authorised_def)
next
  case (OpRetype us dst ty)
  with op have "in_cspace s t dst" using step_forms(13) by blast
  then have "Control ∈ pol G (lab G t) (lab G (fst dst))" by (rule ctl_slot[OF R])
  then have "lab G t = lab G (fst dst)" using strict by blast
  then show ?thesis using OpRetype by (simp add: authorised_def)
next
  case (OpIrqHandler hs i ns)
  then show ?thesis using ir by (simp add: authorised_def)
qed (simp_all add: authorised_def)

end

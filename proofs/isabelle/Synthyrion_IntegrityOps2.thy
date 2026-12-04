(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A5 (continued): receive, signal, wait, priority, restart, fault,
   IRQ handler, VCPU bind; then the top-level theorem. *)
theory Synthyrion_IntegrityOps2
  imports Synthyrion_IntegrityOps
begin

lemma integ_tcb_pas:
  \<comment> ‹generic: an operation that touches only TCB records keeps croot and the queues›
  assumes ph: "pas_heap G s" and "eps s' = eps s" "ntfns s' = ntfns s" "irq_ntfn s' = irq_ntfn s"
    and cr: "⋀x tc r. tcbs s' x = Some tc ⟹ tcb_croot tc = Some r ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r"
  shows "pas_heap G s'"
  by (rule pas_heap_gen[OF ph cr]) (simp_all add: sendq_def recvq_def ntfq_def assms)

section ‹Receive›

lemma integ_recv:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = EndpointCap e bd rt" and w: "Read ∈ rt"
    and op: "recv_op s t e = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  have rc: "Receive ∈ pol G (lab G t) (lab G e)"
    using cap_auth_in[OF R ic, of Receive e] cp w by simp
  have self: "Control ∈ pol G (lab G t) (lab G t)" by (rule ctl_self[OF R])
  from op have g: "tstate s t = Some Running" by (auto simp: recv_op_def split: if_splits)
  from op g obtain ep where ep: "eps s e = Some ep" by (auto simp: recv_op_def split: option.splits)
  show ?thesis
  proof (cases "send_head ep")
    case (Some p)
    obtain x xs where p: "p = (x, xs)" by (cases p)
    with Some have hd: "send_head ep = Some (x, xs)" by simp
    from send_headD[OF hd] ep have eq: "eps s e = Some (SendEP (x # xs))" by simp
    from op g ep hd obtain xc where xc: "tcbs s x = Some xc"
      by (auto simp: recv_op_def split: option.splits)
    have s': "s' = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈"
      using op g ep hd xc by (simp add: recv_op_def)
    have sqs: "sendq s e = x # xs" using eq by (simp add: sendq_def)
    have xsend: "SyncSend ∈ pol G (lab G x) (lab G e)" using ph sqs unfolding pas_heap_def by auto
    let ?S = "(set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈"
    show ?thesis
    proof (intro conjI)
      show "integrity G (lab G t) s s'"
        unfolding s'
      proof (rule integ_heap_only)
        fix y assume h: "tcbs s y ≠ tcbs ?S y"
        have i1: "ipc_only s (take_msg s t (tcb_msg xc) (tcb_badge xc)) y" by (rule take_ipc_only)
        have i2: "ipc_only (take_msg s t (tcb_msg xc) (tcb_badge xc)) (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready) y"
          by (rule setst_ipc_only)
        have i3: "ipc_only s (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready) y" by (rule ipc_only_trans[OF i1 i2])
        have io: "ipc_only s ?S y" using i3 by (simp add: ipc_only_def)
        show "tcb_integrity G (lab G t) s ?S y"
        proof (cases "y = t")
          case True then show ?thesis unfolding tcb_integrity_def using self by simp
        next
          case False
          have "y = x"
          proof (rule ccontr)
            assume ne: "y ≠ x"
            have "tcbs ?S y = tcbs s y" using False ne by (simp add: take_other setst_other)
            then show False using h by simp
          qed
          then show ?thesis unfolding tcb_integrity_def using io rc xsend by blast
        qed
      next
        fix y assume "eps s y ≠ eps ?S y"
        then show "Control ∈ pol G (lab G t) (lab G y) ∨ SyncSend ∈ pol G (lab G t) (lab G y) ∨ Receive ∈ pol G (lab G t) (lab G y)"
          using rc by (auto simp: fun_upd_def split: if_splits)
      qed simp_all
      show "pas_refined G s'"
        unfolding pas_refined_def s'
      proof (intro conjI)
        show "pol_wf G" by (rule wf)
        show "pas_caps G (caps ?S)" using pc by simp
        show "pas_heap G ?S"
        proof (rule pas_heap_gen[OF ph])
          fix y tc r' assume "tcbs ?S y = Some tc" "tcb_croot tc = Some r'"
          then show "∃tc0. tcbs s y = Some tc0 ∧ tcb_croot tc0 = Some r'"
            by (rule cr_setst_take_e)
        next
          fix y e' assume y: "y ∈ set (sendq ?S e')"
          have "⋀z. z ∈ set xs ⟹ z ∈ set (sendq s e)" using sqs by simp
          with y show "y ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G y) (lab G e')"
            by (cases "e' = e") (auto simp: sendq_def mk_send_def split: if_splits)
        next
          fix y e' assume "y ∈ set (recvq ?S e')"
          then show "y ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G y) (lab G e')"
            by (cases "e' = e") (auto simp: recvq_def mk_send_def split: if_splits)
        next
          fix y n assume "y ∈ set (ntfq ?S n)"
          then show "y ∈ set (ntfq s n) ∨ Wait ∈ pol G (lab G y) (lab G n)" by (simp add: ntfq_def)
        next
          fix i n assume "irq_ntfn ?S i = Some n"
          then show "irq_ntfn s i = Some n ∨ Signal ∈ pol G (ilab G i) (lab G n)" by simp
        qed
      qed
    qed
  next
    case None
    let ?S = "(set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈"
    have s': "s' = ?S" using op g ep None by (simp add: recv_op_def)
    show ?thesis
    proof (intro conjI)
      show "integrity G (lab G t) s s'"
        unfolding s'
      proof (rule integ_heap_only)
        fix y assume "tcbs s y ≠ tcbs ?S y"
        then have "y = t" by (rule neq_imp_eq) (simp add: setst_other)
        then show "tcb_integrity G (lab G t) s ?S y" unfolding tcb_integrity_def using self by simp
      next
        fix y assume "eps s y ≠ eps ?S y"
        then show "Control ∈ pol G (lab G t) (lab G y) ∨ SyncSend ∈ pol G (lab G t) (lab G y) ∨ Receive ∈ pol G (lab G t) (lab G y)"
          using rc by (auto simp: fun_upd_def split: if_splits)
      qed simp_all
      show "pas_refined G s'"
        unfolding pas_refined_def s'
      proof (intro conjI)
        show "pol_wf G" by (rule wf)
        show "pas_caps G (caps ?S)" using pc by simp
        show "pas_heap G ?S"
        proof (rule pas_heap_gen[OF ph])
          fix y tc r' assume "tcbs ?S y = Some tc" "tcb_croot tc = Some r'"
          then show "∃tc0. tcbs s y = Some tc0 ∧ tcb_croot tc0 = Some r'"
            by (rule cr_setst_e)
        next
          fix y e' assume "y ∈ set (sendq ?S e')"
          then show "y ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G y) (lab G e')"
            by (cases "e' = e") (auto simp: sendq_def split: if_splits)
        next
          fix y e' assume "y ∈ set (recvq ?S e')"
          then show "y ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G y) (lab G e')"
            using rc by (cases "e' = e") (auto simp: recvq_def split: if_splits)
        next
          fix y n assume "y ∈ set (ntfq ?S n)"
          then show "y ∈ set (ntfq s n) ∨ Wait ∈ pol G (lab G y) (lab G n)" by (simp add: ntfq_def)
        next
          fix i n assume "irq_ntfn ?S i = Some n"
          then show "irq_ntfn s i = Some n ∨ Signal ∈ pol G (ilab G i) (lab G n)" by simp
        qed
      qed
    qed
  qed
qed

section ‹Signal›

lemma integ_signal:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = NotificationCap n bd rt" and w: "Write ∈ rt"
    and op: "signal_op s n bd' = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  have sg: "Signal ∈ pol G (lab G t) (lab G n)"
    using cap_auth_in[OF R ic, of Signal n] cp w by simp
  from op obtain nf where nf: "ntfns s n = Some nf" by (auto simp: signal_op_def split: option.splits)
  show ?thesis
  proof (cases "wait_head nf")
    case (Some p)
    obtain w' ws where p: "p = (w', ws)" by (cases p)
    with Some have hd: "wait_head nf = Some (w', ws)" by simp
    from wait_headD[OF hd] nf have eq: "ntfns s n = Some (WaitNtfn (w' # ws))" by simp
    let ?S = "(wake s w' 0 bd')⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈"
    have s': "s' = ?S" using op nf hd by (simp add: signal_op_def)
    have nqs: "ntfq s n = w' # ws" using eq by (simp add: ntfq_def)
    have wwait: "Wait ∈ pol G (lab G w') (lab G n)" using ph nqs unfolding pas_heap_def by auto
    show ?thesis
    proof (intro conjI)
      show "integrity G (lab G t) s s'"
        unfolding s'
      proof (rule integ_heap_only)
        fix y assume "tcbs s y ≠ tcbs ?S y"
        then have yw: "y = w'" by (rule neq_imp_eq) (simp add: wake_other)
        have "ipc_only s ?S y" using wake_ipc_only[of s w' 0 bd' y] by (simp add: ipc_only_def)
        then show "tcb_integrity G (lab G t) s ?S y" unfolding tcb_integrity_def using sg wwait yw by blast
      next
        fix y assume "ntfns s y ≠ ntfns ?S y"
        then show "Control ∈ pol G (lab G t) (lab G y) ∨ Signal ∈ pol G (lab G t) (lab G y) ∨ Wait ∈ pol G (lab G t) (lab G y)"
          using sg by (auto simp: fun_upd_def split: if_splits)
      qed simp_all
      show "pas_refined G s'"
        unfolding pas_refined_def s'
      proof (intro conjI)
        show "pol_wf G" by (rule wf)
        show "pas_caps G (caps ?S)" using pc by simp
        show "pas_heap G ?S"
        proof (rule pas_heap_gen[OF ph])
          fix y tc r' assume "tcbs ?S y = Some tc" "tcb_croot tc = Some r'"
          then show "∃tc0. tcbs s y = Some tc0 ∧ tcb_croot tc0 = Some r'" by (rule cr_wake_n)
        next
          fix y e' assume "y ∈ set (sendq ?S e')" then show "y ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G y) (lab G e')" by (simp add: sendq_def)
        next
          fix y e' assume "y ∈ set (recvq ?S e')" then show "y ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G y) (lab G e')" by (simp add: recvq_def)
        next
          fix y m assume y: "y ∈ set (ntfq ?S m)"
          have "⋀z. z ∈ set ws ⟹ z ∈ set (ntfq s n)" using nqs by simp
          with y show "y ∈ set (ntfq s m) ∨ Wait ∈ pol G (lab G y) (lab G m)"
            by (cases "m = n") (auto simp: ntfq_def mk_wait_def split: if_splits)
        next
          fix i m assume "irq_ntfn ?S i = Some m" then show "irq_ntfn s i = Some m ∨ Signal ∈ pol G (ilab G i) (lab G m)" by simp
        qed
      qed
    qed
  next
    case None
    define nf' where "nf' = (case nf of ActiveNtfn b ⇒ ActiveNtfn (max b bd') | _ ⇒ ActiveNtfn bd')"
    have nf'e: "s' = s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈"
      using op nf None by (cases nf) (auto simp: signal_op_def nf'_def)
    have nf': "s' = s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈" by (rule nf'e)
    have nf'_not_wait: "(case nf' of WaitNtfn q ⇒ q | _ ⇒ []) = []" unfolding nf'_def by (cases nf) auto
    show ?thesis
    proof (intro conjI)
      show "integrity G (lab G t) s s'"
        unfolding nf'
      proof (rule integ_heap_only)
        fix y assume "tcbs s y ≠ tcbs (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) y" then show "tcb_integrity G (lab G t) s (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) y" by simp
      next
        fix y assume "eps s y ≠ eps (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) y" then show "Control ∈ pol G (lab G t) (lab G y) ∨ SyncSend ∈ pol G (lab G t) (lab G y) ∨ Receive ∈ pol G (lab G t) (lab G y)" by simp
      next
        fix y assume "ntfns s y ≠ ntfns (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) y"
        then show "Control ∈ pol G (lab G t) (lab G y) ∨ Signal ∈ pol G (lab G t) (lab G y) ∨ Wait ∈ pol G (lab G t) (lab G y)"
          using sg by (auto simp: fun_upd_def split: if_splits)
      qed simp_all
      show "pas_refined G s'"
        unfolding pas_refined_def nf'
      proof (intro conjI)
        show "pol_wf G" by (rule wf)
        show "pas_caps G (caps (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈))" using pc by simp
        show "pas_heap G (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈)"
        proof (rule pas_heap_gen[OF ph])
          fix y tc r' assume "tcbs (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) y = Some tc" "tcb_croot tc = Some r'"
          then show "∃tc0. tcbs s y = Some tc0 ∧ tcb_croot tc0 = Some r'" by auto
        next
          fix y e' assume "y ∈ set (sendq (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) e')" then show "y ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G y) (lab G e')" by (simp add: sendq_def)
        next
          fix y e' assume "y ∈ set (recvq (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) e')" then show "y ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G y) (lab G e')" by (simp add: recvq_def)
        next
          fix y m assume y: "y ∈ set (ntfq (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) m)"
          then show "y ∈ set (ntfq s m) ∨ Wait ∈ pol G (lab G y) (lab G m)"
            using nf'_not_wait by (cases "m = n") (auto simp: ntfq_def split: if_splits)
        next
          fix i m assume "irq_ntfn (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) i = Some m" then show "irq_ntfn s i = Some m ∨ Signal ∈ pol G (ilab G i) (lab G m)" by simp
        qed
      qed
    qed
  qed
qed

end

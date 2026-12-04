(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A5 (continued): the IPC operations, priorities, restart, faults, IRQ
   handler binding, VCPU binding, and the top-level integrity theorem over `step`. *)
theory Synthyrion_IntegrityOps
  imports Synthyrion_IntegrityIpc
begin

lemma pas_heap_gen:
  assumes ph: "pas_heap G s"
    and cr: "⋀x tc r. tcbs s' x = Some tc ⟹ tcb_croot tc = Some r ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r"
    and sq: "⋀x e. x ∈ set (sendq s' e) ⟹ x ∈ set (sendq s e) ∨ SyncSend ∈ pol G (lab G x) (lab G e)"
    and rq: "⋀x e. x ∈ set (recvq s' e) ⟹ x ∈ set (recvq s e) ∨ Receive ∈ pol G (lab G x) (lab G e)"
    and nq: "⋀x e. x ∈ set (ntfq s' e) ⟹ x ∈ set (ntfq s e) ∨ Wait ∈ pol G (lab G x) (lab G e)"
    and iq: "⋀i n. irq_ntfn s' i = Some n ⟹ irq_ntfn s i = Some n ∨ Signal ∈ pol G (ilab G i) (lab G n)"
  shows "pas_heap G s'"
proof -
  have p1: "⋀t tc r. tcbs s t = Some tc ⟹ tcb_croot tc = Some r ⟹ lab G r = lab G t"
    using ph unfolding pas_heap_def by blast
  have p2: "⋀x e. x ∈ set (sendq s e) ⟹ SyncSend ∈ pol G (lab G x) (lab G e)"
    using ph unfolding pas_heap_def by blast
  have p3: "⋀x e. x ∈ set (recvq s e) ⟹ Receive ∈ pol G (lab G x) (lab G e)"
    using ph unfolding pas_heap_def by blast
  have p4: "⋀x e. x ∈ set (ntfq s e) ⟹ Wait ∈ pol G (lab G x) (lab G e)"
    using ph unfolding pas_heap_def by blast
  have p5: "⋀i n. irq_ntfn s i = Some n ⟹ Signal ∈ pol G (ilab G i) (lab G n)"
    using ph unfolding pas_heap_def by blast
  show ?thesis unfolding pas_heap_def
  proof (intro conjI allI impI)
    fix t tc r assume a: "tcbs s' t = Some tc" and b: "tcb_croot tc = Some r"
    from cr[OF a b] obtain tc0 where "tcbs s t = Some tc0" "tcb_croot tc0 = Some r" by blast
    then show "lab G r = lab G t" by (rule p1)
  next
    fix x e assume "x ∈ set (sendq s' e)"
    from sq[OF this] show "SyncSend ∈ pol G (lab G x) (lab G e)" using p2 by blast
  next
    fix x e assume "x ∈ set (recvq s' e)"
    from rq[OF this] show "Receive ∈ pol G (lab G x) (lab G e)" using p3 by blast
  next
    fix x e assume "x ∈ set (ntfq s' e)"
    from nq[OF this] show "Wait ∈ pol G (lab G x) (lab G e)" using p4 by blast
  next
    fix i n assume "irq_ntfn s' i = Some n"
    from iq[OF this] show "Signal ∈ pol G (ilab G i) (lab G n)" using p5 by blast
  qed
qed

lemma ctl_self: "pas_refined G s ⟹ Control ∈ pol G (lab G t) (lab G t)"
  using pas_refinedD pol_wfD(1) by blast

text ‹Integrity for an operation that leaves caps, cdt, CNodes, VCPUs, IRQ state and the
  scheduler state alone, given what it does to TCBs, endpoints and notifications.›
lemma integ_heap_only:
  assumes "caps s' = caps s" "cdt s' = cdt s" "cnodes s' = cnodes s" "vcpus s' = vcpus s"
    and "irq_ntfn s' = irq_ntfn s" "irq_state s' = irq_state s" "cur s' = cur s" "cur_dom s' = cur_dom s"
    and "dom_sched s' = dom_sched s" "dom_idx s' = dom_idx s" "dom_left s' = dom_left s"
    and tc: "⋀x. tcbs s x ≠ tcbs s' x ⟹ tcb_integrity G l s s' x"
    and ep: "⋀x. eps s x ≠ eps s' x ⟹ Control ∈ pol G l (lab G x) ∨ SyncSend ∈ pol G l (lab G x) ∨ Receive ∈ pol G l (lab G x)"
    and nt: "⋀x. ntfns s x ≠ ntfns s' x ⟹ Control ∈ pol G l (lab G x) ∨ Signal ∈ pol G l (lab G x) ∨ Wait ∈ pol G l (lab G x)"
  shows "integrity G l s s'"
  unfolding integrity_def using assms(1-11) tc ep nt by simp

section ‹Send›

lemma integ_send:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = EndpointCap e bd rt" and w: "Write ∈ rt"
    and op: "send_op s t e bd' msg = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  have ss: "SyncSend ∈ pol G (lab G t) (lab G e)"
    using cap_auth_in[OF R ic, of SyncSend e] cp w by simp
  have self: "Control ∈ pol G (lab G t) (lab G t)" by (rule ctl_self[OF R])
  from op have g: "tstate s t = Some Running" by (auto simp: send_op_def split: if_splits)
  from op g obtain ep where ep: "eps s e = Some ep" by (auto simp: send_op_def split: option.splits)
  show ?thesis
  proof (cases "recv_head ep")
    case (Some p)
    obtain r rs where p: "p = (r, rs)" by (cases p)
    with Some have hd: "recv_head ep = Some (r, rs)" by simp
    from recv_headD[OF hd] ep have eq: "eps s e = Some (RecvEP (r # rs))" by simp
    have s': "s' = (wake s r msg bd')⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈"
      using op g ep hd by (simp add: send_op_def)
    have rqs: "recvq s e = r # rs" using eq by (simp add: recvq_def)
    have rrecv: "Receive ∈ pol G (lab G r) (lab G e)" using ph rqs unfolding pas_heap_def by auto
    show ?thesis
    proof (intro conjI)
      show "integrity G (lab G t) s s'"
        unfolding s'
      proof (rule integ_heap_only)
        fix x assume "tcbs s x ≠ tcbs (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈) x"
        then have xr: "x = r" by (rule neq_imp_eq) (simp add: wake_other)
        have "ipc_only s (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈) x"
          using wake_ipc_only[of s r msg bd' x] by (simp add: ipc_only_def)
        then show "tcb_integrity G (lab G t) s (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈) x"
          unfolding tcb_integrity_def using ss rrecv xr by blast
      next
        fix x assume "eps s x ≠ eps (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈) x"
        then show "Control ∈ pol G (lab G t) (lab G x) ∨ SyncSend ∈ pol G (lab G t) (lab G x) ∨ Receive ∈ pol G (lab G t) (lab G x)"
          using ss by (auto simp: fun_upd_def split: if_splits)
      qed simp_all
      show "pas_refined G s'"
        unfolding pas_refined_def s'
      proof (intro conjI)
        show "pol_wf G" by (rule wf)
        show "pas_caps G (caps (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈))" using pc by simp
        show "pas_heap G (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈)"
        proof (rule pas_heap_gen[OF ph])
          fix x tc r' assume "tcbs (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈) x = Some tc" "tcb_croot tc = Some r'"
          then show "∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r'"
            by (rule cr_wake_e)
        next
          fix x e' assume "x ∈ set (sendq (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈) e')"
          then show "x ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G x) (lab G e')"
            by (cases "e' = e") (auto simp: sendq_def mk_recv_def split: if_splits)
        next
          fix x e' assume x: "x ∈ set (recvq (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈) e')"
          have "⋀x. x ∈ set rs ⟹ x ∈ set (recvq s e)" using rqs by simp
          with x show "x ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G x) (lab G e')"
            by (cases "e' = e") (auto simp: recvq_def mk_recv_def split: if_splits)
        next
          fix x n assume "x ∈ set (ntfq (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈) n)"
          then show "x ∈ set (ntfq s n) ∨ Wait ∈ pol G (lab G x) (lab G n)" by (simp add: ntfq_def)
        next
          fix i n assume "irq_ntfn (wake s r msg bd'⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈) i = Some n"
          then show "irq_ntfn s i = Some n ∨ Signal ∈ pol G (ilab G i) (lab G n)" by simp
        qed
      qed
    qed
  next
    case None
    have s': "s' = (block s t (BlockedSend e) msg bd')⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈"
      using op g ep None by (simp add: send_op_def)
    show ?thesis
    proof (intro conjI)
      show "integrity G (lab G t) s s'"
        unfolding s'
      proof (rule integ_heap_only)
        fix x assume "tcbs s x ≠ tcbs (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈) x"
        then have "x = t" by (rule neq_imp_eq) (simp add: block_other)
        then show "tcb_integrity G (lab G t) s (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈) x"
          unfolding tcb_integrity_def using self by simp
      next
        fix x assume "eps s x ≠ eps (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈) x"
        then show "Control ∈ pol G (lab G t) (lab G x) ∨ SyncSend ∈ pol G (lab G t) (lab G x) ∨ Receive ∈ pol G (lab G t) (lab G x)"
          using ss by (auto simp: fun_upd_def split: if_splits)
      qed simp_all
      show "pas_refined G s'"
        unfolding pas_refined_def s'
      proof (intro conjI)
        show "pol_wf G" by (rule wf)
        show "pas_caps G (caps (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈))" using pc by simp
        show "pas_heap G (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈)"
        proof (rule pas_heap_gen[OF ph])
          fix x tc r' assume "tcbs (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈) x = Some tc" "tcb_croot tc = Some r'"
          then show "∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r'"
            by (rule cr_block_e)
        next
          fix x e' assume "x ∈ set (sendq (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈) e')"
          then show "x ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G x) (lab G e')"
            using ss by (cases "e' = e") (auto simp: sendq_def split: if_splits)
        next
          fix x e' assume "x ∈ set (recvq (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈) e')"
          then show "x ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G x) (lab G e')"
            by (cases "e' = e") (auto simp: recvq_def split: if_splits)
        next
          fix x n assume "x ∈ set (ntfq (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈) n)"
          then show "x ∈ set (ntfq s n) ∨ Wait ∈ pol G (lab G x) (lab G n)" by (simp add: ntfq_def)
        next
          fix i n assume "irq_ntfn (block s t (BlockedSend e) msg bd'⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈) i = Some n"
          then show "irq_ntfn s i = Some n ∨ Signal ∈ pol G (ilab G i) (lab G n)" by simp
        qed
      qed
    qed
  qed
qed

end

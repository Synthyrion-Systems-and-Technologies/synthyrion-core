(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: every user operation preserves inv_caps; with A5 this gives the chain
   theorem (A5 over whole executions), and with A7 (Synthyrion_Init) the boot state is the start. *)
theory Synthyrion_Chain
  imports Synthyrion_InitExample
begin

text ‹Operations that do not touch capabilities or CNodes and keep every object in the heaps
  keep the capability invariant.›
definition same_shape :: "kstate ⇒ kstate ⇒ bool" where
  "same_shape s s' ≡ caps s' = caps s ∧ cdt s' = cdt s ∧ cnodes s' = cnodes s
     ∧ (∀x. (tcbs s' x = None) = (tcbs s x = None))
     ∧ (∀x. (eps s' x = None) = (eps s x = None))
     ∧ (∀x. (ntfns s' x = None) = (ntfns s x = None))
     ∧ (∀x. (vcpus s' x = None) = (vcpus s x = None))"

lemma inv_caps_shape:
  assumes inv: "inv_caps s" and sh: "same_shape s s'"
  shows "inv_caps s'"
proof -
  from sh have c: "caps s' = caps s" and d: "cdt s' = cdt s" and n: "cnodes s' = cnodes s"
    and t: "⋀x. (tcbs s' x = None) = (tcbs s x = None)"
    and e: "⋀x. (eps s' x = None) = (eps s x = None)"
    and f: "⋀x. (ntfns s' x = None) = (ntfns s x = None)"
    and v: "⋀x. (vcpus s' x = None) = (vcpus s x = None)"
    unfolding same_shape_def by blast+
  have ob: "obj_exists s' = obj_exists s"
    by (rule ext) (simp add: obj_exists_def n t e f v)
  have vs: "valid_slot s' = valid_slot s" by (rule ext) (simp add: valid_slot_def n)
  have cv: "⋀c. cap_valid s' c = cap_valid s c" by (case_tac c) (simp_all add: t e f v n)
  show ?thesis
    using inv unfolding inv_caps_def by (simp add: c d ob vs cv)
qed

lemma same_shape_wake: "same_shape s (wake s r m b)"
  by (cases "tcbs s r") (auto simp: same_shape_def wake_def)
lemma same_shape_block: "same_shape s (block s r st m b)"
  by (cases "tcbs s r") (auto simp: same_shape_def block_def)
lemma same_shape_take: "same_shape s (take_msg s r m b)"
  by (cases "tcbs s r") (auto simp: same_shape_def take_msg_def)
lemma same_shape_setst: "same_shape s (set_state s r st)"
  by (cases "tcbs s r") (auto simp: same_shape_def set_state_def)

lemma same_shape_trans: "same_shape s s1 ⟹ same_shape s1 s2 ⟹ same_shape s s2"
  unfolding same_shape_def by auto

lemma same_shape_eps:
  "same_shape s s0 ⟹ eps s0 e ≠ None ⟹ same_shape s (s0⦇ eps := (eps s0)(e ↦ X) ⦈)"
  unfolding same_shape_def by (auto split: if_splits)
lemma same_shape_ntfns:
  "same_shape s s0 ⟹ ntfns s0 n ≠ None ⟹ same_shape s (s0⦇ ntfns := (ntfns s0)(n ↦ X) ⦈)"
  unfolding same_shape_def by (auto split: if_splits)

lemma send_shape:
  assumes op: "send_op s t e bd m = Some s'" shows "same_shape s s'"
proof -
  from op obtain ep where ep: "eps s e = Some ep" by (auto simp: send_op_def split: if_splits option.splits)
  show ?thesis
  proof (cases "recv_head ep")
    case (Some p)
    obtain r rs where p: "p = (r, rs)" by (cases p)
    have s': "s' = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈"
      using op ep Some p by (simp add: send_op_def split: if_splits)
    show ?thesis unfolding s' using same_shape_eps[OF same_shape_wake] ep by simp
  next
    case None
    have s': "s' = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈"
      using op ep None by (simp add: send_op_def split: if_splits)
    show ?thesis unfolding s' using same_shape_eps[OF same_shape_block] ep by simp
  qed
qed

lemma recv_shape:
  assumes op: "recv_op s t e = Some s'" shows "same_shape s s'"
proof -
  from op obtain ep where ep: "eps s e = Some ep" by (auto simp: recv_op_def split: if_splits option.splits)
  show ?thesis
  proof (cases "send_head ep")
    case (Some p)
    obtain x xs where p: "p = (x, xs)" by (cases p)
    from op ep Some p obtain xc where xc: "tcbs s x = Some xc" by (auto simp: recv_op_def split: if_splits option.splits)
    have s': "s' = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈"
      using op ep Some p xc by (simp add: recv_op_def split: if_splits)
    have sh: "same_shape s (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready)"
      by (rule same_shape_trans[OF same_shape_take same_shape_setst])
    show ?thesis unfolding s' using same_shape_eps[OF sh] ep by simp
  next
    case None
    have s': "s' = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈"
      using op ep None by (simp add: recv_op_def split: if_splits)
    show ?thesis unfolding s' using same_shape_eps[OF same_shape_setst] ep by simp
  qed
qed

lemma signal_shape:
  assumes op: "signal_op s n bd = Some s'" shows "same_shape s s'"
proof -
  from op obtain nf where nf: "ntfns s n = Some nf" by (auto simp: signal_op_def split: option.splits)
  show ?thesis
  proof (cases "wait_head nf")
    case (Some p)
    obtain w ws where p: "p = (w, ws)" by (cases p)
    have s': "s' = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈"
      using op nf Some p by (simp add: signal_op_def)
    show ?thesis unfolding s' using same_shape_ntfns[OF same_shape_wake] nf by simp
  next
    case None
    obtain nf' where "s' = s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈"
      using op nf None by (cases nf) (auto simp: signal_op_def)
    then show ?thesis using nf by (simp add: same_shape_def split: if_splits)
  qed
qed

lemma wait_shape:
  assumes op: "wait_op s t n = Some s'" shows "same_shape s s'"
proof -
  from op obtain nf where nf: "ntfns s n = Some nf" by (auto simp: wait_op_def split: if_splits option.splits)
  show ?thesis
  proof (cases "∃b. nf = ActiveNtfn b")
    case True
    then obtain b where "nf = ActiveNtfn b" by blast
    with op nf have s': "s' = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈"
      by (simp add: wait_op_def split: if_splits)
    show ?thesis unfolding s' using same_shape_ntfns[OF same_shape_take] nf by simp
  next
    case False
    with op nf have s': "s' = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈"
      by (cases nf) (auto simp: wait_op_def split: if_splits)
    show ?thesis unfolding s' using same_shape_ntfns[OF same_shape_setst] nf by simp
  qed
qed

lemma tcb_update_shape:
  "tcbs s x0 = Some tc ⟹ same_shape s (s⦇ tcbs := (tcbs s)(x0 ↦ tc') ⦈)"
  unfolding same_shape_def by (auto split: if_splits)

lemma prio_shape: "set_prio_op s t tt p = Some s' ⟹ same_shape s s'"
  unfolding set_prio_op_def by (cases "tcbs s t"; cases "tcbs s tt") (auto simp: tcb_update_shape split: if_splits)
lemma restart_shape: "restart_op s tt = Some s' ⟹ same_shape s s'"
  unfolding restart_op_def by (cases "tcbs s tt") (auto simp: tcb_update_shape split: if_splits)
lemma fault_shape: "fault_op s t f = Some s' ⟹ same_shape s s'"
  unfolding fault_op_def by (cases "tcbs s t") (auto simp: tcb_update_shape split: if_splits)
lemma irq_shape: "irq_set_handler_op s i n = Some s' ⟹ same_shape s s'"
  unfolding irq_set_handler_op_def same_shape_def by (auto split: if_splits)
lemma vcpu_shape: "vcpu_bind_op s v tt = Some s' ⟹ same_shape s s'"
  unfolding vcpu_bind_op_def same_shape_def by (cases "vcpus s v") (auto split: if_splits)

section ‹Every user operation preserves inv_caps›

theorem step_inv_caps:
  assumes I: "inv_caps s" and op: "step s t oper = Some s'"
  shows "inv_caps s'"
proof (cases oper)
  case (OpCopy src dst rs b)
  with op have "cap_derive_op s src dst rs b = Some s'" using step_forms(9) by blast
  then show ?thesis by (rule cap_derive_op_inv[OF I])
next
  case (OpMove src dst)
  with op have "cap_move_op s src dst = Some s'" using step_forms(10) by blast
  then show ?thesis by (rule cap_move_op_inv[OF I])
next
  case (OpDelete sl)
  with op have "cap_delete_op s sl = Some s'" using step_forms(11) by blast
  then show ?thesis by (rule cap_delete_op_inv[OF I])
next
  case (OpRevoke sl)
  with op have "cap_revoke_op s sl = Some s'" using step_forms(12) by blast
  then show ?thesis by (rule cap_revoke_op_inv[OF I])
next
  case (OpRetype us dst ty)
  with op have "retype_op s us dst ty = Some s'" using step_forms(13) by blast
  then show ?thesis by (rule retype_op_inv[OF I])
next
  case (OpSend sl m)
  with op obtain e bd r where "send_op s t e bd m = Some s'" using step_forms(1) by blast
  then show ?thesis by (rule inv_caps_shape[OF I send_shape])
next
  case (OpRecv sl)
  with op obtain e bd r where "recv_op s t e = Some s'" using step_forms(2) by blast
  then show ?thesis by (rule inv_caps_shape[OF I recv_shape])
next
  case (OpSignal sl)
  with op obtain n bd r where "signal_op s n bd = Some s'" using step_forms(3) by blast
  then show ?thesis by (rule inv_caps_shape[OF I signal_shape])
next
  case (OpWait sl)
  with op obtain n bd r where "wait_op s t n = Some s'" using step_forms(4) by blast
  then show ?thesis by (rule inv_caps_shape[OF I wait_shape])
next
  case (OpSetPrio sl p)
  with op obtain tt where "set_prio_op s t tt p = Some s'" using step_forms(5) by blast
  then show ?thesis by (rule inv_caps_shape[OF I prio_shape])
next
  case (OpRestart sl)
  with op obtain tt where "restart_op s tt = Some s'" using step_forms(6) by blast
  then show ?thesis by (rule inv_caps_shape[OF I restart_shape])
next
  case (OpFault f)
  with op have "fault_op s t f = Some s'" using step_forms(14) by blast
  then show ?thesis by (rule inv_caps_shape[OF I fault_shape])
next
  case (OpIrqHandler hs i ns)
  with op obtain n bd r where "irq_set_handler_op s i n = Some s'" using step_forms(7) by blast
  then show ?thesis by (rule inv_caps_shape[OF I irq_shape])
next
  case (OpVcpuBind vs ts)
  with op obtain v tt where "vcpu_bind_op s v tt = Some s'" using step_forms(8) by blast
  then show ?thesis by (rule inv_caps_shape[OF I vcpu_shape])
qed

section ‹A5 over whole executions, started from a policy-conforming boot description›

theorem executions_keep_integrity_invariants:
  assumes I: "inv_caps s0" and R: "pas_refined G s0" and r: "reachable G s0 s"
  shows "inv_caps s ∧ pas_refined G s"
  using r
proof induction
  case r_init then show ?case using I R by blast
next
  case (r_step s t oper s')
  from r_step.IH have i: "inv_caps s" and p: "pas_refined G s" by blast+
  from step_inv_caps[OF i r_step.hyps(3)] step_integrity[OF i p r_step.hyps(2) r_step.hyps(3)] show ?case by blast
qed

theorem boot_executions_safe:
  assumes wf: "cd_wf d" and ok: "cd_ok G d" and r: "reachable G (init_state d) s"
  shows "inv_caps s ∧ pas_refined G s"
  by (rule executions_keep_integrity_invariants[OF init_inv_caps[OF wf] init_pas_refined[OF ok] r])

end

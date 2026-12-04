(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: the IPC queue invariant is preserved by every user operation and by the
   scheduler (the remaining operations; send, receive, signal, wait are in Synthyrion_IpcInv2). *)
theory Synthyrion_IpcInv3
  imports Synthyrion_IpcInv2
begin

lemma tstate_cur_upd [simp]: "tstate (s⦇ cur := c ⦈) = tstate s" by (rule ext) (simp add: tstate_def)

lemma inv_ipc_via:
  assumes A: "inv_abs (tstate s1) (sendq s) (recvq s) (ntfq s)" and e: "eps s1 = eps s" "ntfns s1 = ntfns s"
  shows "inv_ipc s1"
proof -
  have q1: "sendq s1 = sendq s" by (rule sendq_cong[OF e(1)])
  have q2: "recvq s1 = recvq s" by (rule recvq_cong[OF e(1)])
  have q3: "ntfq s1 = ntfq s" by (rule ntfq_cong[OF e(2)])
  show ?thesis unfolding inv_ipc_def by (simp only: q1 q2 q3 A)
qed

lemma inv_ipc_cong:
  assumes ts: "tstate s1 = tstate s" and e: "eps s1 = eps s" "ntfns s1 = ntfns s"
  shows "inv_ipc s1 = inv_ipc s"
proof
  assume "inv_ipc s1"
  then have "inv_abs (tstate s1) (sendq s1) (recvq s1) (ntfq s1)" unfolding inv_ipc_def .
  then show "inv_ipc s" unfolding inv_ipc_def
    using ts sendq_cong[OF e(1)] recvq_cong[OF e(1)] ntfq_cong[OF e(2)] by simp
next
  assume "inv_ipc s"
  then have "inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)" unfolding inv_ipc_def .
  then have h: "inv_abs (tstate s1) (sendq s) (recvq s) (ntfq s)" using ts by simp
  show "inv_ipc s1" by (rule inv_ipc_via[OF h e])
qed

section ‹Operations that do not change thread states or queues›

lemma cap_ops_frame:
  "cap_derive_op s src dst rs b = Some s1 ⟹ tcbs s1 = tcbs s ∧ eps s1 = eps s ∧ ntfns s1 = ntfns s"
  "cap_move_op s src dst = Some s1 ⟹ tcbs s1 = tcbs s ∧ eps s1 = eps s ∧ ntfns s1 = ntfns s"
  "cap_delete_op s sl = Some s1 ⟹ tcbs s1 = tcbs s ∧ eps s1 = eps s ∧ ntfns s1 = ntfns s"
  "cap_revoke_op s sl = Some s1 ⟹ tcbs s1 = tcbs s ∧ eps s1 = eps s ∧ ntfns s1 = ntfns s"
  by (auto simp: cap_derive_op_def cap_move_op_def cap_delete_op_def cap_revoke_op_def split: if_splits option.splits)

lemma tstate_cong_tcbs: "tcbs s1 = tcbs s ⟹ tstate s1 = tstate s" by (rule ext) (simp add: tstate_def)

lemma inv_ipc_cap_op:
  assumes I: "inv_ipc s" and fr: "tcbs s1 = tcbs s" "eps s1 = eps s" "ntfns s1 = ntfns s"
  shows "inv_ipc s1"
  using I inv_ipc_cong[of s1 s] tstate_cong_tcbs[OF fr(1)] fr by simp

lemma irq_vcpu_frame:
  "irq_set_handler_op s i n = Some s1 ⟹ tcbs s1 = tcbs s ∧ eps s1 = eps s ∧ ntfns s1 = ntfns s"
  "vcpu_bind_op s v tt = Some s1 ⟹ tcbs s1 = tcbs s ∧ eps s1 = eps s ∧ ntfns s1 = ntfns s"
  by (auto simp: irq_set_handler_op_def vcpu_bind_op_def split: if_splits option.splits)

lemma prio_ipc_inv:
  assumes I: "inv_ipc s" and op: "set_prio_op s t tt p = Some s1" shows "inv_ipc s1"
proof -
  from op obtain tc where tc: "tcbs s tt = Some tc"
    and s1: "s1 = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_prio := p ⦈) ⦈"
    unfolding set_prio_op_def by (cases "tcbs s t"; cases "tcbs s tt") (auto split: if_splits)
  have "tstate s1 = tstate s" by (rule ext) (simp add: s1 tstate_def tc split: if_splits)
  then show ?thesis using inv_ipc_cong[of s1 s] I by (simp add: s1)
qed

section ‹Fault and restart change a state that is in no queue›

lemma fault_ipc_inv:
  assumes I: "inv_ipc s" and op: "fault_op s t f = Some s1" shows "inv_ipc s1"
proof -
  from op obtain tc where tc: "tcbs s t = Some tc" and run: "tcb_state tc = Running"
    and s1: "s1 = s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈"
    unfolding fault_op_def by (cases "tcbs s t") (auto split: if_splits)
  have a: "tstate s1 = (tstate s)(t := Some BlockedFault)" by (rule ext) (simp add: s1 tstate_def tc)
  have old: "not_blocked (tstate s t)" using tc run by (simp add: tstate_def not_blocked_def)
  from I have IA: "inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)" unfolding inv_ipc_def .
  have A: "inv_abs ((tstate s)(t := Some BlockedFault)) (sendq s) (recvq s) (ntfq s)"
    by (rule abs_set[OF IA old]) (simp add: not_blocked_def)
  have h: "inv_abs (tstate s1) (sendq s) (recvq s) (ntfq s)" using A by (simp only: a)
  show ?thesis by (rule inv_ipc_via[OF h]) (simp_all add: s1)
qed

lemma restart_ipc_inv:
  assumes I: "inv_ipc s" and op: "restart_op s tt = Some s1" shows "inv_ipc s1"
proof -
  from op obtain tc where tc: "tcbs s tt = Some tc" and bf: "tcb_state tc = BlockedFault"
    and s1: "s1 = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈"
    unfolding restart_op_def by (cases "tcbs s tt") (auto split: if_splits)
  have a: "tstate s1 = (tstate s)(tt := Some Ready)" by (rule ext) (simp add: s1 tstate_def tc)
  have old: "not_blocked (tstate s tt)" using tc bf by (simp add: tstate_def not_blocked_def)
  from I have IA: "inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)" unfolding inv_ipc_def .
  have A: "inv_abs ((tstate s)(tt := Some Ready)) (sendq s) (recvq s) (ntfq s)"
    by (rule abs_set[OF IA old]) (simp add: not_blocked_def)
  have h: "inv_abs (tstate s1) (sendq s) (recvq s) (ntfq s)" using A by (simp only: a)
  show ?thesis by (rule inv_ipc_via[OF h]) (simp_all add: s1)
qed

section ‹Retype creates objects with empty queues›

lemma new_obj_ipc_inv:
  assumes I: "inv_ipc s" and e1: "tcbs s a = None" and e2: "eps s a = None" and e3: "ntfns s a = None"
  shows "inv_ipc (new_obj s a ty)"
proof (cases ty)
  case TcbObj
  have a': "tstate (new_obj s a ty) = (tstate s)(a := Some Inactive)"
    by (rule ext) (simp add: TcbObj new_obj_def tstate_def default_tcb_def)
  from I have IA: "inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)" unfolding inv_ipc_def .
  have old: "not_blocked (tstate s a)" using e1 by (simp add: tstate_def not_blocked_def)
  have A: "inv_abs ((tstate s)(a := Some Inactive)) (sendq s) (recvq s) (ntfq s)"
    by (rule abs_set[OF IA old]) (simp add: not_blocked_def)
  have h: "inv_abs (tstate (new_obj s a ty)) (sendq s) (recvq s) (ntfq s)" using A by (simp only: a')
  show ?thesis by (rule inv_ipc_via[OF h]) (simp_all add: TcbObj new_obj_def)
next
  case EpObj
  have sq: "sendq s a = []" and rq: "recvq s a = []" using e2 by (simp_all add: sendq_def recvq_def)
  have "sendq (new_obj s a ty) = sendq s" "recvq (new_obj s a ty) = recvq s" "ntfq (new_obj s a ty) = ntfq s"
    "tstate (new_obj s a ty) = tstate s"
    using sq rq by (auto simp: EpObj new_obj_def sendq_upd recvq_upd fun_upd_idem_iff ntfq_def tstate_def intro!: ext)
  then show ?thesis using I unfolding inv_ipc_def by simp
next
  case NtfnObj
  have nq: "ntfq s a = []" using e3 by (simp add: ntfq_def)
  have "sendq (new_obj s a ty) = sendq s" "recvq (new_obj s a ty) = recvq s" "ntfq (new_obj s a ty) = ntfq s"
    "tstate (new_obj s a ty) = tstate s"
    using nq by (auto simp: NtfnObj new_obj_def ntfq_upd fun_upd_idem_iff sendq_def recvq_def tstate_def intro!: ext)
  then show ?thesis using I unfolding inv_ipc_def by simp
next
  case (CNodeObj n)
  then have "sendq (new_obj s a ty) = sendq s" "recvq (new_obj s a ty) = recvq s" "ntfq (new_obj s a ty) = ntfq s"
    "tstate (new_obj s a ty) = tstate s"
    by (auto simp: new_obj_def sendq_def recvq_def ntfq_def tstate_def intro!: ext)
  then show ?thesis using I unfolding inv_ipc_def by simp
next
  case VcpuObj
  then have "sendq (new_obj s a ty) = sendq s" "recvq (new_obj s a ty) = recvq s" "ntfq (new_obj s a ty) = ntfq s"
    "tstate (new_obj s a ty) = tstate s"
    by (auto simp: new_obj_def sendq_def recvq_def ntfq_def tstate_def intro!: ext)
  then show ?thesis using I unfolding inv_ipc_def by simp
next
  case (UntypedObj k)
  then have "new_obj s a ty = s" by (simp add: new_obj_def)
  then show ?thesis using I by simp
qed

lemma retype_ipc_inv:
  assumes ic: "inv_caps s" and I: "inv_ipc s" and op: "retype_op s us dst ty = Some s1" shows "inv_ipc s1"
proof -
  from op obtain b sz fr where usc: "caps s us = UntypedCap b sz fr" and wfty: "otype_wf ty"
    and fit: "fr + otype_size ty ≤ sz"
    and s1: "s1 = (new_obj s (b + fr) ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈"
    unfolding retype_op_def by (auto split: cap.splits if_splits)
  have npos: "0 < otype_size ty" using wfty by (cases ty) simp_all
  have "b + fr ∈ free_range b sz fr" using npos fit by (simp add: free_range_def)
  then have fresh: "¬ obj_exists s (b + fr)" using inv_capsD(5)[OF ic usc] by blast
  then have e1: "tcbs s (b + fr) = None" and e2: "eps s (b + fr) = None" and e3: "ntfns s (b + fr) = None"
    by (simp_all add: obj_exists_def)
  have "inv_ipc (new_obj s (b + fr) ty)" by (rule new_obj_ipc_inv[OF I e1 e2 e3])
  moreover have "tstate s1 = tstate (new_obj s (b + fr) ty)" by (rule ext) (simp add: s1 tstate_def)
  moreover have "eps s1 = eps (new_obj s (b + fr) ty)" "ntfns s1 = ntfns (new_obj s (b + fr) ty)" by (simp_all add: s1)
  ultimately show ?thesis using inv_ipc_cong[of s1 "new_obj s (b + fr) ty"] by simp
qed

section ‹Every user operation›

theorem step_inv_ipc:
  assumes ic: "inv_caps s" and I: "inv_ipc s" and st: "step s t oper = Some s1"
  shows "inv_ipc s1"
proof (cases oper)
  case (OpCopy src dst rs b)
  with st have "cap_derive_op s src dst rs b = Some s1" using step_forms(9) by blast
  then show ?thesis using inv_ipc_cap_op[OF I] cap_ops_frame(1) by blast
next
  case (OpMove src dst)
  with st have "cap_move_op s src dst = Some s1" using step_forms(10) by blast
  then show ?thesis using inv_ipc_cap_op[OF I] cap_ops_frame(2) by blast
next
  case (OpDelete sl)
  with st have "cap_delete_op s sl = Some s1" using step_forms(11) by blast
  then show ?thesis using inv_ipc_cap_op[OF I] cap_ops_frame(3) by blast
next
  case (OpRevoke sl)
  with st have "cap_revoke_op s sl = Some s1" using step_forms(12) by blast
  then show ?thesis using inv_ipc_cap_op[OF I] cap_ops_frame(4) by blast
next
  case (OpRetype us dst ty)
  with st have "retype_op s us dst ty = Some s1" using step_forms(13) by blast
  then show ?thesis by (rule retype_ipc_inv[OF ic I])
next
  case (OpSend sl m)
  with st obtain e bd r where "send_op s t e bd m = Some s1" using step_forms(1) by blast
  then show ?thesis by (rule send_op_ipc_inv[OF I])
next
  case (OpRecv sl)
  with st obtain e bd r where "recv_op s t e = Some s1" using step_forms(2) by blast
  then show ?thesis by (rule recv_op_ipc_inv[OF I])
next
  case (OpSignal sl)
  with st obtain n bd r where "signal_op s n bd = Some s1" using step_forms(3) by blast
  then show ?thesis by (rule signal_op_ipc_inv[OF I])
next
  case (OpWait sl)
  with st obtain n bd r where "wait_op s t n = Some s1" using step_forms(4) by blast
  then show ?thesis by (rule wait_op_ipc_inv[OF I])
next
  case (OpSetPrio sl p)
  with st obtain tt where "set_prio_op s t tt p = Some s1" using step_forms(5) by blast
  then show ?thesis by (rule prio_ipc_inv[OF I])
next
  case (OpRestart sl)
  with st obtain tt where "restart_op s tt = Some s1" using step_forms(6) by blast
  then show ?thesis by (rule restart_ipc_inv[OF I])
next
  case (OpFault f)
  with st have "fault_op s t f = Some s1" using step_forms(14) by blast
  then show ?thesis by (rule fault_ipc_inv[OF I])
next
  case (OpIrqHandler hs i ns)
  with st obtain n bd r where "irq_set_handler_op s i n = Some s1" using step_forms(7) by blast
  then show ?thesis using inv_ipc_cap_op[OF I] irq_vcpu_frame(1) by blast
next
  case (OpVcpuBind vs ts)
  with st obtain v tt where "vcpu_bind_op s v tt = Some s1" using step_forms(8) by blast
  then show ?thesis using inv_ipc_cap_op[OF I] irq_vcpu_frame(2) by blast
qed

section ‹The scheduler›

lemma yield_ipc_inv: "inv_ipc s ⟹ inv_ipc (yield s)"
proof -
  assume I: "inv_ipc s"
  from I have IA: "inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)" unfolding inv_ipc_def .
  show ?thesis
  proof (cases "tstate s (cur s) = Some Running")
    case True
    have yl: "yield s = set_state s (cur s) Ready" using True by (simp add: yield_def)
    have tn: "tstate s (cur s) ≠ None" using True by simp
    have a: "tstate (yield s) = (tstate s)(cur s := Some Ready)" using tstate_fun_setst[OF tn] by (simp add: yl)
    have old: "not_blocked (tstate s (cur s))" using True by (simp add: not_blocked_def)
    have A: "inv_abs ((tstate s)(cur s := Some Ready)) (sendq s) (recvq s) (ntfq s)"
      by (rule abs_set[OF IA old]) (simp add: not_blocked_def)
    have h: "inv_abs (tstate (yield s)) (sendq s) (recvq s) (ntfq s)" using A by (simp only: a)
    show ?thesis by (rule inv_ipc_via[OF h]) (simp_all add: yl)
  next
    case False then show ?thesis using I by (simp add: yield_def)
  qed
qed

lemma sched_apply_ipc_inv:
  assumes I: "inv_ipc s" and ch: "sched_choice s t"
  shows "inv_ipc (sched_apply s t)"
proof -
  have Iy: "inv_ipc (yield s)" by (rule yield_ipc_inv[OF I])
  from ch obtain tc where tc: "tcbs s t = Some tc" and run: "runnable s t" unfolding sched_choice_def by blast
  from run tc have rs: "tcb_state tc = Ready ∨ tcb_state tc = Running" unfolding runnable_def by auto
  have ys: "tstate (yield s) t = Some Ready ∨ tstate (yield s) t = Some Running"
    using rs tc by (auto simp: tcbs_yield tstate_def split: if_splits)
  have IA: "inv_abs (tstate (yield s)) (sendq (yield s)) (recvq (yield s)) (ntfq (yield s))" using Iy unfolding inv_ipc_def .
  have old: "not_blocked (tstate (yield s) t)" using ys by (auto simp: not_blocked_def)
  have tn: "tstate (yield s) t ≠ None" using ys by auto
  have a: "tstate (set_state (yield s) t Running) = (tstate (yield s))(t := Some Running)" by (rule tstate_fun_setst[OF tn])
  have A: "inv_abs ((tstate (yield s))(t := Some Running)) (sendq (yield s)) (recvq (yield s)) (ntfq (yield s))"
    by (rule abs_set[OF IA old]) (simp add: not_blocked_def)
  have I2: "inv_ipc (set_state (yield s) t Running)"
    by (rule inv_ipc_via[of "set_state (yield s) t Running" "yield s"]) (simp_all add: a A)
  have "tstate (sched_apply s t) = tstate (set_state (yield s) t Running)"
    by (rule ext) (simp add: sched_apply_def tstate_charge)
  moreover have "eps (sched_apply s t) = eps (set_state (yield s) t Running)" "ntfns (sched_apply s t) = ntfns (set_state (yield s) t Running)"
    by (simp_all add: sched_apply_def)
  ultimately show ?thesis using I2 inv_ipc_cong[of "sched_apply s t" "set_state (yield s) t Running"] by simp
qed

lemma ni_tick_ipc_inv: "inv_ipc s ⟹ inv_ipc (ni_tick idl s)"
proof -
  assume I: "inv_ipc s"
  have ts: "tstate (dom_advance s) = tstate s" by (rule ext) (simp add: tstate_def)
  have a: "inv_ipc (dom_advance s)" using inv_ipc_cong[of "dom_advance s" s, OF ts] I by simp
  show ?thesis
  proof (cases "cur_dom (dom_advance s) ≠ cur_dom s")
    case True
    have "inv_ipc (yield (dom_advance s))" by (rule yield_ipc_inv[OF a])
    then show ?thesis using True inv_ipc_cong[of "(yield (dom_advance s))⦇ cur := idl ⦈" "yield (dom_advance s)"]
      by (simp add: ni_tick_def Let_def tstate_def)
  next
    case False then show ?thesis using a by (simp add: ni_tick_def Let_def)
  qed
qed

end

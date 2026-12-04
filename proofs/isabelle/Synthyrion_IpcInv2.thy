(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: the IPC queue invariant is preserved by every user operation and by the
   scheduler. *)
theory Synthyrion_IpcInv2
  imports Synthyrion_IpcInv
begin

section ‹Bridging the queues and the thread states to function updates›

lemma tstate_eps_upd [simp]: "tstate (s⦇ eps := E ⦈) = tstate s" by (rule ext) (simp add: tstate_def)
lemma tstate_ntfns_upd [simp]: "tstate (s⦇ ntfns := N ⦈) = tstate s" by (rule ext) (simp add: tstate_def)

lemma sendq_cong: "eps s' = eps s ⟹ sendq s' = sendq s" by (rule ext) (simp add: sendq_def)
lemma recvq_cong: "eps s' = eps s ⟹ recvq s' = recvq s" by (rule ext) (simp add: recvq_def)
lemma ntfq_cong: "ntfns s' = ntfns s ⟹ ntfq s' = ntfq s" by (rule ext) (simp add: ntfq_def)

lemma sendq_upd: "sendq (s1x⦇ eps := (eps s)(e ↦ X) ⦈) = (sendq s)(e := (case X of SendEP q ⇒ q | _ ⇒ []))"
  by (rule ext) (simp add: sendq_def)
lemma recvq_upd: "recvq (s1x⦇ eps := (eps s)(e ↦ X) ⦈) = (recvq s)(e := (case X of RecvEP q ⇒ q | _ ⇒ []))"
  by (rule ext) (simp add: recvq_def)
lemma ntfq_upd: "ntfq (s1x⦇ ntfns := (ntfns s)(n ↦ X) ⦈) = (ntfq s)(n := (case X of WaitNtfn q ⇒ q | _ ⇒ []))"
  by (rule ext) (simp add: ntfq_def)

lemma tstate_fun_wake: "tstate s r ≠ None ⟹ tstate (wake s r m b) = (tstate s)(r := Some Ready)"
  by (rule ext) (simp add: tstate_wake)
lemma tstate_fun_block: "tstate s t ≠ None ⟹ tstate (block s t st m b) = (tstate s)(t := Some st)"
  by (rule ext) (simp add: tstate_block)
lemma tstate_fun_setst: "tstate s t ≠ None ⟹ tstate (set_state s t st) = (tstate s)(t := Some st)"
  by (rule ext) (simp add: tstate_set_state)
lemma tstate_fun_take: "tstate (take_msg s t m b) = tstate s" by (rule ext) (rule tstate_take)

lemma ep_queues:
  "eps s e = Some (RecvEP q) ⟹ sendq s e = [] ∧ recvq s e = q"
  "eps s e = Some (SendEP q) ⟹ recvq s e = [] ∧ sendq s e = q"
  "eps s e = Some IdleEP ⟹ recvq s e = [] ∧ sendq s e = []"
  by (simp_all add: sendq_def recvq_def)

lemma nt_queues:
  "ntfns s n = Some (WaitNtfn q) ⟹ ntfq s n = q"
  "ntfns s n = Some (ActiveNtfn b) ⟹ ntfq s n = []"
  "ntfns s n = Some IdleNtfn ⟹ ntfq s n = []"
  by (simp_all add: ntfq_def)

lemma recv_head_none_queue: "eps s e = Some ep ⟹ recv_head ep = None ⟹ recvq s e = []"
  by (cases ep rule: recv_head.cases) (simp_all add: recvq_def)
lemma send_head_none_queue: "eps s e = Some ep ⟹ send_head ep = None ⟹ sendq s e = []"
  by (cases ep rule: send_head.cases) (simp_all add: sendq_def)
lemma wait_head_none_queue: "ntfns s n = Some nf ⟹ wait_head nf = None ⟹ ntfq s n = []"
  by (cases nf rule: wait_head.cases) (simp_all add: ntfq_def)

section ‹Send›

lemma send_op_ipc_inv:
  assumes I: "inv_ipc s" and op: "send_op s t e bd m = Some s1" shows "inv_ipc s1"
proof -
  from send_op_form[OF op] obtain ep where ep: "eps s e = Some ep" and ts: "tstate s t = Some Running"
    and d: "(∃r rs. recv_head ep = Some (r, rs) ∧ s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈)
          ∨ (recv_head ep = None ∧ s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈)" by blast
  from I have IA: "inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)" unfolding inv_ipc_def .
  from d show ?thesis
  proof
    assume "∃r rs. recv_head ep = Some (r, rs) ∧ s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈"
    then obtain r rs where hd: "recv_head ep = Some (r, rs)" and s1: "s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈" by blast
    from recv_headD[OF hd] ep have eq: "eps s e = Some (RecvEP (r # rs))" by simp
    from ep_queues(1)[OF eq] have sq: "sendq s e = []" and rq: "recvq s e = r # rs" by simp_all
    have rn: "tstate s r ≠ None" using inv_absD(4)[OF IA, of r e] rq by simp
    have a: "tstate s1 = (tstate s)(r := Some Ready)" using tstate_fun_wake[OF rn] by (simp add: s1)
    have b: "sendq s1 = sendq s" using sq by (simp add: s1 sendq_upd mk_recv_def fun_upd_idem_iff)
    have c: "recvq s1 = (recvq s)(e := rs)" by (simp add: s1 recvq_upd mk_recv_def)
    have d: "ntfq s1 = ntfq s" by (rule ntfq_cong) (simp add: s1)
    show ?thesis unfolding inv_ipc_def a b c d by (rule abs_pop_r[OF IA rq])
  next
    assume "recv_head ep = None ∧ s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈"
    then have hd: "recv_head ep = None" and s1: "s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈" by blast+
    have rq: "recvq s e = []" by (rule recv_head_none_queue[OF ep hd])
    have tn: "tstate s t ≠ None" using ts by simp
    have a: "tstate s1 = (tstate s)(t := Some (BlockedSend e))" using tstate_fun_block[OF tn] by (simp add: s1)
    have b: "sendq s1 = (sendq s)(e := sendq s e @ [t])" by (simp add: s1 sendq_upd)
    have c: "recvq s1 = recvq s" using rq by (simp add: s1 recvq_upd fun_upd_idem_iff)
    have d: "ntfq s1 = ntfq s" by (rule ntfq_cong) (simp add: s1)
    have old: "not_blocked (tstate s t)" using ts by (simp add: not_blocked_def)
    show ?thesis unfolding inv_ipc_def a b c d by (rule abs_push_s[OF IA old])
  qed
qed

section ‹Receive›

lemma recv_op_ipc_inv:
  assumes I: "inv_ipc s" and op: "recv_op s t e = Some s1" shows "inv_ipc s1"
proof -
  from recv_op_form[OF op] obtain ep where ep: "eps s e = Some ep" and ts: "tstate s t = Some Running"
    and d: "(∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s x0 = Some xc ∧
          s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈)
          ∨ (send_head ep = None ∧ s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈)" by blast
  from I have IA: "inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)" unfolding inv_ipc_def .
  from d show ?thesis
  proof
    assume "∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s x0 = Some xc ∧
          s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈"
    then obtain x0 xs xc where hd: "send_head ep = Some (x0, xs)" and tx: "tcbs s x0 = Some xc"
      and s1: "s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈" by blast
    from send_headD[OF hd] ep have eq: "eps s e = Some (SendEP (x0 # xs))" by simp
    from ep_queues(2)[OF eq] have rq: "recvq s e = []" and sq: "sendq s e = x0 # xs" by simp_all
    have xn: "tstate s x0 ≠ None" using inv_absD(2)[OF IA, of x0 e] sq by simp
    have xn2: "tstate (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 ≠ None" using xn by (simp add: tstate_fun_take)
    have a: "tstate s1 = (tstate s)(x0 := Some Ready)"
      using tstate_fun_setst[OF xn2] by (simp add: s1 tstate_fun_take)
    have b: "sendq s1 = (sendq s)(e := xs)" by (simp add: s1 sendq_upd mk_send_def)
    have c: "recvq s1 = recvq s" using rq by (simp add: s1 recvq_upd mk_send_def fun_upd_idem_iff)
    have d: "ntfq s1 = ntfq s" by (rule ntfq_cong) (simp add: s1)
    show ?thesis unfolding inv_ipc_def a b c d by (rule abs_pop_s[OF IA sq])
  next
    assume "send_head ep = None ∧ s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈"
    then have hd: "send_head ep = None" and s1: "s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈" by blast+
    have sq: "sendq s e = []" by (rule send_head_none_queue[OF ep hd])
    have tn: "tstate s t ≠ None" using ts by simp
    have a: "tstate s1 = (tstate s)(t := Some (BlockedRecv e))" using tstate_fun_setst[OF tn] by (simp add: s1)
    have b: "sendq s1 = sendq s" using sq by (simp add: s1 sendq_upd fun_upd_idem_iff)
    have c: "recvq s1 = (recvq s)(e := recvq s e @ [t])" by (simp add: s1 recvq_upd)
    have d: "ntfq s1 = ntfq s" by (rule ntfq_cong) (simp add: s1)
    have old: "not_blocked (tstate s t)" using ts by (simp add: not_blocked_def)
    show ?thesis unfolding inv_ipc_def a b c d by (rule abs_push_r[OF IA old])
  qed
qed

section ‹Signal›

lemma signal_op_ipc_inv:
  assumes I: "inv_ipc s" and op: "signal_op s n bd = Some s1" shows "inv_ipc s1"
proof -
  from signal_op_form[OF op] obtain nf where nf: "ntfns s n = Some nf"
    and d: "(∃w ws. nf = WaitNtfn (w # ws) ∧ s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈)
            ∨ (wait_head nf = None ∧ s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈)" by blast
  from I have IA: "inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)" unfolding inv_ipc_def .
  from d show ?thesis
  proof
    assume "∃w ws. nf = WaitNtfn (w # ws) ∧ s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈"
    then obtain w ws where eq: "nf = WaitNtfn (w # ws)" and s1: "s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈" by blast
    from nt_queues(1)[of s n "w # ws"] nf eq have nq: "ntfq s n = w # ws" by simp
    have wn: "tstate s w ≠ None" using inv_absD(6)[OF IA, of w n] nq by simp
    have a: "tstate s1 = (tstate s)(w := Some Ready)" using tstate_fun_wake[OF wn] by (simp add: s1)
    have b: "sendq s1 = sendq s" by (rule sendq_cong) (simp add: s1)
    have c: "recvq s1 = recvq s" by (rule recvq_cong) (simp add: s1)
    have e: "ntfq s1 = (ntfq s)(n := ws)" by (simp add: s1 ntfq_upd mk_wait_def)
    show ?thesis unfolding inv_ipc_def a b c e by (rule abs_pop_n[OF IA nq])
  next
    assume "wait_head nf = None ∧ s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈"
    then have hd: "wait_head nf = None" and s1: "s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈" by blast+
    have nq: "ntfq s n = []" by (rule wait_head_none_queue[OF nf hd])
    have a: "tstate s1 = tstate s" by (simp add: s1)
    have b: "sendq s1 = sendq s" by (rule sendq_cong) (simp add: s1)
    have c: "recvq s1 = recvq s" by (rule recvq_cong) (simp add: s1)
    have e: "ntfq s1 = ntfq s" using nq by (simp add: s1 ntfq_upd sig_new_def fun_upd_idem_iff split: ntfn.splits)
    show ?thesis unfolding inv_ipc_def a b c e using IA unfolding inv_ipc_def by simp
  qed
qed

section ‹Wait›

lemma wait_op_ipc_inv:
  assumes I: "inv_ipc s" and op: "wait_op s t n = Some s1" shows "inv_ipc s1"
proof -
  from wait_op_form[OF op] obtain nf where nf: "ntfns s n = Some nf" and ts: "tstate s t = Some Running"
    and d: "(∃b. nf = ActiveNtfn b ∧ s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈)
          ∨ ((∀b. nf ≠ ActiveNtfn b) ∧ s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈)" by blast
  from I have IA: "inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)" unfolding inv_ipc_def .
  from d show ?thesis
  proof
    assume "∃b. nf = ActiveNtfn b ∧ s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈"
    then obtain b where eq: "nf = ActiveNtfn b" and s1: "s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈" by blast
    from nt_queues(2)[of s n b] nf eq have nq: "ntfq s n = []" by simp
    have a: "tstate s1 = tstate s" by (simp add: s1 tstate_fun_take)
    have b': "sendq s1 = sendq s" by (rule sendq_cong) (simp add: s1)
    have c: "recvq s1 = recvq s" by (rule recvq_cong) (simp add: s1)
    have e: "ntfq s1 = ntfq s" using nq by (simp add: s1 ntfq_upd fun_upd_idem_iff)
    show ?thesis unfolding inv_ipc_def a b' c e using IA unfolding inv_ipc_def by simp
  next
    assume "(∀b. nf ≠ ActiveNtfn b) ∧ s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈"
    then have s1: "s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈" by blast
    have tn: "tstate s t ≠ None" using ts by simp
    have a: "tstate s1 = (tstate s)(t := Some (BlockedNtfn n))" using tstate_fun_setst[OF tn] by (simp add: s1)
    have b': "sendq s1 = sendq s" by (rule sendq_cong) (simp add: s1)
    have c: "recvq s1 = recvq s" by (rule recvq_cong) (simp add: s1)
    have e: "ntfq s1 = (ntfq s)(n := ntfq s n @ [t])" by (simp add: s1 ntfq_upd)
    have old: "not_blocked (tstate s t)" using ts by (simp add: not_blocked_def)
    show ?thesis unfolding inv_ipc_def a b' c e by (rule abs_push_n[OF IA old])
  qed
qed

end

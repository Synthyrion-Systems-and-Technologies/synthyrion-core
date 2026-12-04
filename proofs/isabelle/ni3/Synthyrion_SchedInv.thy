(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core (PROOF-SCHED-IPC, rows F8-F11, F13-F17): the scheduler invariant "at most the current
   thread is Running" (`inv_sched`, Synthyrion_Sched) holds across the WHOLE kernel system, not only across the
   scheduler's own step: it is preserved by every one of the 14 user operations (send, receive, signal,
   wait, fault, restart, IRQ-handler binding, capability operations, retype, ...), by the domain tick and by
   the hardware IRQ delivery.  So under any interleaving of the actions of `kernel_noninterference3`, the
   kernel never has two Running threads, and the running thread is the current one.
   Strength: UNBOUNDED, SPEC-LEVEL (the abstract specification of Synthyrion_State..Synthyrion_Step; not the Rust). 
   MODEL MISMATCH (found 2026-11-04 against SPEC-FOLLOWS-KERNEL-1; NOT fixed here): the IPC part of this
   abstract spec (Synthyrion_Ipc: send_op/recv_op BLOCK on standalone synchronous endpoint queues; signal_op takes
   max, not OR; fault_op has no handler/reply slot) is seL4's, not the kernel's inbox/call-reply design
   (ipcx.rs).  Until re-based on the inbox model these theorems do NOT count for rows F13b, F14, F16, F17. *)
theory Synthyrion_SchedInv
  imports Synthyrion_NI3
begin

definition no_new_running :: "kstate ⇒ kstate ⇒ bool" where
  "no_new_running s s1 ≡ ∀x. tstate s1 x = Some Running ⟶ tstate s x = Some Running"

lemma inv_sched_keep:
  assumes I: "inv_sched s" and nr: "no_new_running s s1" and c: "cur s1 = cur s"
  shows "inv_sched s1"
  unfolding inv_sched_def
proof (intro allI impI)
  fix t assume h: "tstate s1 t = Some Running"
  from nr h have "tstate s t = Some Running" unfolding no_new_running_def by simp
  with I have "t = cur s" unfolding inv_sched_def by simp
  with c show "t = cur s1" by simp
qed

lemma nr_same_tcbs:
  assumes h: "tcbs s1 = tcbs s" shows "no_new_running s s1"
  unfolding no_new_running_def tstate_def h by blast

lemma keep_of_frame:
  assumes I: "inv_sched s" and fr: "cap_frame s z" shows "inv_sched z"
proof (rule inv_sched_keep[OF I])
  have "tcbs z = tcbs s" using fr by (simp add: cap_frame_def)
  then show "no_new_running s z" by (rule nr_same_tcbs)
next
  show "cur z = cur s" using fr by (simp add: cap_frame_def)
qed

lemma nr_tcb_upd:
  assumes "tcbs s t = Some tc" "tcb_state tc' ≠ Running ∨ tcb_state tc' = tcb_state tc" "tcbs s1 = (tcbs s)(t ↦ tc')"
  shows "no_new_running s s1"
  using assms by (auto simp: no_new_running_def tstate_def split: if_splits)

lemma nr_wake: "no_new_running s (wake s r m b)" by (simp add: no_new_running_def tstate_wake)
lemma nr_block: "st ≠ Running ⟹ no_new_running s (block s r st m b)"
  by (simp add: no_new_running_def tstate_block)
lemma nr_take: "no_new_running s (take_msg s r m b)" by (simp add: no_new_running_def tstate_take)
lemma nr_setst: "st ≠ Running ⟹ no_new_running s (set_state s r st)"
  by (simp add: no_new_running_def tstate_set_state)

lemma nr_eps: "no_new_running s s1 ⟹ no_new_running s (s1⦇ eps := E ⦈)" by (simp add: no_new_running_def tstate_def)
lemma nr_ntfns: "no_new_running s s1 ⟹ no_new_running s (s1⦇ ntfns := E ⦈)" by (simp add: no_new_running_def tstate_def)
lemma nr_irq_state: "no_new_running s s1 ⟹ no_new_running s (s1⦇ irq_state := E ⦈)" by (simp add: no_new_running_def tstate_def)

lemma nr_trans: "no_new_running s s1 ⟹ no_new_running s1 s2 ⟹ no_new_running s s2"
  unfolding no_new_running_def by blast

section ‹Per-operation: no thread becomes Running, and `cur` stays›

lemma send_keeps_sched:
  assumes op: "send_op s t e bd m = Some z"
  shows "no_new_running s z ∧ cur z = cur s"
proof -
  from send_op_form[OF op] obtain ep where "(∃r rs. recv_head ep = Some (r, rs) ∧ z = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈)
    ∨ (recv_head ep = None ∧ z = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈)" by blast
  then show ?thesis
  proof
    assume "∃r rs. recv_head ep = Some (r, rs) ∧ z = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈"
    then obtain r rs where z: "z = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈" by blast
    show ?thesis using nr_eps[OF nr_wake[of s r m bd]] by (simp add: z)
  next
    assume "recv_head ep = None ∧ z = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈"
    then have z: "z = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈" by blast
    show ?thesis using nr_eps[OF nr_block[of "BlockedSend e" s t m bd]] by (simp add: z)
  qed
qed

lemma recv_keeps_sched:
  assumes op: "recv_op s t e = Some z"
  shows "no_new_running s z ∧ cur z = cur s"
proof -
  from recv_op_form[OF op] obtain ep where d: "(∃x xs xc. send_head ep = Some (x, xs) ∧ tcbs s x = Some xc ∧
          z = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈)
    ∨ (send_head ep = None ∧ z = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈)" by blast
  from d show ?thesis
  proof
    assume H: "∃x xs xc. send_head ep = Some (x, xs) ∧ tcbs s x = Some xc ∧
          z = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈"
    from H obtain a1 a2 a3 where cj: "send_head ep = Some (a1, a2) ∧ tcbs s a1 = Some a3 ∧
          z = (set_state (take_msg s t (tcb_msg a3) (tcb_badge a3)) a1 Ready)⦇ eps := (eps s)(e ↦ mk_send a2) ⦈" by (elim exE)
    then have z: "z = (set_state (take_msg s t (tcb_msg a3) (tcb_badge a3)) a1 Ready)⦇ eps := (eps s)(e ↦ mk_send a2) ⦈" by (elim conjE)
    have "no_new_running (take_msg s t (tcb_msg a3) (tcb_badge a3)) (set_state (take_msg s t (tcb_msg a3) (tcb_badge a3)) a1 Ready)"
      by (rule nr_setst) simp
    then have "no_new_running s (set_state (take_msg s t (tcb_msg a3) (tcb_badge a3)) a1 Ready)"
      using nr_take nr_trans by blast
    then show ?thesis using nr_eps by (simp add: z)
  next
    assume "send_head ep = None ∧ z = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈"
    then have z: "z = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈" by blast
    show ?thesis using nr_eps[OF nr_setst[of "BlockedRecv e" s t]] by (simp add: z)
  qed
qed

lemma signal_keeps_sched:
  assumes op: "signal_op s n bd = Some z"
  shows "no_new_running s z ∧ cur z = cur s"
proof -
  from signal_op_form[OF op] obtain nf where
    "(∃w ws. nf = WaitNtfn (w # ws) ∧ z = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈)
     ∨ (wait_head nf = None ∧ z = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈)" by blast
  then show ?thesis
  proof
    assume "∃w ws. nf = WaitNtfn (w # ws) ∧ z = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈"
    then obtain w ws where z: "z = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈" by blast
    show ?thesis using nr_ntfns[OF nr_wake[of s w 0 bd]] by (simp add: z)
  next
    assume "wait_head nf = None ∧ z = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈"
    then have z: "z = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈" by blast
    show ?thesis by (simp add: z no_new_running_def tstate_def)
  qed
qed

lemma wait_keeps_sched:
  assumes op: "wait_op s t n = Some z"
  shows "no_new_running s z ∧ cur z = cur s"
proof -
  from wait_op_form[OF op] obtain nf where d: "(∃b. nf = ActiveNtfn b ∧ z = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈)
    ∨ ((∀b. nf ≠ ActiveNtfn b) ∧ z = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈)" by blast
  from d show ?thesis
  proof
    assume "∃b. nf = ActiveNtfn b ∧ z = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈"
    then obtain b where z: "z = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈" by blast
    show ?thesis using nr_ntfns[OF nr_take[of s t 0 b]] by (simp add: z)
  next
    assume "(∀b. nf ≠ ActiveNtfn b) ∧ z = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈"
    then have z: "z = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈" by blast
    show ?thesis using nr_ntfns[OF nr_setst[of "BlockedNtfn n" s t]] by (simp add: z)
  qed
qed

section ‹Every user operation preserves `inv_sched`›

theorem step_inv_sched:
  assumes I: "inv_sched s" and st: "step s t op = Some z"
  shows "inv_sched z"
proof (cases op)
  case (OpCopy src dst rs b)
  from step_forms(9)[OF st[unfolded OpCopy]] have "cap_derive_op s src dst rs b = Some z" by blast
  from derive_frame[OF this] show ?thesis by (rule keep_of_frame[OF I])
next
  case (OpMove src dst)
  from step_forms(10)[OF st[unfolded OpMove]] have "cap_move_op s src dst = Some z" by blast
  from move_frame[OF this] show ?thesis by (rule keep_of_frame[OF I])
next
  case (OpDelete sl)
  from step_forms(11)[OF st[unfolded OpDelete]] have "cap_delete_op s sl = Some z" by blast
  from delete_frame[OF this] show ?thesis by (rule keep_of_frame[OF I])
next
  case (OpRevoke sl)
  from step_forms(12)[OF st[unfolded OpRevoke]] have "cap_revoke_op s sl = Some z" by blast
  from revoke_frame[OF this] show ?thesis by (rule keep_of_frame[OF I])
next
  case (OpRetype us dst ty)
  from step_forms(13)[OF st[unfolded OpRetype]] have op: "retype_op s us dst ty = Some z" by blast
  from retype_form[OF op] obtain b sz fr where z: "z = (new_obj s (b + fr) ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈" by blast
  have nr: "no_new_running s z"
    unfolding no_new_running_def z
    by (cases ty) (auto simp: new_obj_def tstate_def default_tcb_def)
  have "cur z = cur s" by (cases ty) (simp_all add: z new_obj_def)
  with nr show ?thesis by (rule inv_sched_keep[OF I])
next
  case (OpSend sl m)
  from step_forms(1)[OF st[unfolded OpSend]] obtain e bd r where op: "send_op s t e bd m = Some z" by blast
  from send_keeps_sched[OF op] show ?thesis by (blast intro: inv_sched_keep[OF I])
next
  case (OpRecv sl)
  from step_forms(2)[OF st[unfolded OpRecv]] obtain e bd r where op: "recv_op s t e = Some z" by blast
  from recv_keeps_sched[OF op] show ?thesis by (blast intro: inv_sched_keep[OF I])
next
  case (OpSignal sl)
  from step_forms(3)[OF st[unfolded OpSignal]] obtain n bd r where op: "signal_op s n bd = Some z" by blast
  from signal_keeps_sched[OF op] show ?thesis by (blast intro: inv_sched_keep[OF I])
next
  case (OpWait sl)
  from step_forms(4)[OF st[unfolded OpWait]] obtain n bd r where op: "wait_op s t n = Some z" by blast
  from wait_keeps_sched[OF op] show ?thesis by (blast intro: inv_sched_keep[OF I])
next
  case (OpSetPrio sl p)
  from step_forms(5)[OF st[unfolded OpSetPrio]] obtain tt where op: "set_prio_op s t tt p = Some z" by blast
  from op obtain tc where tc: "tcbs s tt = Some tc" and z: "z = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_prio := p ⦈) ⦈"
    by (auto simp: set_prio_op_def split: option.splits if_splits)
  have "no_new_running s z" by (rule nr_tcb_upd[OF tc _ ]) (simp_all add: z)
  then show ?thesis using inv_sched_keep[OF I _ _] by (simp add: z)
next
  case (OpRestart sl)
  from restart_step_form[OF st[unfolded OpRestart]] obtain tt where op: "restart_op s tt = Some z" by blast
  from restart_op_form[OF op] obtain tc where tc: "tcbs s tt = Some tc"
    and z: "z = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈" by blast
  have "no_new_running s z" by (rule nr_tcb_upd[OF tc _ ]) (simp_all add: z)
  then show ?thesis using inv_sched_keep[OF I _ _] by (simp add: z)
next
  case (OpFault f)
  from fault_step_form[OF st[unfolded OpFault]] have op: "fault_op s t f = Some z" by blast
  from fault_op_form[OF op] obtain tc where tc: "tcbs s t = Some tc"
    and z: "z = s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈" by blast
  have "no_new_running s z" by (rule nr_tcb_upd[OF tc _ ]) (simp_all add: z)
  then show ?thesis using inv_sched_keep[OF I _ _] by (simp add: z)
next
  case (OpIrqHandler hs i ns)
  from irqh_step_form[OF st[unfolded OpIrqHandler]] obtain n bd r where op: "irq_set_handler_op s i n = Some z" by blast
  from irqh_op_form[OF op] have z: "z = s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈" by blast
  show ?thesis using inv_sched_keep[OF I _ _] by (simp add: z no_new_running_def tstate_def)
next
  case (OpVcpuBind vs ts)
  from step_forms(8)[OF st[unfolded OpVcpuBind]] obtain v tt where op: "vcpu_bind_op s v tt = Some z" by blast
  have "tcbs z = tcbs s ∧ cur z = cur s" using op by (auto simp: vcpu_bind_op_def split: option.splits if_splits)
  then show ?thesis using inv_sched_keep[OF I] by (simp add: nr_same_tcbs)
qed

section ‹The domain tick, the scheduler decision and the hardware IRQ preserve it too›

lemma ni_tick_inv_sched:
  assumes I: "inv_sched s" shows "inv_sched (ni_tick idl s)"
proof (cases "cur_dom (dom_advance s) ≠ cur_dom s")
  case False
  then have "ni_tick idl s = dom_advance s" by (simp add: ni_tick_def Let_def)
  moreover have "tcbs (dom_advance s) = tcbs s ∧ cur (dom_advance s) = cur s" by (simp add: dom_advance_def Let_def)
  ultimately show ?thesis using inv_sched_keep[OF I] by (simp add: nr_same_tcbs)
next
  case True
  then have z: "ni_tick idl s = (yield (dom_advance s))⦇ cur := idl ⦈" by (simp add: ni_tick_def Let_def)
  have a: "tcbs (dom_advance s) = tcbs s ∧ cur (dom_advance s) = cur s" by (simp add: dom_advance_def Let_def)
  have "⋀x. tstate (yield (dom_advance s)) x ≠ Some Running"
  proof -
    fix x
    have "tstate (yield (dom_advance s)) x = (if x = cur (dom_advance s) ∧ tstate (dom_advance s) x = Some Running then Some Ready else tstate (dom_advance s) x)"
      by (rule tstate_yield)
    moreover have "tstate (dom_advance s) x = tstate s x" using a by (simp add: tstate_def)
    moreover have "tstate s x = Some Running ⟶ x = cur s" using I unfolding inv_sched_def by blast
    ultimately show "tstate (yield (dom_advance s)) x ≠ Some Running" using a by auto
  qed
  then show ?thesis unfolding z inv_sched_def by (auto simp: tstate_def)
qed

lemma sched_apply_inv_sched:
  assumes I: "inv_sched s" and ch: "sched_choice s t" shows "inv_sched (sched_apply s t)"
proof -
  have "sched_step s (sched_apply s t)" using ch by (auto simp: sched_step_def sched_apply_def)
  then show ?thesis using sched_step_inv[OF I] by blast
qed

lemma irq_step_inv_sched:
  assumes I: "inv_sched s" shows "inv_sched (irq_step s i)"
proof (cases "irq_state s i = IRQSignal ∧ (∃z. irq_event_op s i = Some z)")
  case False
  then have "irq_step s i = s" by (auto simp: irq_step_def split: option.splits)
  then show ?thesis using I by simp
next
  case True
  then obtain z where g: "irq_state s i = IRQSignal" and op: "irq_event_op s i = Some z" by blast
  have c: "irq_step s i = z" by (simp add: irq_step_def g op)
  from irq_event_form[OF op] obtain n s2 where op2: "signal_op s n (Suc i) = Some s2"
    and z: "z = s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈" by blast
  from signal_keeps_sched[OF op2] have "no_new_running s s2" "cur s2 = cur s" by blast+
  then have "no_new_running s z" "cur z = cur s" by (simp_all add: z no_new_running_def tstate_def)
  then show ?thesis unfolding c by (rule inv_sched_keep[OF I])
qed

section ‹The whole system›

theorem ni3_step_inv_sched:
  assumes I: "inv_sched s" shows "inv_sched (ni3_step G idl s a)"
proof (cases a)
  case (NB b)
  show ?thesis
  proof (cases b)
    case (NA c)
    show ?thesis
    proof (cases c)
      case NTick then show ?thesis using NB NA ni_tick_inv_sched[OF I] by (simp add: ni3_step_def ni2_step_def ni_step_def)
    next
      case (NSched t)
      show ?thesis
      proof (cases "lab G t = cur_dom s ∧ sched_choice s t")
        case True then show ?thesis using NB NA NSched sched_apply_inv_sched[OF I] by (simp add: ni3_step_def ni2_step_def ni_step_def)
      next
        case False then show ?thesis using NB NA NSched I False by (auto simp: ni3_step_def ni2_step_def ni_step_def)
      qed
    next
      case (NSignal t sl)
      then show ?thesis using NB NA I step_inv_sched[OF I]
        by (auto simp: ni3_step_def ni2_step_def ni_step_def split: option.splits)
    next
      case (NSend t sl m)
      then show ?thesis using NB NA I step_inv_sched[OF I]
        by (auto simp: ni3_step_def ni2_step_def ni_step_def split: option.splits)
    next
      case (NRecv t sl)
      then show ?thesis using NB NA I step_inv_sched[OF I]
        by (auto simp: ni3_step_def ni2_step_def ni_step_def split: option.splits)
    next
      case (NWait t sl)
      then show ?thesis using NB NA I step_inv_sched[OF I]
        by (auto simp: ni3_step_def ni2_step_def ni_step_def split: option.splits)
    qed
  next
    case (NCopy t src dst rs bd)
    then show ?thesis using NB I step_inv_sched[OF I] by (auto simp: ni3_step_def ni2_step_def capstep_def split: option.splits)
  next
    case (NMove t src dst)
    then show ?thesis using NB I step_inv_sched[OF I] by (auto simp: ni3_step_def ni2_step_def capstep_def split: option.splits)
  next
    case (NDelete t sl)
    then show ?thesis using NB I step_inv_sched[OF I] by (auto simp: ni3_step_def ni2_step_def capstep_def split: option.splits)
  next
    case (NRevoke t sl)
    then show ?thesis using NB I step_inv_sched[OF I] by (auto simp: ni3_step_def ni2_step_def capstep_def split: option.splits)
  next
    case (NRetype t us dst ty)
    then show ?thesis using NB I step_inv_sched[OF I] by (auto simp: ni3_step_def ni2_step_def capstep_def split: option.splits)
  qed
next
  case (NFault t f) then show ?thesis using I step_inv_sched[OF I] by (auto simp: ni3_step_def capstep_def split: option.splits)
next
  case (NRestart t sl) then show ?thesis using I step_inv_sched[OF I] by (auto simp: ni3_step_def capstep_def split: option.splits)
next
  case (NIrqH t hs j ns) then show ?thesis using I step_inv_sched[OF I] by (auto simp: ni3_step_def capstep_def split: option.splits)
next
  case (NIrq j) then show ?thesis using irq_step_inv_sched[OF I] by (simp add: ni3_step_def)
qed

end

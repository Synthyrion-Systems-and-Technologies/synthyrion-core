(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: synchronous IPC (send, receive) and blocking wait in the kernel
   non-interference instance.  All three operations read and write only objects that flow
   to and from the actor (endpoint, notification, queued partners), so their effect is a
   function of the actor's view: step consistency needs only that the two states agree on it. *)
theory Synthyrion_NIIpc
  imports Synthyrion_NISignal2
begin

section ‹Frames and forms›

definition ipc_frame :: "kstate ⇒ kstate ⇒ bool" where
  "ipc_frame s s1 ≡ caps s1 = caps s ∧ cdt s1 = cdt s ∧ cnodes s1 = cnodes s ∧ vcpus s1 = vcpus s
     ∧ irq_ntfn s1 = irq_ntfn s ∧ irq_state s1 = irq_state s ∧ cur s1 = cur s ∧ cur_dom s1 = cur_dom s
     ∧ dom_sched s1 = dom_sched s ∧ dom_idx s1 = dom_idx s ∧ dom_left s1 = dom_left s"

lemma tcbs_block:
  "tcbs (block s t st m b) x = (if x = t then map_option (λtc. tc⦇ tcb_state := st, tcb_msg := m, tcb_badge := b ⦈) (tcbs s x) else tcbs s x)"
  by (cases "tcbs s t") (auto simp: block_def)

lemma tcbs_take:
  "tcbs (take_msg s t m b) x = (if x = t then map_option (λtc. tc⦇ tcb_msg := m, tcb_badge := b ⦈) (tcbs s x) else tcbs s x)"
  by (cases "tcbs s t") (auto simp: take_msg_def)

lemma send_op_form:
  assumes op: "send_op s t e bd m = Some s1"
  shows "tstate s t = Some Running ∧ (∃ep. eps s e = Some ep ∧
     ((∃r rs. recv_head ep = Some (r, rs) ∧ s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈)
    ∨ (recv_head ep = None ∧ s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈)))"
proof -
  have g: "tstate s t = Some Running" using op by (auto simp: send_op_def split: if_splits)
  from op g obtain ep where ep: "eps s e = Some ep" by (auto simp: send_op_def split: option.splits)
  show ?thesis
  proof (cases "recv_head ep")
    case (Some p)
    obtain r rs where p: "p = (r, rs)" by (cases p)
    have "s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈" using op g ep Some p by (simp add: send_op_def)
    with g ep Some p show ?thesis by blast
  next
    case None
    have "s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈"
      using op g ep None by (simp add: send_op_def)
    with g ep None show ?thesis by blast
  qed
qed

lemma recv_op_form:
  assumes op: "recv_op s t e = Some s1"
  shows "tstate s t = Some Running ∧ (∃ep. eps s e = Some ep ∧
     ((∃x xs xc. send_head ep = Some (x, xs) ∧ tcbs s x = Some xc ∧
          s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈)
    ∨ (send_head ep = None ∧ s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈)))"
proof -
  have g: "tstate s t = Some Running" using op by (auto simp: recv_op_def split: if_splits)
  from op g obtain ep where ep: "eps s e = Some ep" by (auto simp: recv_op_def split: option.splits)
  show ?thesis
  proof (cases "send_head ep")
    case (Some p)
    obtain x xs where p: "p = (x, xs)" by (cases p)
    from op g ep Some p obtain xc where xc: "tcbs s x = Some xc" by (auto simp: recv_op_def split: option.splits)
    have "s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈"
      using op g ep Some p xc by (simp add: recv_op_def)
    with g ep Some p xc show ?thesis by blast
  next
    case None
    have "s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈"
      using op g ep None by (simp add: recv_op_def)
    with g ep None show ?thesis by blast
  qed
qed

lemma wait_op_form:
  assumes op: "wait_op s t n = Some s1"
  shows "tstate s t = Some Running ∧ (∃nf. ntfns s n = Some nf ∧
     ((∃b. nf = ActiveNtfn b ∧ s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈)
    ∨ ((∀b. nf ≠ ActiveNtfn b) ∧ s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈)))"
proof -
  have g: "tstate s t = Some Running" using op by (auto simp: wait_op_def split: if_splits)
  from op g obtain nf where nf: "ntfns s n = Some nf" by (auto simp: wait_op_def split: option.splits)
  show ?thesis
  proof (cases "∃b. nf = ActiveNtfn b")
    case True
    then obtain b where "nf = ActiveNtfn b" by blast
    with op g nf have "s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈" by (simp add: wait_op_def)
    with g nf ‹nf = ActiveNtfn b› show ?thesis by blast
  next
    case False
    then have "s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈"
      using op g nf by (cases nf) (auto simp: wait_op_def)
    with g nf False show ?thesis by blast
  qed
qed

lemma send_frame:
  assumes op: "send_op s t e bd m = Some s1" shows "ipc_frame s s1" "ntfns s1 = ntfns s"
  using send_op_form[OF op] by (auto simp: ipc_frame_def)

lemma recv_frame:
  assumes op: "recv_op s t e = Some s1" shows "ipc_frame s s1" "ntfns s1 = ntfns s"
  using recv_op_form[OF op] by (auto simp: ipc_frame_def)

lemma wait_frame:
  assumes op: "wait_op s t n = Some s1" shows "ipc_frame s s1" "eps s1 = eps s"
  using wait_op_form[OF op] by (auto simp: ipc_frame_def)

section ‹Equal inputs give equal updated records›

lemma upd_eq: "a = b ⟹ (if c then map_option f a else a) = (if c then map_option f b else b)" by simp

lemma wake_eq:
  assumes h: "tcbs s x = tcbs s' x" shows "tcbs (wake s r m b) x = tcbs (wake s' r m b) x"
  by (simp only: tcbs_wake) (rule upd_eq[OF h])
lemma block_eq:
  assumes h: "tcbs s x = tcbs s' x" shows "tcbs (block s r st m b) x = tcbs (block s' r st m b) x"
  by (simp only: tcbs_block) (rule upd_eq[OF h])
lemma take_eq:
  assumes h: "tcbs s x = tcbs s' x" shows "tcbs (take_msg s r m b) x = tcbs (take_msg s' r m b) x"
  by (simp only: tcbs_take) (rule upd_eq[OF h])
lemma setst_eq:
  assumes h: "tcbs s x = tcbs s' x" shows "tcbs (set_state s r st) x = tcbs (set_state s' r st) x"
  by (simp only: tcbs_set_state) (rule upd_eq[OF h])

section ‹What each operation touches›

lemma send_touch:
  assumes op: "send_op s t e bd m = Some s1"
  shows "tcbs s1 x ≠ tcbs s x ⟹ x = t ∨ x ∈ set (recvq s e)"
    and "eps s1 x ≠ eps s x ⟹ x = e"
proof -
  from send_op_form[OF op] obtain ep where ep: "eps s e = Some ep"
    and d: "(∃r rs. recv_head ep = Some (r, rs) ∧ s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈)
          ∨ (recv_head ep = None ∧ s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈)" by blast
  from d show "tcbs s1 x ≠ tcbs s x ⟹ x = t ∨ x ∈ set (recvq s e)"
  proof
    assume "∃r rs. recv_head ep = Some (r, rs) ∧ s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈"
    then obtain r rs where hd: "recv_head ep = Some (r, rs)" and s1: "s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈" by blast
    from recv_headD[OF hd] ep have "recvq s e = r # rs" by (simp add: recvq_def)
    moreover assume "tcbs s1 x ≠ tcbs s x"
    then have "x = r" by (auto simp: s1 tcbs_wake split: if_splits)
    ultimately show ?thesis by simp
  next
    assume "recv_head ep = None ∧ s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈"
    then have s1: "s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈" by blast
    assume "tcbs s1 x ≠ tcbs s x"
    then have "x = t" by (auto simp: s1 tcbs_block split: if_splits)
    then show ?thesis by simp
  qed
  from d show "eps s1 x ≠ eps s x ⟹ x = e" by (auto split: if_splits)
qed

lemma recv_touch:
  assumes op: "recv_op s t e = Some s1"
  shows "tcbs s1 x ≠ tcbs s x ⟹ x = t ∨ x ∈ set (sendq s e)"
    and "eps s1 x ≠ eps s x ⟹ x = e"
proof -
  from recv_op_form[OF op] obtain ep where ep: "eps s e = Some ep"
    and d: "(∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s x0 = Some xc ∧
          s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈)
          ∨ (send_head ep = None ∧ s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈)" by blast
  from d show "tcbs s1 x ≠ tcbs s x ⟹ x = t ∨ x ∈ set (sendq s e)"
  proof
    assume "∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s x0 = Some xc ∧
          s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈"
    then obtain x0 xs xc where hd: "send_head ep = Some (x0, xs)" and tx: "tcbs s x0 = Some xc"
      and s1: "s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈" by blast
    from send_headD[OF hd] ep have "sendq s e = x0 # xs" by (simp add: sendq_def)
    moreover assume "tcbs s1 x ≠ tcbs s x"
    then have "x = x0 ∨ x = t" by (auto simp: s1 tcbs_set_state tcbs_take split: if_splits)
    ultimately show ?thesis by auto
  next
    assume "send_head ep = None ∧ s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈"
    then have s1: "s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈" by blast
    assume "tcbs s1 x ≠ tcbs s x"
    then have "x = t" by (auto simp: s1 tcbs_set_state split: if_splits)
    then show ?thesis by simp
  qed
  from d show "eps s1 x ≠ eps s x ⟹ x = e" by (auto split: if_splits)
qed

lemma wait_touch:
  assumes op: "wait_op s t n = Some s1"
  shows "tcbs s1 x ≠ tcbs s x ⟹ x = t" and "ntfns s1 x ≠ ntfns s x ⟹ x = n"
proof -
  from wait_op_form[OF op] obtain nf where nf: "ntfns s n = Some nf"
    and d: "(∃b. nf = ActiveNtfn b ∧ s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈)
          ∨ ((∀b. nf ≠ ActiveNtfn b) ∧ s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈)" by blast
  from d show "tcbs s1 x ≠ tcbs s x ⟹ x = t" by (auto simp: tcbs_take tcbs_set_state split: if_splits)
  from d show "ntfns s1 x ≠ ntfns s x ⟹ x = n" by (auto split: if_splits)
qed

section ‹Flow facts›

lemma fe_both:
  assumes "x ∈ pol G a b" "x ∈ {Control, SyncSend, Receive, Wait}"
  shows "fe G a b" "fe G b a"
  using assms unfolding fe_def by auto

lemma send_cap_flows:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = EndpointCap e bd rt" and w: "Write ∈ rt"
  shows "lflow G (lab G t) (lab G e)" "lflow G (lab G e) (lab G t)"
proof -
  have "SyncSend ∈ pol G (lab G t) (lab G e)" using cap_auth_in[OF R ic, of SyncSend e] cp w by simp
  from fe_both[OF this] show "lflow G (lab G t) (lab G e)" "lflow G (lab G e) (lab G t)" by (simp_all add: lflow_step)
qed

lemma recv_cap_flows:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = EndpointCap e bd rt" and w: "Read ∈ rt"
  shows "lflow G (lab G t) (lab G e)" "lflow G (lab G e) (lab G t)"
proof -
  have "Receive ∈ pol G (lab G t) (lab G e)" using cap_auth_in[OF R ic, of Receive e] cp w by simp
  from fe_both[OF this] show "lflow G (lab G t) (lab G e)" "lflow G (lab G e) (lab G t)" by (simp_all add: lflow_step)
qed

lemma wait_cap_flows:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = NotificationCap n bd rt" and w: "Read ∈ rt"
  shows "lflow G (lab G t) (lab G n)" "lflow G (lab G n) (lab G t)"
proof -
  have "Wait ∈ pol G (lab G t) (lab G n)" using cap_auth_in[OF R ic, of Wait n] cp w by simp
  from fe_both[OF this] show "lflow G (lab G t) (lab G n)" "lflow G (lab G n) (lab G t)" by (simp_all add: lflow_step)
qed

lemma recvq_flows:
  assumes R: "pas_refined G s" and x: "x ∈ set (recvq s e)"
  shows "lflow G (lab G e) (lab G x)" "lflow G (lab G x) (lab G e)"
proof -
  have "Receive ∈ pol G (lab G x) (lab G e)" using pas_refinedD(3)[OF R] x unfolding pas_heap_def by blast
  from fe_both[OF this] show "lflow G (lab G e) (lab G x)" "lflow G (lab G x) (lab G e)" by (simp_all add: lflow_step)
qed

lemma sendq_flows:
  assumes R: "pas_refined G s" and x: "x ∈ set (sendq s e)"
  shows "lflow G (lab G e) (lab G x)" "lflow G (lab G x) (lab G e)"
proof -
  have "SyncSend ∈ pol G (lab G x) (lab G e)" using pas_refinedD(3)[OF R] x unfolding pas_heap_def by blast
  from fe_both[OF this] show "lflow G (lab G e) (lab G x)" "lflow G (lab G x) (lab G e)" by (simp_all add: lflow_step)
qed

section ‹Generic local respect and step consistency for operations of this kind›

lemma ni_eq_of_touch:
  assumes nf: "¬ lflow G (lab G t) u" and fr: "ipc_frame s s1"
    and tc: "⋀x. tcbs s1 x ≠ tcbs s x ⟹ lflow G (lab G t) (lab G x)"
    and ep: "⋀x. eps s1 x ≠ eps s x ⟹ lflow G (lab G t) (lab G x)"
    and nt: "⋀x. ntfns s1 x ≠ ntfns s x ⟹ lflow G (lab G t) (lab G x)"
  shows "ni_eq G idl u s s1"
proof (rule ni_eq_intro)
  show "sched_pos s s1" using fr by (simp add: ipc_frame_def sched_pos_def)
next
  have "cur_view G idl u s1 = cur_view G idl u s" using fr by (simp add: ipc_frame_def cur_view_def)
  then show "cur_view G idl u s = cur_view G idl u s1" by simp
next
  fix x assume vx: "lflow G (lab G x) u"
  show "tcbs s x = tcbs s1 x"
  proof (rule ccontr)
    assume "tcbs s x ≠ tcbs s1 x"
    then have "lflow G (lab G t) (lab G x)" by (rule tc[OF not_sym])
    from this vx have "lflow G (lab G t) u" by (rule lflow_trans)
    with nf show False by blast
  qed
next
  fix x assume vx: "lflow G (lab G x) u"
  show "eps s x = eps s1 x"
  proof (rule ccontr)
    assume "eps s x ≠ eps s1 x"
    then have "lflow G (lab G t) (lab G x)" by (rule ep[OF not_sym])
    from this vx have "lflow G (lab G t) u" by (rule lflow_trans)
    with nf show False by blast
  qed
next
  fix x assume vx: "lflow G (lab G x) u"
  show "ntfns s x = ntfns s1 x"
  proof (rule ccontr)
    assume "ntfns s x ≠ ntfns s1 x"
    then have "lflow G (lab G t) (lab G x)" by (rule nt[OF not_sym])
    from this vx have "lflow G (lab G t) u" by (rule lflow_trans)
    with nf show False by blast
  qed
next
  fix x assume "lflow G (lab G x) u" then show "cnodes s x = cnodes s1 x" using fr by (simp add: ipc_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "vcpus s x = vcpus s1 x" using fr by (simp add: ipc_frame_def)
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps s sl = caps s1 sl" using fr by (simp add: ipc_frame_def)
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt s sl = cdt s1 sl" using fr by (simp add: ipc_frame_def)
next
  fix i assume "lflow G (ilab G i) u" then show "irq_ntfn s i = irq_ntfn s1 i" using fr by (simp add: ipc_frame_def)
next
  fix i assume "lflow G (ilab G i) u" then show "irq_state s i = irq_state s1 i" using fr by (simp add: ipc_frame_def)
qed

lemma ni_eq_of_pair:
  assumes eu: "ni_eq G idl u s s'" and fr: "ipc_frame s s1" and fr': "ipc_frame s' s1'"
    and tc: "⋀x. lflow G (lab G x) u ⟹ tcbs s1 x = tcbs s1' x"
    and ep: "⋀x. lflow G (lab G x) u ⟹ eps s1 x = eps s1' x"
    and nt: "⋀x. lflow G (lab G x) u ⟹ ntfns s1 x = ntfns s1' x"
  shows "ni_eq G idl u s1 s1'"
proof (rule ni_eq_intro)
  show "sched_pos s1 s1'" using eu fr fr' by (simp add: ipc_frame_def sched_pos_def ni_eq_def)
next
  have a: "cur_view G idl u s1 = cur_view G idl u s" using fr by (simp add: ipc_frame_def cur_view_def)
  have b: "cur_view G idl u s1' = cur_view G idl u s'" using fr' by (simp add: ipc_frame_def cur_view_def)
  show "cur_view G idl u s1 = cur_view G idl u s1'" using ni_eqD(2)[OF eu] a b by simp
next
  fix x assume "lflow G (lab G x) u" then show "tcbs s1 x = tcbs s1' x" by (rule tc)
next
  fix x assume "lflow G (lab G x) u" then show "eps s1 x = eps s1' x" by (rule ep)
next
  fix x assume "lflow G (lab G x) u" then show "ntfns s1 x = ntfns s1' x" by (rule nt)
next
  fix x assume "lflow G (lab G x) u" then show "cnodes s1 x = cnodes s1' x"
    using ni_eqD(6)[OF eu] fr fr' by (simp add: ipc_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "vcpus s1 x = vcpus s1' x"
    using ni_eqD(7)[OF eu] fr fr' by (simp add: ipc_frame_def)
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps s1 sl = caps s1' sl"
    using ni_eqD(8)[OF eu] fr fr' by (simp add: ipc_frame_def)
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt s1 sl = cdt s1' sl"
    using ni_eqD(9)[OF eu] fr fr' by (simp add: ipc_frame_def)
next
  fix i assume "lflow G (ilab G i) u" then show "irq_ntfn s1 i = irq_ntfn s1' i"
    using ni_eqD(10)[OF eu] fr fr' by (simp add: ipc_frame_def)
next
  fix i assume "lflow G (ilab G i) u" then show "irq_state s1 i = irq_state s1' i"
    using ni_eqD(11)[OF eu] fr fr' by (simp add: ipc_frame_def)
qed

section ‹The invocation guard transfers between equivalent states›

lemma guard_transfer:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and cs: "cur s = t" and ts: "tstate s t = Some Running" and ic: "in_cspace s t sl"
  shows "cur s' = t ∧ tstate s' t = Some Running ∧ in_cspace s' t sl ∧ caps s' sl = caps s sl"
proof -
  have R: "pas_refined G s" and idn: "tcbs s idl = None" using i1 unfolding ni_inv_def by blast+
  have P: "pas_heap G s" using pas_refinedD[OF R] by simp
  have tne: "t ≠ idl" using ts idn by (auto simp: tstate_def)
  have cvs: "cur_view G idl (lab G t) s = Some t" using cs tne by (simp add: cur_view_def)
  have cs': "cur s' = t" using ni_eqD(2)[OF ev] cvs by (auto simp: cur_view_def split: if_splits)
  have tt: "tcbs s t = tcbs s' t" using ni_eqD(3)[OF ev, of t] by simp
  have ts': "tstate s' t = Some Running" using ts tt by (simp add: tstate_def)
  have ic': "in_cspace s' t sl" by (rule in_cspace_transfer[OF R P ev ic])
  have vis: "lflow G (lab G (fst sl)) (lab G t)" by (rule slot_visible_to_actor[OF R ic])
  have cp': "caps s' sl = caps s sl" using ni_eqD(8)[OF ev vis] by simp
  show ?thesis using cs' ts' ic' cp' by blast
qed

end

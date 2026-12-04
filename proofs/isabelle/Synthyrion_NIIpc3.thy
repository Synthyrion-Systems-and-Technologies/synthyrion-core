(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: receive and wait -- transfer, local respect, step consistency,
   invariant preservation. *)
theory Synthyrion_NIIpc3
  imports Synthyrion_NIIpc2
begin

section ‹Receive›

lemma recv_op_ex:
  assumes ts: "tstate s t = Some Running" and ep: "eps s e = Some ep"
    and hd: "send_head ep = None ∨ (∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s x0 = Some xc)"
  shows "∃s1. recv_op s t e = Some s1"
  using ts ep hd by (auto simp: recv_op_def split: option.splits)

lemma recv_step_transfer:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and st: "step s t (OpRecv sl) = Some s1"
  shows "∃e bd rt s1'. caps s sl = EndpointCap e bd rt ∧ Read ∈ rt ∧ recv_op s t e = Some s1
            ∧ recv_op s' t e = Some s1' ∧ step s' t (OpRecv sl) = Some s1'"
proof -
  have R: "pas_refined G s" using i1 unfolding ni_inv_def by blast
  from recv_step_form[OF st] obtain e bd rt where cs: "cur s = t" and ts: "tstate s t = Some Running"
    and ic: "in_cspace s t sl" and cp: "caps s sl = EndpointCap e bd rt" and w: "Read ∈ rt"
    and op: "recv_op s t e = Some s1" by blast
  from guard_transfer[OF i1 i2 ev cs ts ic] have cs': "cur s' = t" and ts': "tstate s' t = Some Running"
    and ic': "in_cspace s' t sl" and cp0: "caps s' sl = caps s sl" by blast+
  have cp': "caps s' sl = EndpointCap e bd rt" using cp0 cp by simp
  have fl2: "lflow G (lab G e) (lab G t)" by (rule recv_cap_flows(2)[OF R ic cp w])
  have en: "eps s e = eps s' e" using ni_eqD(4)[OF ev fl2] .
  from recv_op_form[OF op] obtain ep where ep: "eps s e = Some ep"
    and d: "(∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s x0 = Some xc ∧ s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈)
          ∨ (send_head ep = None ∧ s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈)" by blast
  have ep': "eps s' e = Some ep" using ep en by simp
  have hd': "send_head ep = None ∨ (∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s' x0 = Some xc)"
    using d
  proof (elim disjE exE conjE)
    fix x0 xs xc assume hd: "send_head ep = Some (x0, xs)" and tx: "tcbs s x0 = Some xc"
    from send_headD[OF hd] ep have sqs: "sendq s e = x0 # xs" by (simp add: sendq_def)
    then have "x0 ∈ set (sendq s e)" by simp
    from sendq_flows(2)[OF R this] fl2 have "lflow G (lab G x0) (lab G t)" by (rule lflow_trans)
    then have "tcbs s x0 = tcbs s' x0" by (rule ni_eqD(3)[OF ev])
    with tx hd show ?thesis by auto
  next
    assume "send_head ep = None" then show ?thesis by simp
  qed
  from recv_op_ex[OF ts' ep' hd'] obtain s1' where op': "recv_op s' t e = Some s1'" by blast
  have "step s' t (OpRecv sl) = Some s1'" using cs' ts' ic' cp' w op' by (simp add: step_def)
  with cp w op op' show ?thesis by blast
qed

lemma recv_pair:
  assumes en: "eps s e = eps s' e" and qv: "⋀y. y ∈ set (sendq s e) ⟹ tcbs s y = tcbs s' y"
    and op: "recv_op s t e = Some s1" and op': "recv_op s' t e = Some s1'"
    and ex: "tcbs s x = tcbs s' x" and ex2: "eps s x = eps s' x"
  shows "tcbs s1 x = tcbs s1' x" "eps s1 x = eps s1' x"
proof -
  from recv_op_form[OF op] obtain ep where ep: "eps s e = Some ep"
    and d: "(∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s x0 = Some xc ∧ s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈)
          ∨ (send_head ep = None ∧ s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈)" by blast
  from recv_op_form[OF op'] obtain ep' where ep': "eps s' e = Some ep'"
    and d': "(∃x0 xs xc. send_head ep' = Some (x0, xs) ∧ tcbs s' x0 = Some xc ∧ s1' = (set_state (take_msg s' t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s')(e ↦ mk_send xs) ⦈)
          ∨ (send_head ep' = None ∧ s1' = (set_state s' t (BlockedRecv e))⦇ eps := (eps s')(e ↦ RecvEP (recvq s' e @ [t])) ⦈)" by blast
  from en ep ep' have epe: "ep' = ep" by simp
  have rq: "recvq s' e = recvq s e" using en by (simp add: recvq_def)
  have both: "tcbs s1 x = tcbs s1' x ∧ eps s1 x = eps s1' x"
    using d
  proof (elim disjE exE conjE)
    fix x0 xs xc assume hd: "send_head ep = Some (x0, xs)" and tx: "tcbs s x0 = Some xc"
      and s1: "s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈"
    from d' epe hd obtain x1 xs1 xc1 where hd1: "send_head ep = Some (x1, xs1)" and tx1: "tcbs s' x1 = Some xc1"
      and s1': "s1' = (set_state (take_msg s' t (tcb_msg xc1) (tcb_badge xc1)) x1 Ready)⦇ eps := (eps s')(e ↦ mk_send xs1) ⦈" by auto
    from hd hd1 have e1: "x1 = x0" "xs1 = xs" by simp_all
    from send_headD[OF hd] ep have sq: "sendq s e = x0 # xs" by (simp add: sendq_def)
    have "tcbs s x0 = tcbs s' x0" by (rule qv) (simp add: sq)
    with tx tx1 e1 have "xc1 = xc" by simp
    with s1' e1 have s1'': "s1' = (set_state (take_msg s' t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s')(e ↦ mk_send xs) ⦈" by simp
    have t1: "tcbs s1 x = tcbs s1' x" using setst_eq[OF take_eq[OF ex, of t "tcb_msg xc" "tcb_badge xc"], of x0 Ready] by (simp add: s1 s1'')
    have t2: "eps s1 x = eps s1' x" using ex2 en by (simp add: s1 s1'')
    from t1 t2 show ?thesis by blast
  next
    assume hd: "send_head ep = None" and s1: "s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈"
    from d' epe hd have s1': "s1' = (set_state s' t (BlockedRecv e))⦇ eps := (eps s')(e ↦ RecvEP (recvq s' e @ [t])) ⦈" by auto
    have t1: "tcbs s1 x = tcbs s1' x" using setst_eq[OF ex, of t "BlockedRecv e"] by (simp add: s1 s1')
    have t2: "eps s1 x = eps s1' x" using ex2 en rq by (simp add: s1 s1')
    from t1 t2 show ?thesis by blast
  qed
  from both show "tcbs s1 x = tcbs s1' x" "eps s1 x = eps s1' x" by blast+
qed

lemma local_respect_recv:
  assumes inv: "ni_inv G idl s" and nf: "¬ lflow G (lab G t) u"
  shows "ni_eq G idl u s (ni_step G idl s (NRecv t sl))"
proof (cases "∃s1. lab G t = cur_dom s ∧ step s t (OpRecv sl) = Some s1")
  case False
  then have "ni_step G idl s (NRecv t sl) = s" by (auto simp: ni_step_def split: if_splits option.splits)
  then show ?thesis by (simp add: ni_eq_refl)
next
  case True
  then obtain s1 where g: "lab G t = cur_dom s" and st: "step s t (OpRecv sl) = Some s1" by blast
  have n1: "ni_step G idl s (NRecv t sl) = s1" using g st by (simp add: ni_step_def)
  have R: "pas_refined G s" using inv unfolding ni_inv_def by blast
  from recv_step_form[OF st] obtain e bd rt where ic: "in_cspace s t sl" and cp: "caps s sl = EndpointCap e bd rt"
    and w: "Read ∈ rt" and op: "recv_op s t e = Some s1" by blast
  have fl: "lflow G (lab G t) (lab G e)" by (rule recv_cap_flows(1)[OF R ic cp w])
  show ?thesis unfolding n1
  proof (rule ni_eq_of_touch[OF nf recv_frame(1)[OF op]])
    fix x assume "tcbs s1 x ≠ tcbs s x"
    from recv_touch(1)[OF op this] show "lflow G (lab G t) (lab G x)"
    proof
      assume "x = t" then show ?thesis by simp
    next
      assume "x ∈ set (sendq s e)"
      from fl sendq_flows(1)[OF R this] show ?thesis by (rule lflow_trans)
    qed
  next
    fix x assume "eps s1 x ≠ eps s x"
    then have "x = e" by (rule recv_touch(2)[OF op])
    with fl show "lflow G (lab G t) (lab G x)" by simp
  next
    fix x assume "ntfns s1 x ≠ ntfns s x" then show "lflow G (lab G t) (lab G x)" by (simp add: recv_frame(2)[OF op])
  qed
qed

lemma step_consistency_recv:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'"
    and ev: "ni_eq G idl (lab G t) s s'" and eu: "ni_eq G idl u s s'"
  shows "ni_eq G idl u (ni_step G idl s (NRecv t sl)) (ni_step G idl s' (NRecv t sl))"
proof -
  have sp: "cur_dom s = cur_dom s'" using eu unfolding ni_eq_def sched_pos_def by blast
  have ev': "ni_eq G idl (lab G t) s' s" by (rule ni_eq_sym[OF ev])
  show ?thesis
  proof (cases "lab G t = cur_dom s")
    case False
    then have "lab G t ≠ cur_dom s'" using sp by simp
    with False have "ni_step G idl s (NRecv t sl) = s" "ni_step G idl s' (NRecv t sl) = s'"
      by (simp_all add: ni_step_def)
    then show ?thesis using eu by simp
  next
    case g: True
    have g': "lab G t = cur_dom s'" using g sp by simp
    show ?thesis
    proof (cases "∃s1. step s t (OpRecv sl) = Some s1")
      case False
      then have st: "step s t (OpRecv sl) = None" by simp
      have st': "step s' t (OpRecv sl) = None"
      proof (rule ccontr)
        assume "step s' t (OpRecv sl) ≠ None"
        then obtain s1' where "step s' t (OpRecv sl) = Some s1'" by blast
        from recv_step_transfer[OF i2 i1 ev' this] obtain e bd rt s1 where "step s t (OpRecv sl) = Some s1" by blast
        with False show False by blast
      qed
      have "ni_step G idl s (NRecv t sl) = s" "ni_step G idl s' (NRecv t sl) = s'"
        using st st' g g' by (simp_all add: ni_step_def)
      then show ?thesis using eu by simp
    next
      case True
      then obtain s1 where st: "step s t (OpRecv sl) = Some s1" by blast
      from recv_step_transfer[OF i1 i2 ev st] obtain e bd rt s1' where cp: "caps s sl = EndpointCap e bd rt" and w: "Read ∈ rt"
        and op: "recv_op s t e = Some s1" and op': "recv_op s' t e = Some s1'"
        and st': "step s' t (OpRecv sl) = Some s1'" by blast
      have R: "pas_refined G s" using i1 unfolding ni_inv_def by blast
      from recv_step_form[OF st] have ic: "in_cspace s t sl" using cp by blast
      have fl2: "lflow G (lab G e) (lab G t)" by (rule recv_cap_flows(2)[OF R ic cp w])
      have en: "eps s e = eps s' e" using ni_eqD(4)[OF ev fl2] .
      have qv: "⋀y. y ∈ set (sendq s e) ⟹ tcbs s y = tcbs s' y"
      proof -
        fix y assume "y ∈ set (sendq s e)"
        from sendq_flows(2)[OF R this] fl2 have "lflow G (lab G y) (lab G t)" by (rule lflow_trans)
        then show "tcbs s y = tcbs s' y" by (rule ni_eqD(3)[OF ev])
      qed
      have n1: "ni_step G idl s (NRecv t sl) = s1" using g st by (simp add: ni_step_def)
      have n2: "ni_step G idl s' (NRecv t sl) = s1'" using g' st' by (simp add: ni_step_def)
      show ?thesis unfolding n1 n2
      proof (rule ni_eq_of_pair[OF eu recv_frame(1)[OF op] recv_frame(1)[OF op']])
        fix x assume vx: "lflow G (lab G x) u"
        show "tcbs s1 x = tcbs s1' x" by (rule recv_pair(1)[OF en qv op op' ni_eqD(3)[OF eu vx] ni_eqD(4)[OF eu vx]])
        show "eps s1 x = eps s1' x" by (rule recv_pair(2)[OF en qv op op' ni_eqD(3)[OF eu vx] ni_eqD(4)[OF eu vx]])
        show "ntfns s1 x = ntfns s1' x" using ni_eqD(5)[OF eu vx] by (simp add: recv_frame(2)[OF op] recv_frame(2)[OF op'])
      qed
    qed
  qed
qed

lemma ni_inv_recv:
  assumes inv: "ni_inv G idl s" and st: "step s t (OpRecv sl) = Some s1"
  shows "ni_inv G idl s1"
proof -
  from recv_step_form[OF st] obtain e bd rt where op: "recv_op s t e = Some s1" by blast
  have au: "authorised G s t (OpRecv sl)" by (simp add: authorised_def)
  show ?thesis by (rule ni_inv_ipc[OF inv st au recv_frame(1)[OF op] recv_ipc_only[OF op]])
qed

section ‹Wait›

lemma wait_step_transfer:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and st: "step s t (OpWait sl) = Some s1"
  shows "∃n bd rt s1'. caps s sl = NotificationCap n bd rt ∧ Read ∈ rt ∧ wait_op s t n = Some s1
            ∧ wait_op s' t n = Some s1' ∧ step s' t (OpWait sl) = Some s1'"
proof -
  from wait_step_form[OF st] obtain n bd rt where cs: "cur s = t" and ts: "tstate s t = Some Running"
    and ic: "in_cspace s t sl" and cp: "caps s sl = NotificationCap n bd rt" and w: "Read ∈ rt"
    and op: "wait_op s t n = Some s1" by blast
  from guard_transfer[OF i1 i2 ev cs ts ic] have cs': "cur s' = t" and ts': "tstate s' t = Some Running"
    and ic': "in_cspace s' t sl" and cp0: "caps s' sl = caps s sl" by blast+
  have cp': "caps s' sl = NotificationCap n bd rt" using cp0 cp by simp
  have ic2: "inv_caps s'" using i2 unfolding ni_inv_def by blast
  have "cap_valid s' (caps s' sl)" using inv_capsD(4)[OF ic2] .
  then have nn: "ntfns s' n ≠ None" using cp' by simp
  from wait_op_total[OF ts' nn] obtain s1' where op': "wait_op s' t n = Some s1'" by blast
  have "step s' t (OpWait sl) = Some s1'" using cs' ts' ic' cp' w op' by (simp add: step_def)
  with cp w op op' show ?thesis by blast
qed

lemma wait_pair:
  assumes en: "ntfns s n = ntfns s' n" and op: "wait_op s t n = Some s1" and op': "wait_op s' t n = Some s1'"
    and ex: "tcbs s x = tcbs s' x" and ex2: "ntfns s x = ntfns s' x"
  shows "tcbs s1 x = tcbs s1' x" "ntfns s1 x = ntfns s1' x"
proof -
  from wait_op_form[OF op] obtain nf where nf: "ntfns s n = Some nf"
    and d: "(∃b. nf = ActiveNtfn b ∧ s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈)
          ∨ ((∀b. nf ≠ ActiveNtfn b) ∧ s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈)" by blast
  from wait_op_form[OF op'] obtain nf' where nf': "ntfns s' n = Some nf'"
    and d': "(∃b. nf' = ActiveNtfn b ∧ s1' = (take_msg s' t 0 b)⦇ ntfns := (ntfns s')(n ↦ IdleNtfn) ⦈)
          ∨ ((∀b. nf' ≠ ActiveNtfn b) ∧ s1' = (set_state s' t (BlockedNtfn n))⦇ ntfns := (ntfns s')(n ↦ WaitNtfn (ntfq s' n @ [t])) ⦈)" by blast
  from en nf nf' have nfe: "nf' = nf" by simp
  have nq: "ntfq s' n = ntfq s n" using en by (simp add: ntfq_def)
  have both: "tcbs s1 x = tcbs s1' x ∧ ntfns s1 x = ntfns s1' x"
    using d
  proof (elim disjE exE conjE)
    fix b assume eq: "nf = ActiveNtfn b" and s1: "s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈"
    from d' nfe eq obtain b2 where s1': "s1' = (take_msg s' t 0 b2)⦇ ntfns := (ntfns s')(n ↦ IdleNtfn) ⦈" and "ActiveNtfn b2 = ActiveNtfn b"
      by auto
    then have "b2 = b" by simp
    with s1' have s1'': "s1' = (take_msg s' t 0 b)⦇ ntfns := (ntfns s')(n ↦ IdleNtfn) ⦈" by simp
    have t1: "tcbs s1 x = tcbs s1' x" using take_eq[OF ex, of t 0 b] by (simp add: s1 s1'')
    have t2: "ntfns s1 x = ntfns s1' x" using ex2 en by (simp add: s1 s1'')
    from t1 t2 show ?thesis by blast
  next
    assume nb: "∀b. nf ≠ ActiveNtfn b" and s1: "s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈"
    from d' nfe nb have s1': "s1' = (set_state s' t (BlockedNtfn n))⦇ ntfns := (ntfns s')(n ↦ WaitNtfn (ntfq s' n @ [t])) ⦈" by auto
    have t1: "tcbs s1 x = tcbs s1' x" using setst_eq[OF ex, of t "BlockedNtfn n"] by (simp add: s1 s1')
    have t2: "ntfns s1 x = ntfns s1' x" using ex2 en nq by (simp add: s1 s1')
    from t1 t2 show ?thesis by blast
  qed
  from both show "tcbs s1 x = tcbs s1' x" "ntfns s1 x = ntfns s1' x" by blast+
qed

lemma local_respect_wait:
  assumes inv: "ni_inv G idl s" and nf: "¬ lflow G (lab G t) u"
  shows "ni_eq G idl u s (ni_step G idl s (NWait t sl))"
proof (cases "∃s1. lab G t = cur_dom s ∧ step s t (OpWait sl) = Some s1")
  case False
  then have "ni_step G idl s (NWait t sl) = s" by (auto simp: ni_step_def split: if_splits option.splits)
  then show ?thesis by (simp add: ni_eq_refl)
next
  case True
  then obtain s1 where g: "lab G t = cur_dom s" and st: "step s t (OpWait sl) = Some s1" by blast
  have n1: "ni_step G idl s (NWait t sl) = s1" using g st by (simp add: ni_step_def)
  have R: "pas_refined G s" using inv unfolding ni_inv_def by blast
  from wait_step_form[OF st] obtain n bd rt where ic: "in_cspace s t sl" and cp: "caps s sl = NotificationCap n bd rt"
    and w: "Read ∈ rt" and op: "wait_op s t n = Some s1" by blast
  have fl: "lflow G (lab G t) (lab G n)" by (rule wait_cap_flows(1)[OF R ic cp w])
  show ?thesis unfolding n1
  proof (rule ni_eq_of_touch[OF nf wait_frame(1)[OF op]])
    fix x assume "tcbs s1 x ≠ tcbs s x"
    then have "x = t" by (rule wait_touch(1)[OF op])
    then show "lflow G (lab G t) (lab G x)" by simp
  next
    fix x assume "eps s1 x ≠ eps s x" then show "lflow G (lab G t) (lab G x)" by (simp add: wait_frame(2)[OF op])
  next
    fix x assume "ntfns s1 x ≠ ntfns s x"
    then have "x = n" by (rule wait_touch(2)[OF op])
    with fl show "lflow G (lab G t) (lab G x)" by simp
  qed
qed

lemma step_consistency_wait:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'"
    and ev: "ni_eq G idl (lab G t) s s'" and eu: "ni_eq G idl u s s'"
  shows "ni_eq G idl u (ni_step G idl s (NWait t sl)) (ni_step G idl s' (NWait t sl))"
proof -
  have sp: "cur_dom s = cur_dom s'" using eu unfolding ni_eq_def sched_pos_def by blast
  have ev': "ni_eq G idl (lab G t) s' s" by (rule ni_eq_sym[OF ev])
  show ?thesis
  proof (cases "lab G t = cur_dom s")
    case False
    then have "lab G t ≠ cur_dom s'" using sp by simp
    with False have "ni_step G idl s (NWait t sl) = s" "ni_step G idl s' (NWait t sl) = s'"
      by (simp_all add: ni_step_def)
    then show ?thesis using eu by simp
  next
    case g: True
    have g': "lab G t = cur_dom s'" using g sp by simp
    show ?thesis
    proof (cases "∃s1. step s t (OpWait sl) = Some s1")
      case False
      then have st: "step s t (OpWait sl) = None" by simp
      have st': "step s' t (OpWait sl) = None"
      proof (rule ccontr)
        assume "step s' t (OpWait sl) ≠ None"
        then obtain s1' where "step s' t (OpWait sl) = Some s1'" by blast
        from wait_step_transfer[OF i2 i1 ev' this] obtain n bd rt s1 where "step s t (OpWait sl) = Some s1" by blast
        with False show False by blast
      qed
      have "ni_step G idl s (NWait t sl) = s" "ni_step G idl s' (NWait t sl) = s'"
        using st st' g g' by (simp_all add: ni_step_def)
      then show ?thesis using eu by simp
    next
      case True
      then obtain s1 where st: "step s t (OpWait sl) = Some s1" by blast
      from wait_step_transfer[OF i1 i2 ev st] obtain n bd rt s1' where cp: "caps s sl = NotificationCap n bd rt" and w: "Read ∈ rt"
        and op: "wait_op s t n = Some s1" and op': "wait_op s' t n = Some s1'"
        and st': "step s' t (OpWait sl) = Some s1'" by blast
      have R: "pas_refined G s" using i1 unfolding ni_inv_def by blast
      from wait_step_form[OF st] have ic: "in_cspace s t sl" using cp by blast
      have fl2: "lflow G (lab G n) (lab G t)" by (rule wait_cap_flows(2)[OF R ic cp w])
      have en: "ntfns s n = ntfns s' n" using ni_eqD(5)[OF ev fl2] .
      have n1: "ni_step G idl s (NWait t sl) = s1" using g st by (simp add: ni_step_def)
      have n2: "ni_step G idl s' (NWait t sl) = s1'" using g' st' by (simp add: ni_step_def)
      show ?thesis unfolding n1 n2
      proof (rule ni_eq_of_pair[OF eu wait_frame(1)[OF op] wait_frame(1)[OF op']])
        fix x assume vx: "lflow G (lab G x) u"
        show "tcbs s1 x = tcbs s1' x" by (rule wait_pair(1)[OF en op op' ni_eqD(3)[OF eu vx] ni_eqD(5)[OF eu vx]])
        show "ntfns s1 x = ntfns s1' x" by (rule wait_pair(2)[OF en op op' ni_eqD(3)[OF eu vx] ni_eqD(5)[OF eu vx]])
        show "eps s1 x = eps s1' x" using ni_eqD(4)[OF eu vx] by (simp add: wait_frame(2)[OF op] wait_frame(2)[OF op'])
      qed
    qed
  qed
qed

lemma ni_inv_wait:
  assumes inv: "ni_inv G idl s" and st: "step s t (OpWait sl) = Some s1"
  shows "ni_inv G idl s1"
proof -
  from wait_step_form[OF st] obtain n bd rt where op: "wait_op s t n = Some s1" by blast
  have au: "authorised G s t (OpWait sl)" by (simp add: authorised_def)
  show ?thesis by (rule ni_inv_ipc[OF inv st au wait_frame(1)[OF op] wait_ipc_only[OF op]])
qed

end

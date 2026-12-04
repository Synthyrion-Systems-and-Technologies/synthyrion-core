(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: transfer of the invocation between equivalent states, local respect,
   step consistency and invariant preservation for send, receive and wait. *)
theory Synthyrion_NIIpc2
  imports Synthyrion_NIIpc
begin

section ‹Step forms›

lemma send_step_form:
  assumes st: "step s t (OpSend sl m) = Some s1"
  shows "cur s = t ∧ tstate s t = Some Running ∧
         (∃e bd rt. in_cspace s t sl ∧ caps s sl = EndpointCap e bd rt ∧ Write ∈ rt ∧ send_op s t e bd m = Some s1)"
proof -
  have g: "cur s = t ∧ tstate s t = Some Running" using st by (auto simp: step_def split: if_splits)
  from step_forms(1)[OF st] show ?thesis using g by blast
qed

lemma recv_step_form:
  assumes st: "step s t (OpRecv sl) = Some s1"
  shows "cur s = t ∧ tstate s t = Some Running ∧
         (∃e bd rt. in_cspace s t sl ∧ caps s sl = EndpointCap e bd rt ∧ Read ∈ rt ∧ recv_op s t e = Some s1)"
proof -
  have g: "cur s = t ∧ tstate s t = Some Running" using st by (auto simp: step_def split: if_splits)
  from step_forms(2)[OF st] show ?thesis using g by blast
qed

lemma wait_step_form:
  assumes st: "step s t (OpWait sl) = Some s1"
  shows "cur s = t ∧ tstate s t = Some Running ∧
         (∃n bd rt. in_cspace s t sl ∧ caps s sl = NotificationCap n bd rt ∧ Read ∈ rt ∧ wait_op s t n = Some s1)"
proof -
  have g: "cur s = t ∧ tstate s t = Some Running" using st by (auto simp: step_def split: if_splits)
  from step_forms(4)[OF st] show ?thesis using g by blast
qed

lemma send_op_total:
  "tstate s t = Some Running ⟹ eps s e ≠ None ⟹ ∃s1. send_op s t e bd m = Some s1"
  by (auto simp: send_op_def split: option.splits)

lemma wait_op_total:
  "tstate s t = Some Running ⟹ ntfns s n ≠ None ⟹ ∃s1. wait_op s t n = Some s1"
  by (auto simp: wait_op_def split: option.splits ntfn.splits)

section ‹ipc_only and the invariant›

lemma send_ipc_only: "send_op s t e bd m = Some s1 ⟹ ipc_only s s1 x"
  using send_op_form[of s t e bd m s1]
  by (auto simp: ipc_only_def intro: wake_ipc_only block_ipc_only)
     (metis ipc_only_def wake_ipc_only block_ipc_only select_convs(1) surjective update_convs(1))+

lemma recv_ipc_only: "recv_op s t e = Some s1 ⟹ ipc_only s s1 x"
proof -
  assume op: "recv_op s t e = Some s1"
  from recv_op_form[OF op] obtain ep where d:
    "(∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s x0 = Some xc ∧
        s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈)
     ∨ (send_head ep = None ∧ s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈)" by blast
  from d show ?thesis
  proof
    assume "∃x0 xs xc. send_head ep = Some (x0, xs) ∧ tcbs s x0 = Some xc ∧
        s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈"
    then obtain x0 xs xc where tx: "tcbs s x0 = Some xc" and s1: "s1 = (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready)⦇ eps := (eps s)(e ↦ mk_send xs) ⦈" by blast
    have "ipc_only s (set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x0 Ready) x"
      by (rule ipc_only_trans[OF take_ipc_only setst_ipc_only])
    then show ?thesis using s1 by (simp add: ipc_only_def)
  next
    assume "send_head ep = None ∧ s1 = (set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈"
    then show ?thesis using setst_ipc_only[of s t "BlockedRecv e" x] by (simp add: ipc_only_def)
  qed
qed

lemma wait_ipc_only: "wait_op s t n = Some s1 ⟹ ipc_only s s1 x"
proof -
  assume op: "wait_op s t n = Some s1"
  from wait_op_form[OF op] obtain nf where d:
    "(∃b. nf = ActiveNtfn b ∧ s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈)
     ∨ ((∀b. nf ≠ ActiveNtfn b) ∧ s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈)" by blast
  from d show ?thesis
  proof
    assume "∃b. nf = ActiveNtfn b ∧ s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈"
    then obtain b where s1: "s1 = (take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈" by blast
    show ?thesis using take_ipc_only[of s t 0 b x] by (simp add: s1 ipc_only_def)
  next
    assume "(∀b. nf ≠ ActiveNtfn b) ∧ s1 = (set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈"
    then show ?thesis using setst_ipc_only[of s t "BlockedNtfn n" x] by (simp add: ipc_only_def)
  qed
qed

lemma ni_inv_ipc:
  assumes inv: "ni_inv G idl s" and st: "step s t oper = Some s1" and au: "authorised G s t oper"
    and fr: "ipc_frame s s1" and io: "⋀x. ipc_only s s1 x"
  shows "ni_inv G idl s1"
proof -
  have ic: "inv_caps s" and R: "pas_refined G s"
    and dm: "⋀x tc. tcbs s x = Some tc ⟹ tcb_dom tc = lab G x" and co: "cur s = idl ∨ lab G (cur s) = cur_dom s"
    and idn: "tcbs s idl = None" using inv unfolding ni_inv_def by blast+
  have ic1: "inv_caps s1" by (rule step_inv_caps[OF ic st])
  have R1: "pas_refined G s1" using step_integrity[OF ic R au st] by blast
  have dm1: "⋀x tc. tcbs s1 x = Some tc ⟹ tcb_dom tc = lab G x"
  proof -
    fix x tc assume h: "tcbs s1 x = Some tc"
    from io[of x] show "tcb_dom tc = lab G x"
    proof (unfold ipc_only_def, elim disjE exE conjE)
      assume "tcbs s x = tcbs s1 x" with h dm show ?thesis by simp
    next
      fix tc0 tc1 assume a1: "tcbs s x = Some tc0" and a2: "tcbs s1 x = Some tc1"
        and a3: "tc1 = tc0⦇ tcb_state := tcb_state tc1, tcb_msg := tcb_msg tc1, tcb_badge := tcb_badge tc1 ⦈"
      from h a2 have e: "tc1 = tc" by simp
      with a3 have "tc = tc0⦇ tcb_state := tcb_state tc1, tcb_msg := tcb_msg tc1, tcb_badge := tcb_badge tc1 ⦈" by simp
      then have "tcb_dom tc = tcb_dom tc0" by simp
      with dm[OF a1] show ?thesis by simp
    qed
  qed
  have idn1: "tcbs s1 idl = None" using io[of idl] idn unfolding ipc_only_def by auto
  show ?thesis unfolding ni_inv_def using ic1 R1 dm1 idn1 co fr by (simp add: ipc_frame_def)
qed

section ‹Send›

lemma send_step_transfer:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and st: "step s t (OpSend sl m) = Some s1"
  shows "∃e bd rt s1'. caps s sl = EndpointCap e bd rt ∧ Write ∈ rt ∧ send_op s t e bd m = Some s1
            ∧ send_op s' t e bd m = Some s1' ∧ step s' t (OpSend sl m) = Some s1'"
proof -
  from send_step_form[OF st] obtain e bd rt where cs: "cur s = t" and ts: "tstate s t = Some Running"
    and ic: "in_cspace s t sl" and cp: "caps s sl = EndpointCap e bd rt" and w: "Write ∈ rt"
    and op: "send_op s t e bd m = Some s1" by blast
  from guard_transfer[OF i1 i2 ev cs ts ic] have cs': "cur s' = t" and ts': "tstate s' t = Some Running"
    and ic': "in_cspace s' t sl" and cp0: "caps s' sl = caps s sl" by blast+
  have cp': "caps s' sl = EndpointCap e bd rt" using cp0 cp by simp
  have ic2: "inv_caps s'" using i2 unfolding ni_inv_def by blast
  have "cap_valid s' (caps s' sl)" using inv_capsD(4)[OF ic2] .
  then have nn: "eps s' e ≠ None" using cp' by simp
  from send_op_total[OF ts' nn] obtain s1' where op': "send_op s' t e bd m = Some s1'" by blast
  have "step s' t (OpSend sl m) = Some s1'" using cs' ts' ic' cp' w op' by (simp add: step_def)
  with cp w op op' show ?thesis by blast
qed

lemma send_pair:
  assumes en: "eps s e = eps s' e" and op: "send_op s t e bd m = Some s1" and op': "send_op s' t e bd m = Some s1'"
    and ex: "tcbs s x = tcbs s' x" and ex2: "eps s x = eps s' x"
  shows "tcbs s1 x = tcbs s1' x" "eps s1 x = eps s1' x"
proof -
  from send_op_form[OF op] obtain ep where ep: "eps s e = Some ep"
    and d: "(∃r rs. recv_head ep = Some (r, rs) ∧ s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈)
          ∨ (recv_head ep = None ∧ s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈)" by blast
  from send_op_form[OF op'] obtain ep' where ep': "eps s' e = Some ep'"
    and d': "(∃r rs. recv_head ep' = Some (r, rs) ∧ s1' = (wake s' r m bd)⦇ eps := (eps s')(e ↦ mk_recv rs) ⦈)
          ∨ (recv_head ep' = None ∧ s1' = (block s' t (BlockedSend e) m bd)⦇ eps := (eps s')(e ↦ SendEP (sendq s' e @ [t])) ⦈)" by blast
  from en ep ep' have epe: "ep' = ep" by simp
  have sq: "sendq s' e = sendq s e" using en by (simp add: sendq_def)
  have both: "tcbs s1 x = tcbs s1' x ∧ eps s1 x = eps s1' x"
    using d
  proof (elim disjE exE conjE)
    fix r rs assume hd: "recv_head ep = Some (r, rs)" and s1: "s1 = (wake s r m bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈"
    from d' epe hd obtain r2 rs2 where hd2: "recv_head ep = Some (r2, rs2)"
      and s1': "s1' = (wake s' r2 m bd)⦇ eps := (eps s')(e ↦ mk_recv rs2) ⦈" by auto
    from hd hd2 have "r2 = r" "rs2 = rs" by simp_all
    with s1' have s1'': "s1' = (wake s' r m bd)⦇ eps := (eps s')(e ↦ mk_recv rs) ⦈" by simp
    have t1: "tcbs s1 x = tcbs s1' x" using wake_eq[OF ex, of r m bd] by (simp add: s1 s1'')
    have t2: "eps s1 x = eps s1' x" using ex2 en by (simp add: s1 s1'')
    from t1 t2 show ?thesis by blast
  next
    assume hd: "recv_head ep = None" and s1: "s1 = (block s t (BlockedSend e) m bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈"
    from d' epe hd have s1': "s1' = (block s' t (BlockedSend e) m bd)⦇ eps := (eps s')(e ↦ SendEP (sendq s' e @ [t])) ⦈" by auto
    have t1: "tcbs s1 x = tcbs s1' x" using block_eq[OF ex, of t "BlockedSend e" m bd] by (simp add: s1 s1')
    have t2: "eps s1 x = eps s1' x" using ex2 en sq by (simp add: s1 s1')
    from t1 t2 show ?thesis by blast
  qed
  from both show "tcbs s1 x = tcbs s1' x" "eps s1 x = eps s1' x" by blast+
qed

lemma local_respect_send:
  assumes inv: "ni_inv G idl s" and nf: "¬ lflow G (lab G t) u"
  shows "ni_eq G idl u s (ni_step G idl s (NSend t sl m))"
proof (cases "∃s1. lab G t = cur_dom s ∧ step s t (OpSend sl m) = Some s1")
  case False
  then have "ni_step G idl s (NSend t sl m) = s" by (auto simp: ni_step_def split: if_splits option.splits)
  then show ?thesis by (simp add: ni_eq_refl)
next
  case True
  then obtain s1 where g: "lab G t = cur_dom s" and st: "step s t (OpSend sl m) = Some s1" by blast
  have n1: "ni_step G idl s (NSend t sl m) = s1" using g st by (simp add: ni_step_def)
  have R: "pas_refined G s" using inv unfolding ni_inv_def by blast
  from send_step_form[OF st] obtain e bd rt where ic: "in_cspace s t sl" and cp: "caps s sl = EndpointCap e bd rt"
    and w: "Write ∈ rt" and op: "send_op s t e bd m = Some s1" by blast
  have fl: "lflow G (lab G t) (lab G e)" by (rule send_cap_flows(1)[OF R ic cp w])
  show ?thesis unfolding n1
  proof (rule ni_eq_of_touch[OF nf send_frame(1)[OF op]])
    fix x assume "tcbs s1 x ≠ tcbs s x"
    from send_touch(1)[OF op this] show "lflow G (lab G t) (lab G x)"
    proof
      assume "x = t" then show ?thesis by simp
    next
      assume "x ∈ set (recvq s e)"
      from fl recvq_flows(1)[OF R this] show ?thesis by (rule lflow_trans)
    qed
  next
    fix x assume "eps s1 x ≠ eps s x"
    then have "x = e" by (rule send_touch(2)[OF op])
    with fl show "lflow G (lab G t) (lab G x)" by simp
  next
    fix x assume "ntfns s1 x ≠ ntfns s x" then show "lflow G (lab G t) (lab G x)" by (simp add: send_frame(2)[OF op])
  qed
qed

lemma step_consistency_send:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'"
    and ev: "ni_eq G idl (lab G t) s s'" and eu: "ni_eq G idl u s s'"
  shows "ni_eq G idl u (ni_step G idl s (NSend t sl m)) (ni_step G idl s' (NSend t sl m))"
proof -
  have sp: "cur_dom s = cur_dom s'" using eu unfolding ni_eq_def sched_pos_def by blast
  have ev': "ni_eq G idl (lab G t) s' s" by (rule ni_eq_sym[OF ev])
  show ?thesis
  proof (cases "lab G t = cur_dom s")
    case False
    then have "lab G t ≠ cur_dom s'" using sp by simp
    with False have "ni_step G idl s (NSend t sl m) = s" "ni_step G idl s' (NSend t sl m) = s'"
      by (simp_all add: ni_step_def)
    then show ?thesis using eu by simp
  next
    case g: True
    have g': "lab G t = cur_dom s'" using g sp by simp
    show ?thesis
    proof (cases "∃s1. step s t (OpSend sl m) = Some s1")
      case False
      then have st: "step s t (OpSend sl m) = None" by simp
      have st': "step s' t (OpSend sl m) = None"
      proof (rule ccontr)
        assume "step s' t (OpSend sl m) ≠ None"
        then obtain s1' where "step s' t (OpSend sl m) = Some s1'" by blast
        from send_step_transfer[OF i2 i1 ev' this] obtain e bd rt s1 where "step s t (OpSend sl m) = Some s1" by blast
        with False show False by blast
      qed
      have "ni_step G idl s (NSend t sl m) = s" "ni_step G idl s' (NSend t sl m) = s'"
        using st st' g g' by (simp_all add: ni_step_def)
      then show ?thesis using eu by simp
    next
      case True
      then obtain s1 where st: "step s t (OpSend sl m) = Some s1" by blast
      from send_step_transfer[OF i1 i2 ev st] obtain e bd rt s1' where cp: "caps s sl = EndpointCap e bd rt" and w: "Write ∈ rt"
        and op: "send_op s t e bd m = Some s1" and op': "send_op s' t e bd m = Some s1'"
        and st': "step s' t (OpSend sl m) = Some s1'" by blast
      have R: "pas_refined G s" using i1 unfolding ni_inv_def by blast
      from send_step_form[OF st] have ic: "in_cspace s t sl" using cp by blast
      have fl2: "lflow G (lab G e) (lab G t)" by (rule send_cap_flows(2)[OF R ic cp w])
      have en: "eps s e = eps s' e" using ni_eqD(4)[OF ev fl2] .
      have n1: "ni_step G idl s (NSend t sl m) = s1" using g st by (simp add: ni_step_def)
      have n2: "ni_step G idl s' (NSend t sl m) = s1'" using g' st' by (simp add: ni_step_def)
      show ?thesis unfolding n1 n2
      proof (rule ni_eq_of_pair[OF eu send_frame(1)[OF op] send_frame(1)[OF op']])
        fix x assume vx: "lflow G (lab G x) u"
        show "tcbs s1 x = tcbs s1' x" by (rule send_pair(1)[OF en op op' ni_eqD(3)[OF eu vx] ni_eqD(4)[OF eu vx]])
        show "eps s1 x = eps s1' x" by (rule send_pair(2)[OF en op op' ni_eqD(3)[OF eu vx] ni_eqD(4)[OF eu vx]])
        show "ntfns s1 x = ntfns s1' x" using ni_eqD(5)[OF eu vx] by (simp add: send_frame(2)[OF op] send_frame(2)[OF op'])
      qed
    qed
  qed
qed

lemma ni_inv_send:
  assumes inv: "ni_inv G idl s" and st: "step s t (OpSend sl m) = Some s1"
  shows "ni_inv G idl s1"
proof -
  from send_step_form[OF st] obtain e bd rt where op: "send_op s t e bd m = Some s1" by blast
  have au: "authorised G s t (OpSend sl m)" by (simp add: authorised_def)
  show ?thesis by (rule ni_inv_ipc[OF inv st au send_frame(1)[OF op] send_ipc_only[OF op]])
qed

end

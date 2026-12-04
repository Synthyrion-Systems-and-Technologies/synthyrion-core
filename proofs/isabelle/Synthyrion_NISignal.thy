(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: the notification-signal part of the kernel non-interference instance.
   A signal changes the notification and wakes at most its first waiter; the waiter flows
   to and from the notification, so everything it touches is invisible to a domain that
   cannot see the notification.  Local respect and step consistency follow. *)
theory Synthyrion_NISignal
  imports Synthyrion_NISched2
begin

section ‹Shape of the signal operation›

definition sig_new :: "ntfn ⇒ badge ⇒ ntfn" where
  "sig_new nf bd ≡ (case nf of ActiveNtfn b ⇒ ActiveNtfn (max b bd) | _ ⇒ ActiveNtfn bd)"

lemma tcbs_wake:
  "tcbs (wake s w m b) x = (if x = w then map_option (λtc. tc⦇ tcb_state := Ready, tcb_msg := m, tcb_badge := b ⦈) (tcbs s x) else tcbs s x)"
  by (cases "tcbs s w") (auto simp: wake_def)

lemma signal_op_form:
  assumes op: "signal_op s n bd = Some s1"
  shows "∃nf. ntfns s n = Some nf ∧
     ((∃w ws. nf = WaitNtfn (w # ws) ∧ s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈)
    ∨ (wait_head nf = None ∧ s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈))"
proof -
  from op obtain nf where nf: "ntfns s n = Some nf" by (auto simp: signal_op_def split: option.splits)
  show ?thesis
  proof (cases "wait_head nf")
    case (Some p)
    obtain w ws where p: "p = (w, ws)" by (cases p)
    from wait_headD[of nf w ws] Some p have eq: "nf = WaitNtfn (w # ws)" by simp
    have s1: "s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈"
      using op nf Some p by (simp add: signal_op_def)
    show ?thesis using nf eq s1 by blast
  next
    case None
    have s1: "s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈"
      using op nf None by (cases nf) (auto simp: signal_op_def sig_new_def)
    show ?thesis using nf None s1 by blast
  qed
qed

lemma signal_frame:
  assumes op: "signal_op s n bd = Some s1"
  shows "caps s1 = caps s" "cdt s1 = cdt s" "cnodes s1 = cnodes s" "eps s1 = eps s" "vcpus s1 = vcpus s"
    "irq_ntfn s1 = irq_ntfn s" "irq_state s1 = irq_state s" "cur s1 = cur s" "cur_dom s1 = cur_dom s"
    "dom_sched s1 = dom_sched s" "dom_idx s1 = dom_idx s" "dom_left s1 = dom_left s"
  using signal_op_form[OF op] by auto

lemma signal_tcb_changes:
  assumes op: "signal_op s n bd = Some s1" and ne: "tcbs s1 x ≠ tcbs s x"
  shows "x ∈ set (ntfq s n)"
proof -
  from signal_op_form[OF op] obtain nf where nf: "ntfns s n = Some nf"
    and d: "(∃w ws. nf = WaitNtfn (w # ws) ∧ s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈)
            ∨ (wait_head nf = None ∧ s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈)" by blast
  from d show ?thesis
  proof
    assume "∃w ws. nf = WaitNtfn (w # ws) ∧ s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈"
    then obtain w ws where eq: "nf = WaitNtfn (w # ws)" and s1: "s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈" by blast
    from ne s1 have "x = w" by (auto simp: tcbs_wake split: if_splits)
    with nf eq show ?thesis by (simp add: ntfq_def)
  next
    assume "wait_head nf = None ∧ s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈"
    with ne show ?thesis by simp
  qed
qed

lemma signal_ntfn_changes:
  assumes op: "signal_op s n bd = Some s1" and ne: "ntfns s1 x ≠ ntfns s x"
  shows "x = n"
  using signal_op_form[OF op] ne by (auto split: if_splits)

section ‹Queued waiters and the flow relation›

lemma fe_wait:
  assumes "Wait ∈ pol G x n" shows "fe G n x" "fe G x n"
  using assms unfolding fe_def by auto

lemma ntfq_flow:
  assumes R: "pas_refined G s" and x: "x ∈ set (ntfq s n)"
  shows "lflow G (lab G n) (lab G x)" "lflow G (lab G x) (lab G n)"
proof -
  have "Wait ∈ pol G (lab G x) (lab G n)" using pas_refinedD(3)[OF R] x unfolding pas_heap_def by blast
  from fe_wait[OF this] show "lflow G (lab G n) (lab G x)" "lflow G (lab G x) (lab G n)"
    by (simp_all add: lflow_step)
qed

lemma signal_cap_flow:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl" and cp: "caps s sl = NotificationCap n bd rt" and w: "Write ∈ rt"
  shows "lflow G (lab G t) (lab G n)"
proof -
  have "Signal ∈ pol G (lab G t) (lab G n)" using cap_auth_in[OF R ic, of Signal n] cp w by simp
  then have "pol G (lab G t) (lab G n) ≠ {}" by auto
  then show ?thesis by (rule lflow_fwd)
qed

section ‹A signal on an invisible notification changes nothing visible›

lemma signal_invisible:
  assumes R: "pas_refined G s" and op: "signal_op s n bd = Some s1" and inv: "¬ lflow G (lab G n) u"
  shows "lflow G (lab G x) u ⟹ tcbs s1 x = tcbs s x" "lflow G (lab G x) u ⟹ ntfns s1 x = ntfns s x"
proof -
  assume vx: "lflow G (lab G x) u"
  show "tcbs s1 x = tcbs s x"
  proof (rule ccontr)
    assume ne: "tcbs s1 x ≠ tcbs s x"
    from signal_tcb_changes[OF op ne] have "x ∈ set (ntfq s n)" .
    from ntfq_flow(1)[OF R this] vx have "lflow G (lab G n) u" by (rule lflow_trans)
    with inv show False by blast
  qed
  show "ntfns s1 x = ntfns s x"
  proof (rule ccontr)
    assume ne: "ntfns s1 x ≠ ntfns s x"
    from signal_ntfn_changes[OF op ne] have "x = n" .
    with vx inv show False by blast
  qed
qed

section ‹A signal on a visible notification acts identically in equivalent states›

lemma signal_visible:
  assumes R: "pas_refined G s" and R': "pas_refined G s'"
    and eu: "ni_eq G idl u s s'" and vn: "lflow G (lab G n) u"
    and op: "signal_op s n bd = Some s1" and op': "signal_op s' n bd = Some s1'"
  shows "lflow G (lab G x) u ⟹ tcbs s1 x = tcbs s1' x" "lflow G (lab G x) u ⟹ ntfns s1 x = ntfns s1' x"
proof -
  assume vx: "lflow G (lab G x) u"
  have en: "ntfns s n = ntfns s' n" using ni_eqD(5)[OF eu vn] .
  have ex: "tcbs s x = tcbs s' x" using ni_eqD(3)[OF eu vx] .
  have ex2: "ntfns s x = ntfns s' x" using ni_eqD(5)[OF eu vx] .
  from signal_op_form[OF op] obtain nf where nf: "ntfns s n = Some nf"
    and d: "(∃w ws. nf = WaitNtfn (w # ws) ∧ s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈)
            ∨ (wait_head nf = None ∧ s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈)" by blast
  from signal_op_form[OF op'] obtain nf' where nf': "ntfns s' n = Some nf'"
    and d': "(∃w ws. nf' = WaitNtfn (w # ws) ∧ s1' = (wake s' w 0 bd)⦇ ntfns := (ntfns s')(n ↦ mk_wait ws) ⦈)
            ∨ (wait_head nf' = None ∧ s1' = s'⦇ ntfns := (ntfns s')(n ↦ sig_new nf' bd) ⦈)" by blast
  from nf nf' en have nn: "nf' = nf" by simp
  have both: "tcbs s1 x = tcbs s1' x ∧ ntfns s1 x = ntfns s1' x"
    using d
  proof (elim disjE exE conjE)
    fix w ws assume eq: "nf = WaitNtfn (w # ws)" and s1: "s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈"
    from d' nn eq obtain w2 ws2 where e2: "nf = WaitNtfn (w2 # ws2)" and s1': "s1' = (wake s' w2 0 bd)⦇ ntfns := (ntfns s')(n ↦ mk_wait ws2) ⦈"
      by auto
    from eq e2 have "w2 = w" "ws2 = ws" by simp_all
    with s1' have s1'': "s1' = (wake s' w 0 bd)⦇ ntfns := (ntfns s')(n ↦ mk_wait ws) ⦈" by simp
    have t1: "tcbs s1 x = tcbs s1' x"
    proof (cases "x = w")
      case True
      with ex have "tcbs s w = tcbs s' w" by simp
      with True show ?thesis by (simp add: s1 s1'' tcbs_wake)
    next
      case False
      with ex show ?thesis by (simp add: s1 s1'' tcbs_wake)
    qed
    have t2: "ntfns s1 x = ntfns s1' x" using en ex2 by (simp add: s1 s1'')
    from t1 t2 show ?thesis by blast
  next
    assume wh: "wait_head nf = None" and s1: "s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈"
    from d' nn wh have s1': "s1' = s'⦇ ntfns := (ntfns s')(n ↦ sig_new nf bd) ⦈"
      by (auto simp: wait_head.simps split: ntfn.splits)
    have t1: "tcbs s1 x = tcbs s1' x" using ex by (simp add: s1 s1')
    have t2: "ntfns s1 x = ntfns s1' x" using en ex2 by (simp add: s1 s1')
    from t1 t2 show ?thesis by blast
  qed
  from both show "tcbs s1 x = tcbs s1' x" "ntfns s1 x = ntfns s1' x" by blast+
qed

end

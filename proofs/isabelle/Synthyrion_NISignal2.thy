(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: local respect, step consistency and invariant preservation for the
   Signal action of the kernel non-interference instance. *)
theory Synthyrion_NISignal2
  imports Synthyrion_NISignal
begin

section ‹Forms of the signal invocation›

lemma signal_step_form:
  assumes st: "step s t (OpSignal sl) = Some s1"
  shows "cur s = t ∧ tstate s t = Some Running ∧
         (∃n bd rt. in_cspace s t sl ∧ caps s sl = NotificationCap n bd rt ∧ Write ∈ rt ∧ signal_op s n bd = Some s1)"
proof -
  have g: "cur s = t ∧ tstate s t = Some Running" using st by (auto simp: step_def split: if_splits)
  from step_forms(3)[OF st] show ?thesis using g by blast
qed

lemma signal_op_total:
  assumes "ntfns s n ≠ None" shows "∃s1. signal_op s n bd = Some s1"
  using assms by (auto simp: signal_op_def split: option.splits ntfn.splits list.splits)

lemma signal_tcb_form:
  assumes op: "signal_op s n bd = Some s1"
  shows "tcbs s1 x = tcbs s x ∨ (∃tc0. tcbs s x = Some tc0 ∧ tcbs s1 x = Some (tc0⦇ tcb_state := Ready, tcb_msg := 0, tcb_badge := bd ⦈))"
proof -
  from signal_op_form[OF op] obtain nf where nf: "ntfns s n = Some nf"
    and d: "(∃w ws. nf = WaitNtfn (w # ws) ∧ s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈)
            ∨ (wait_head nf = None ∧ s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈)" by blast
  from d show ?thesis
  proof
    assume "∃w ws. nf = WaitNtfn (w # ws) ∧ s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈"
    then obtain w ws where s1: "s1 = (wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈" by blast
    show ?thesis
    proof (cases "x = w")
      case True
      show ?thesis
      proof (cases "tcbs s x")
        case None with True show ?thesis by (simp add: s1 tcbs_wake)
      next
        case (Some tc0) with True show ?thesis by (auto simp: s1 tcbs_wake)
      qed
    next
      case False then show ?thesis by (simp add: s1 tcbs_wake)
    qed
  next
    assume "wait_head nf = None ∧ s1 = s⦇ ntfns := (ntfns s)(n ↦ sig_new nf bd) ⦈"
    then show ?thesis by simp
  qed
qed

section ‹Capability lookup is the same in equivalent states›

lemma reach_transfer:
  assumes R: "pas_refined G s" and ev: "ni_eq G idl (lab G t) s s'" and rc: "cspace_reach s r m"
  shows "lab G r = lab G t ⟶ cspace_reach s' r m"
  using rc
proof (induction rule: cspace_reach.induct)
  case (cr_base r) show ?case by (simp add: cspace_reach.cr_base)
next
  case (cr_step r m i n)
  show ?case
  proof
    assume rt: "lab G r = lab G t"
    have wf: "pol_wf G" and pc: "pas_caps G (caps s)" using pas_refinedD[OF R] by simp_all
    have ih: "cspace_reach s' r m" using cr_step.IH rt by blast
    have ctl: "Control ∈ pol G (lab G r) (lab G m)" by (rule cspace_reach_control[OF wf pc cr_step.hyps(1)])
    then have "lflow G (lab G m) (lab G t)" using rt by (simp add: lflow_back_control)
    then have "caps s (m, i) = caps s' (m, i)" by (rule ni_eqD(8)[OF ev, of "(m, i)", simplified])
    with cr_step.hyps(2) have "caps s' (m, i) = CNodeCap n" by simp
    with ih show "cspace_reach s' r n" by (rule cspace_reach.cr_step)
  qed
qed

lemma in_cspace_transfer:
  assumes R: "pas_refined G s" and P: "pas_heap G s" and ev: "ni_eq G idl (lab G t) s s'" and ic: "in_cspace s t sl"
  shows "in_cspace s' t sl"
proof -
  from ic obtain tc r where tc: "tcbs s t = Some tc" and rr: "tcb_croot tc = Some r" and re: "cspace_reach s r (fst sl)"
    unfolding in_cspace_def by blast
  have lr: "lab G r = lab G t" using P tc rr unfolding pas_heap_def by blast
  have "tcbs s t = tcbs s' t" using ni_eqD(3)[OF ev, of t] by simp
  with tc have tc': "tcbs s' t = Some tc" by simp
  have "cspace_reach s' r (fst sl)" using reach_transfer[OF R ev re] lr by blast
  with tc' rr show ?thesis unfolding in_cspace_def by blast
qed

lemma slot_visible_to_actor:
  assumes R: "pas_refined G s" and ic: "in_cspace s t sl"
  shows "lflow G (lab G (fst sl)) (lab G t)"
proof -
  have "Control ∈ pol G (lab G t) (lab G (fst sl))" by (rule ctl_slot[OF R ic])
  then show ?thesis by (rule lflow_back_control)
qed

section ‹Transfer of a successful signal invocation›

lemma signal_step_transfer:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and st: "step s t (OpSignal sl) = Some s1"
  shows "∃n bd s1'. signal_op s n bd = Some s1 ∧ signal_op s' n bd = Some s1' ∧ step s' t (OpSignal sl) = Some s1'"
proof -
  have R: "pas_refined G s" and ic1: "inv_caps s" and R': "pas_refined G s'" and ic2: "inv_caps s'"
    and idn: "tcbs s idl = None" using i1 i2 unfolding ni_inv_def by blast+
  from signal_step_form[OF st] obtain n bd rt where cs: "cur s = t" and ts: "tstate s t = Some Running"
    and ic: "in_cspace s t sl" and cp: "caps s sl = NotificationCap n bd rt" and w: "Write ∈ rt"
    and op: "signal_op s n bd = Some s1" by blast
  have P: "pas_heap G s" using pas_refinedD[OF R] by simp
  have tne: "t ≠ idl" using ts idn by (auto simp: tstate_def)
  have cvs: "cur_view G idl (lab G t) s = Some t" using cs tne by (simp add: cur_view_def)
  have cs': "cur s' = t"
    using ni_eqD(2)[OF ev] cvs by (auto simp: cur_view_def split: if_splits)
  have tt: "tcbs s t = tcbs s' t" using ni_eqD(3)[OF ev, of t] by simp
  have ts': "tstate s' t = Some Running" using ts tt by (simp add: tstate_def)
  have ic': "in_cspace s' t sl" by (rule in_cspace_transfer[OF R P ev ic])
  have vis: "lflow G (lab G (fst sl)) (lab G t)" by (rule slot_visible_to_actor[OF R ic])
  have cp': "caps s' sl = NotificationCap n bd rt" using ni_eqD(8)[OF ev vis] cp by simp
  have "cap_valid s' (caps s' sl)" using inv_capsD(4)[OF ic2] .
  then have nn: "ntfns s' n ≠ None" using cp' by simp
  from signal_op_total[OF nn] obtain s1' where op': "signal_op s' n bd = Some s1'" by blast
  have "step s' t (OpSignal sl) = Some s1'"
    using cs' ts' ic' cp' w op' ev
    by (simp add: step_def)
  with op op' show ?thesis by blast
qed

section ‹Local respect›

lemma local_respect_signal:
  assumes inv: "ni_inv G idl s" and nf: "¬ lflow G (lab G t) u"
  shows "ni_eq G idl u s (ni_step G idl s (NSignal t sl))"
proof (cases "∃s1. lab G t = cur_dom s ∧ step s t (OpSignal sl) = Some s1")
  case False
  then have "ni_step G idl s (NSignal t sl) = s"
    by (auto simp: ni_step_def split: if_splits option.splits)
  then show ?thesis by (simp add: ni_eq_refl)
next
  case True
  then obtain s1 where g: "lab G t = cur_dom s" and st: "step s t (OpSignal sl) = Some s1" by blast
  have n1: "ni_step G idl s (NSignal t sl) = s1" using g st by (simp add: ni_step_def)
  have R: "pas_refined G s" using inv unfolding ni_inv_def by blast
  from signal_step_form[OF st] obtain n bd rt where ic: "in_cspace s t sl" and cp: "caps s sl = NotificationCap n bd rt"
    and w: "Write ∈ rt" and op: "signal_op s n bd = Some s1" by blast
  have fl: "lflow G (lab G t) (lab G n)" by (rule signal_cap_flow[OF R ic cp w])
  have inv_n: "¬ lflow G (lab G n) u"
  proof
    assume "lflow G (lab G n) u"
    with fl have "lflow G (lab G t) u" by (rule lflow_trans)
    with nf show False by blast
  qed
  show ?thesis unfolding n1
  proof (rule ni_eq_intro)
    show "sched_pos s s1" by (simp add: sched_pos_def signal_frame[OF op])
  next
    show "cur_view G idl u s = cur_view G idl u s1" by (simp add: cur_view_def signal_frame[OF op])
  next
    fix x assume "lflow G (lab G x) u" then show "tcbs s x = tcbs s1 x" using signal_invisible(1)[OF R op inv_n] by simp
  next
    fix x assume "lflow G (lab G x) u" then show "eps s x = eps s1 x" by (simp add: signal_frame[OF op])
  next
    fix x assume "lflow G (lab G x) u" then show "ntfns s x = ntfns s1 x" using signal_invisible(2)[OF R op inv_n] by simp
  next
    fix x assume "lflow G (lab G x) u" then show "cnodes s x = cnodes s1 x" by (simp add: signal_frame[OF op])
  next
    fix x assume "lflow G (lab G x) u" then show "vcpus s x = vcpus s1 x" by (simp add: signal_frame[OF op])
  next
    fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps s sl = caps s1 sl" by (simp add: signal_frame[OF op])
  next
    fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt s sl = cdt s1 sl" by (simp add: signal_frame[OF op])
  next
    fix i assume "lflow G (ilab G i) u" then show "irq_ntfn s i = irq_ntfn s1 i" by (simp add: signal_frame[OF op])
  next
    fix i assume "lflow G (ilab G i) u" then show "irq_state s i = irq_state s1 i" by (simp add: signal_frame[OF op])
  qed
qed

section ‹Step consistency›

lemma step_consistency_signal:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'"
    and ev: "ni_eq G idl (lab G t) s s'" and eu: "ni_eq G idl u s s'"
  shows "ni_eq G idl u (ni_step G idl s (NSignal t sl)) (ni_step G idl s' (NSignal t sl))"
proof -
  have R: "pas_refined G s" and R': "pas_refined G s'" using i1 i2 unfolding ni_inv_def by blast+
  have sp: "cur_dom s = cur_dom s'" using eu unfolding ni_eq_def sched_pos_def by blast
  have ev': "ni_eq G idl (lab G t) s' s" by (rule ni_eq_sym[OF ev])
  show ?thesis
  proof (cases "lab G t = cur_dom s")
    case False
    then have "lab G t ≠ cur_dom s'" using sp by simp
    with False have "ni_step G idl s (NSignal t sl) = s" "ni_step G idl s' (NSignal t sl) = s'"
      by (simp_all add: ni_step_def)
    then show ?thesis using eu by simp
  next
    case g: True
    have g': "lab G t = cur_dom s'" using g sp by simp
    show ?thesis
    proof (cases "∃s1. step s t (OpSignal sl) = Some s1")
      case False
      then have st: "step s t (OpSignal sl) = None" by simp
      have st': "step s' t (OpSignal sl) = None"
      proof (rule ccontr)
        assume "step s' t (OpSignal sl) ≠ None"
        then obtain s1' where "step s' t (OpSignal sl) = Some s1'" by blast
        from signal_step_transfer[OF i2 i1 ev' this] obtain n bd s1 where "step s t (OpSignal sl) = Some s1" by blast
        with False show False by blast
      qed
      have "ni_step G idl s (NSignal t sl) = s" "ni_step G idl s' (NSignal t sl) = s'"
        using st st' g g' by (simp_all add: ni_step_def)
      then show ?thesis using eu by simp
    next
      case True
      then obtain s1 where st: "step s t (OpSignal sl) = Some s1" by blast
      from signal_step_transfer[OF i1 i2 ev st] obtain n bd s1' where op: "signal_op s n bd = Some s1"
        and op': "signal_op s' n bd = Some s1'" and st': "step s' t (OpSignal sl) = Some s1'" by blast
      have n1: "ni_step G idl s (NSignal t sl) = s1" using g st by (simp add: ni_step_def)
      have n2: "ni_step G idl s' (NSignal t sl) = s1'" using g' st' by (simp add: ni_step_def)
      have pair: "⋀x. lflow G (lab G x) u ⟹ tcbs s1 x = tcbs s1' x ∧ ntfns s1 x = ntfns s1' x"
      proof -
        fix x assume vx: "lflow G (lab G x) u"
        show "tcbs s1 x = tcbs s1' x ∧ ntfns s1 x = ntfns s1' x"
        proof (cases "lflow G (lab G n) u")
          case True
          from signal_visible[OF R R' eu True op op'] vx show ?thesis by blast
        next
          case False
          have a: "tcbs s1 x = tcbs s x" "ntfns s1 x = ntfns s x" using signal_invisible[OF R op False] vx by blast+
          have b: "tcbs s1' x = tcbs s' x" "ntfns s1' x = ntfns s' x" using signal_invisible[OF R' op' False] vx by blast+
          have c: "tcbs s x = tcbs s' x" "ntfns s x = ntfns s' x" using ni_eqD(3)[OF eu vx] ni_eqD(5)[OF eu vx] by blast+
          from a b c show ?thesis by simp
        qed
      qed
      show ?thesis unfolding n1 n2
      proof (rule ni_eq_intro)
        show "sched_pos s1 s1'" using eu by (simp add: sched_pos_def ni_eq_def signal_frame[OF op] signal_frame[OF op'])
      next
        have a: "cur_view G idl u s1 = cur_view G idl u s" by (simp add: cur_view_def signal_frame[OF op])
        have b: "cur_view G idl u s1' = cur_view G idl u s'" by (simp add: cur_view_def signal_frame[OF op'])
        show "cur_view G idl u s1 = cur_view G idl u s1'" using ni_eqD(2)[OF eu] a b by simp
      next
        fix x assume "lflow G (lab G x) u" then show "tcbs s1 x = tcbs s1' x" using pair by blast
      next
        fix x assume "lflow G (lab G x) u" then show "eps s1 x = eps s1' x"
          using ni_eqD(4)[OF eu] by (simp add: signal_frame[OF op] signal_frame[OF op'])
      next
        fix x assume "lflow G (lab G x) u" then show "ntfns s1 x = ntfns s1' x" using pair by blast
      next
        fix x assume "lflow G (lab G x) u" then show "cnodes s1 x = cnodes s1' x"
          using ni_eqD(6)[OF eu] by (simp add: signal_frame[OF op] signal_frame[OF op'])
      next
        fix x assume "lflow G (lab G x) u" then show "vcpus s1 x = vcpus s1' x"
          using ni_eqD(7)[OF eu] by (simp add: signal_frame[OF op] signal_frame[OF op'])
      next
        fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps s1 sl = caps s1' sl"
          using ni_eqD(8)[OF eu] by (simp add: signal_frame[OF op] signal_frame[OF op'])
      next
        fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt s1 sl = cdt s1' sl"
          using ni_eqD(9)[OF eu] by (simp add: signal_frame[OF op] signal_frame[OF op'])
      next
        fix i assume "lflow G (ilab G i) u" then show "irq_ntfn s1 i = irq_ntfn s1' i"
          using ni_eqD(10)[OF eu] by (simp add: signal_frame[OF op] signal_frame[OF op'])
      next
        fix i assume "lflow G (ilab G i) u" then show "irq_state s1 i = irq_state s1' i"
          using ni_eqD(11)[OF eu] by (simp add: signal_frame[OF op] signal_frame[OF op'])
      qed
    qed
  qed
qed

section ‹Invariant preservation›

lemma ni_inv_signal:
  assumes inv: "ni_inv G idl s" and st: "step s t (OpSignal sl) = Some s1"
  shows "ni_inv G idl s1"
proof -
  have ic: "inv_caps s" and R: "pas_refined G s"
    and dm: "⋀x tc. tcbs s x = Some tc ⟹ tcb_dom tc = lab G x" and co: "cur s = idl ∨ lab G (cur s) = cur_dom s"
    and idn: "tcbs s idl = None" using inv unfolding ni_inv_def by blast+
  from signal_step_form[OF st] obtain n bd rt where op: "signal_op s n bd = Some s1" by blast
  have au: "authorised G s t (OpSignal sl)" by (simp add: authorised_def)
  have ic1: "inv_caps s1" by (rule step_inv_caps[OF ic st])
  have R1: "pas_refined G s1" using step_integrity[OF ic R au st] by blast
  have dm1: "⋀x tc. tcbs s1 x = Some tc ⟹ tcb_dom tc = lab G x"
  proof -
    fix x tc assume h: "tcbs s1 x = Some tc"
    from signal_tcb_form[OF op, of x] show "tcb_dom tc = lab G x"
    proof
      assume "tcbs s1 x = tcbs s x" with h dm show ?thesis by simp
    next
      assume "∃tc0. tcbs s x = Some tc0 ∧ tcbs s1 x = Some (tc0⦇ tcb_state := Ready, tcb_msg := 0, tcb_badge := bd ⦈)"
      then obtain tc0 where "tcbs s x = Some tc0" "tcbs s1 x = Some (tc0⦇ tcb_state := Ready, tcb_msg := 0, tcb_badge := bd ⦈)" by blast
      with h dm show ?thesis by auto
    qed
  qed
  have idn1: "tcbs s1 idl = None"
    using signal_tcb_form[OF op, of idl] idn by auto
  show ?thesis unfolding ni_inv_def
    using ic1 R1 dm1 idn1 co signal_frame[OF op] by simp
qed

end

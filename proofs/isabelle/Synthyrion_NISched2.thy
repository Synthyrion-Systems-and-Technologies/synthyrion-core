(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: local respect and step consistency for the thread scheduler (Sched)
   and the domain tick (Tick). *)
theory Synthyrion_NISched2
  imports Synthyrion_NISched
begin

section ‹The current thread as seen from two equivalent states›

text ‹In a state satisfying the invariant, the current thread is the idle thread or belongs to the
  current domain.  If two states agree on the view of the current domain, they agree on `cur`.›
lemma cur_eq_in_domain:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and eq: "ni_eq G idl v s s'" and vd: "v = cur_dom s"
  shows "cur s = cur s'"
proof -
  from eq have sp: "cur_dom s = cur_dom s'" and cv: "cur_view G idl v s = cur_view G idl v s'"
    unfolding ni_eq_def sched_pos_def by blast+
  from i1 have c1: "cur s = idl ∨ lab G (cur s) = cur_dom s" unfolding ni_inv_def by blast
  from i2 have c2: "cur s' = idl ∨ lab G (cur s') = cur_dom s'" unfolding ni_inv_def by blast
  show ?thesis
  proof (cases "cur s = idl")
    case True
    show ?thesis
    proof (rule ccontr)
      assume ne: "cur s ≠ cur s'"
      with True c2 have l: "lab G (cur s') = cur_dom s'" by auto
      with sp vd have "lflow G (lab G (cur s')) v" by simp
      with ne True have "cur_view G idl v s' = Some (cur s')" by (simp add: cur_view_def)
      moreover from True have "cur_view G idl v s = None" by (simp add: cur_view_def)
      ultimately show False using cv by simp
    qed
  next
    case False
    with c1 have l: "lab G (cur s) = cur_dom s" by simp
    with vd have "lflow G (lab G (cur s)) v" by simp
    with False have "cur_view G idl v s = Some (cur s)" by (simp add: cur_view_def)
    with cv show ?thesis by (auto simp: cur_view_def split: if_splits)
  qed
qed

lemma tcbs_cur_eq_in_domain:
  assumes i1: "ni_inv G idl s" and eq: "ni_eq G idl v s s'" and vd: "v = cur_dom s"
    and ce: "cur s = cur s'" and i2: "ni_inv G idl s'"
  shows "tcbs s (cur s) = tcbs s' (cur s)"
proof (cases "cur s = idl")
  case True
  with i1 i2 show ?thesis unfolding ni_inv_def by simp
next
  case False
  with i1 have "lab G (cur s) = cur_dom s" unfolding ni_inv_def by blast
  with vd have "lflow G (lab G (cur s)) v" by simp
  with eq show ?thesis unfolding ni_eq_def by blast
qed

section ‹Choice of a thread depends only on the current domain›

lemma sched_choice_transfer:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and eq: "ni_eq G idl v s s'" and vd: "v = cur_dom s"
    and ch: "sched_choice s t"
  shows "sched_choice s' t"
proof -
  from eq have sp: "cur_dom s' = cur_dom s" unfolding ni_eq_def sched_pos_def by metis
  have vis: "⋀x tc. tcbs s x = Some tc ⟹ tcb_dom tc = cur_dom s ⟹ tcbs s x = tcbs s' x"
  proof -
    fix x tc assume h: "tcbs s x = Some tc" "tcb_dom tc = cur_dom s"
    from i1 h have "lab G x = cur_dom s" unfolding ni_inv_def by metis
    with vd have "lflow G (lab G x) v" by simp
    with eq show "tcbs s x = tcbs s' x" unfolding ni_eq_def by blast
  qed
  have vis': "⋀x tc. tcbs s' x = Some tc ⟹ tcb_dom tc = cur_dom s ⟹ tcbs s x = tcbs s' x"
  proof -
    fix x tc assume h: "tcbs s' x = Some tc" "tcb_dom tc = cur_dom s"
    from i2 h have "lab G x = cur_dom s" unfolding ni_inv_def using sp by metis
    with vd have "lflow G (lab G x) v" by simp
    with eq show "tcbs s x = tcbs s' x" unfolding ni_eq_def by blast
  qed
  from ch obtain tc where tc: "tcbs s t = Some tc" and rt: "runnable s t" and td: "tcb_dom tc = cur_dom s"
    and all: "∀t' tc'. tcbs s t' = Some tc' ⟶ runnable s t' ⟶ tcb_dom tc' = cur_dom s ⟶ better tc tc'"
    unfolding sched_choice_def by blast
  have e: "tcbs s t = tcbs s' t" by (rule vis[OF tc td])
  have rt': "runnable s' t" using rt e unfolding runnable_def by simp
  have all': "∀t' tc'. tcbs s' t' = Some tc' ⟶ runnable s' t' ⟶ tcb_dom tc' = cur_dom s' ⟶ better tc tc'"
  proof (intro allI impI)
    fix t' tc' assume a1: "tcbs s' t' = Some tc'" and a2: "runnable s' t'" and a3: "tcb_dom tc' = cur_dom s'"
    from a3 sp have a3': "tcb_dom tc' = cur_dom s" by simp
    from vis'[OF a1 a3'] a1 have a1': "tcbs s t' = Some tc'" by simp
    from a2 vis'[OF a1 a3'] have "runnable s t'" unfolding runnable_def by simp
    with all a1' a3' show "better tc tc'" by blast
  qed
  show ?thesis unfolding sched_choice_def
    using e tc rt' td sp all' by (metis (no_types, lifting))
qed

section ‹Sched: local respect and step consistency›

lemma sched_apply_none: "(tcbs (sched_apply s t) x = None) = (tcbs s x = None)"
  by (auto simp: tcbs_sched_apply Let_def tcbs_set_state tcbs_yield split: if_splits)

lemma tcbs_sched_apply_vis:
  assumes inv: "ni_inv G idl s" and g: "lab G t = cur_dom s" and nf: "¬ lflow G (lab G t) u"
    and vx: "lflow G (lab G x) u"
  shows "tcbs (sched_apply s t) x = tcbs s x"
proof -
  have xt: "x ≠ t" using vx nf by auto
  have co: "cur s = idl ∨ lab G (cur s) = cur_dom s" and idn: "tcbs s idl = None"
    using inv unfolding ni_inv_def by blast+
  show ?thesis
  proof (cases "x = cur s")
    case True
    show ?thesis
    proof (cases "x = idl")
      case True with idn show ?thesis using sched_apply_none[of s t x] by simp
    next
      case False
      with ‹x = cur s› co have "lab G x = cur_dom s" by auto
      with g have "lab G x = lab G t" by simp
      with vx nf show ?thesis by simp
    qed
  next
    case False
    then show ?thesis by (simp add: tcbs_sched_apply Let_def tcbs_set_state tcbs_yield xt)
  qed
qed

lemma local_respect_sched:
  assumes inv: "ni_inv G idl s" and nf: "¬ lflow G (lab G t) u"
  shows "ni_eq G idl u s (ni_step G idl s (NSched t))"
proof (cases "lab G t = cur_dom s ∧ sched_choice s t")
  case False
  then have "ni_step G idl s (NSched t) = s" by (auto simp: ni_step_def split: if_splits)
  then show ?thesis by (simp add: ni_eq_refl)
next
  case True
  then have g: "lab G t = cur_dom s" by blast
  have s': "ni_step G idl s (NSched t) = sched_apply s t" using True by (simp add: ni_step_def)
  have co: "cur s = idl ∨ lab G (cur s) = cur_dom s" using inv unfolding ni_inv_def by blast
  have cv_new: "cur_view G idl u (sched_apply s t) = None" using nf by (simp add: cur_view_def)
  have cv_old: "cur_view G idl u s = None"
  proof -
    from co g nf show ?thesis by (auto simp: cur_view_def)
  qed
  show ?thesis
    unfolding s' ni_eq_def sched_pos_def
    using cv_new cv_old tcbs_sched_apply_vis[OF inv g nf] by simp
qed

lemma yield_tcb_eq:
  assumes ce: "cur s = cur s'" and e1: "tcbs s (cur s) = tcbs s' (cur s)" and e3: "tcbs s x = tcbs s' x"
  shows "tcbs (yield s) x = tcbs (yield s') x"
proof (cases "x = cur s")
  case True
  with ce have "x = cur s'" by simp
  have ts: "tstate s x = tstate s' x" using e3 by (simp add: tstate_def)
  with True e3 ‹x = cur s'› show ?thesis by (simp add: tcbs_yield)
next
  case False
  with ce have "x ≠ cur s'" by simp
  with False e3 show ?thesis by (simp add: tcbs_yield)
qed

lemma sched_apply_tcbs_eq:
  assumes ce: "cur s = cur s'" and e1: "tcbs s (cur s) = tcbs s' (cur s)"
    and e2: "tcbs s t = tcbs s' t" and e3: "tcbs s x = tcbs s' x"
  shows "tcbs (sched_apply s t) x = tcbs (sched_apply s' t) x"
proof -
  have y1: "tcbs (yield s) x = tcbs (yield s') x" by (rule yield_tcb_eq[OF ce e1 e3])
  have y2: "tcbs (yield s) t = tcbs (yield s') t" by (rule yield_tcb_eq[OF ce e1 e2])
  show ?thesis by (simp add: tcbs_sched_apply Let_def tcbs_set_state y1 y2)
qed

lemma step_consistency_sched:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'"
    and ev: "ni_eq G idl (lab G t) s s'" and eu: "ni_eq G idl u s s'"
  shows "ni_eq G idl u (ni_step G idl s (NSched t)) (ni_step G idl s' (NSched t))"
proof -
  have sp: "cur_dom s = cur_dom s'" using eu unfolding ni_eq_def sched_pos_def by blast
  show ?thesis
  proof (cases "lab G t = cur_dom s ∧ sched_choice s t")
    case False
    have "¬ (lab G t = cur_dom s' ∧ sched_choice s' t)"
    proof
      assume h: "lab G t = cur_dom s' ∧ sched_choice s' t"
      from h sp have vd: "lab G t = cur_dom s" by simp
      from ev have ev': "ni_eq G idl (lab G t) s' s" by (rule ni_eq_sym)
      have vd': "lab G t = cur_dom s'" using h by blast
      have "sched_choice s t" by (rule sched_choice_transfer[OF i2 i1 ev' vd' h[THEN conjunct2]])
      with vd False show False by blast
    qed
    have ng: "¬ (lab G t = cur_dom s ∧ sched_choice s t)" using False .
    have ng': "¬ (lab G t = cur_dom s' ∧ sched_choice s' t)" by fact
    have n1: "ni_step G idl s (NSched t) = s" using ng by (auto simp: ni_step_def split: if_splits)
    have n2: "ni_step G idl s' (NSched t) = s'" using ng' by (auto simp: ni_step_def split: if_splits)
    show ?thesis using n1 n2 eu by simp
  next
    case True
    then have g: "lab G t = cur_dom s" and ch: "sched_choice s t" by blast+
    have g': "lab G t = cur_dom s'" using g sp by simp
    have ch': "sched_choice s' t" by (rule sched_choice_transfer[OF i1 i2 ev g ch])
    have ce: "cur s = cur s'" by (rule cur_eq_in_domain[OF i1 i2 ev g])
    have e1: "tcbs s (cur s) = tcbs s' (cur s)" by (rule tcbs_cur_eq_in_domain[OF i1 ev g ce i2])
    have e2: "tcbs s t = tcbs s' t" using ev unfolding ni_eq_def by blast
    have n1: "ni_step G idl s (NSched t) = sched_apply s t" using g ch by (simp add: ni_step_def)
    have n2: "ni_step G idl s' (NSched t) = sched_apply s' t" using g' ch' by (simp add: ni_step_def)
    show ?thesis unfolding n1 n2
    proof (rule ni_eq_intro)
      show "sched_pos (sched_apply s t) (sched_apply s' t)" using eu by (simp add: sched_pos_def ni_eq_def)
    next
      show "cur_view G idl u (sched_apply s t) = cur_view G idl u (sched_apply s' t)" by (simp add: cur_view_def)
    next
      fix x assume vx: "lflow G (lab G x) u"
      show "tcbs (sched_apply s t) x = tcbs (sched_apply s' t) x"
        by (rule sched_apply_tcbs_eq[OF ce e1 e2 ni_eqD(3)[OF eu vx]])
    next
      fix x assume "lflow G (lab G x) u" then show "eps (sched_apply s t) x = eps (sched_apply s' t) x" by (simp add: ni_eqD(4)[OF eu])
    next
      fix x assume "lflow G (lab G x) u" then show "ntfns (sched_apply s t) x = ntfns (sched_apply s' t) x" by (simp add: ni_eqD(5)[OF eu])
    next
      fix x assume "lflow G (lab G x) u" then show "cnodes (sched_apply s t) x = cnodes (sched_apply s' t) x" by (simp add: ni_eqD(6)[OF eu])
    next
      fix x assume "lflow G (lab G x) u" then show "vcpus (sched_apply s t) x = vcpus (sched_apply s' t) x" by (simp add: ni_eqD(7)[OF eu])
    next
      fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps (sched_apply s t) sl = caps (sched_apply s' t) sl" by (simp add: ni_eqD(8)[OF eu])
    next
      fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt (sched_apply s t) sl = cdt (sched_apply s' t) sl" by (simp add: ni_eqD(9)[OF eu])
    next
      fix i assume "lflow G (ilab G i) u" then show "irq_ntfn (sched_apply s t) i = irq_ntfn (sched_apply s' t) i" by (simp add: ni_eqD(10)[OF eu])
    next
      fix i assume "lflow G (ilab G i) u" then show "irq_state (sched_apply s t) i = irq_state (sched_apply s' t) i" by (simp add: ni_eqD(11)[OF eu])
    qed
  qed
qed

section ‹Tick: step consistency›

lemma tstate_adv [simp]: "tstate (dom_advance s) x = tstate s x"
  by (simp add: tstate_def)

lemma yield_adv_tcbs: "tcbs (yield (dom_advance s)) = tcbs (yield s)"
  unfolding yield_def by (rule ext) (simp add: tcbs_set_state split: if_splits)

lemma yield_vis_eq:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and eu: "ni_eq G idl u s s'" and vx: "lflow G (lab G x) u"
  shows "tcbs (yield s) x = tcbs (yield s') x"
proof -
  have e3: "tcbs s x = tcbs s' x" using eu vx unfolding ni_eq_def by blast
  have cv: "cur_view G idl u s = cur_view G idl u s'" using eu unfolding ni_eq_def by blast
  have idn1: "tcbs s idl = None" using i1 unfolding ni_inv_def by blast
  have idn2: "tcbs s' idl = None" using i2 unfolding ni_inv_def by blast
  have idn: "tcbs s idl = None" "tcbs s' idl = None" using idn1 idn2 by simp_all
  show ?thesis
  proof (cases "x = idl")
    case True with idn e3 show ?thesis by (simp add: tcbs_yield tstate_def)
  next
    case False
    show ?thesis
    proof (cases "x = cur s")
      case True
      with False vx have "cur_view G idl u s = Some x" by (simp add: cur_view_def)
      with cv have "cur s' = x" by (auto simp: cur_view_def split: if_splits)
      with True e3 show ?thesis by (auto simp: tcbs_yield tstate_def)
    next
      case F2: False
      have "x ≠ cur s'"
      proof
        assume h: "x = cur s'"
        with False vx have "cur_view G idl u s' = Some x" by (simp add: cur_view_def)
        with cv have "cur s = x" by (auto simp: cur_view_def split: if_splits)
        with F2 show False by simp
      qed
      with F2 e3 show ?thesis by (simp add: tcbs_yield)
    qed
  qed
qed

lemma step_consistency_tick:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and sp: "sched_pos s s'" and eu: "ni_eq G idl u s s'"
  shows "ni_eq G idl u (ni_tick idl s) (ni_tick idl s')"
proof (cases "cur_dom (dom_advance s) ≠ cur_dom s")
  case True
  have True': "cur_dom (dom_advance s') ≠ cur_dom s'" using dom_advance_pos_agree[OF sp] True by simp
  have n1: "ni_tick idl s = (yield (dom_advance s))⦇ cur := idl ⦈" using True by (simp add: ni_tick_def Let_def)
  have n2: "ni_tick idl s' = (yield (dom_advance s'))⦇ cur := idl ⦈" using True' by (simp add: ni_tick_def Let_def)
  show ?thesis unfolding n1 n2
  proof (rule ni_eq_intro)
    show "sched_pos ((yield (dom_advance s))⦇ cur := idl ⦈) ((yield (dom_advance s'))⦇ cur := idl ⦈)"
      using dom_advance_sched_pos[OF sp] by (simp add: sched_pos_def)
  next
    show "cur_view G idl u ((yield (dom_advance s))⦇ cur := idl ⦈) = cur_view G idl u ((yield (dom_advance s'))⦇ cur := idl ⦈)"
      by (simp add: cur_view_def)
  next
    fix x assume vx: "lflow G (lab G x) u"
    have a: "tcbs (yield (dom_advance s)) x = tcbs (yield s) x" by (simp add: yield_adv_tcbs)
    have b: "tcbs (yield (dom_advance s')) x = tcbs (yield s') x" by (simp add: yield_adv_tcbs)
    show "tcbs ((yield (dom_advance s))⦇ cur := idl ⦈) x = tcbs ((yield (dom_advance s'))⦇ cur := idl ⦈) x"
      using a b yield_vis_eq[OF i1 i2 eu vx] by simp
  next
    fix x assume "lflow G (lab G x) u" then show "eps ((yield (dom_advance s))⦇ cur := idl ⦈) x = eps ((yield (dom_advance s'))⦇ cur := idl ⦈) x" by (simp add: ni_eqD(4)[OF eu])
  next
    fix x assume "lflow G (lab G x) u" then show "ntfns ((yield (dom_advance s))⦇ cur := idl ⦈) x = ntfns ((yield (dom_advance s'))⦇ cur := idl ⦈) x" by (simp add: ni_eqD(5)[OF eu])
  next
    fix x assume "lflow G (lab G x) u" then show "cnodes ((yield (dom_advance s))⦇ cur := idl ⦈) x = cnodes ((yield (dom_advance s'))⦇ cur := idl ⦈) x" by (simp add: ni_eqD(6)[OF eu])
  next
    fix x assume "lflow G (lab G x) u" then show "vcpus ((yield (dom_advance s))⦇ cur := idl ⦈) x = vcpus ((yield (dom_advance s'))⦇ cur := idl ⦈) x" by (simp add: ni_eqD(7)[OF eu])
  next
    fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps ((yield (dom_advance s))⦇ cur := idl ⦈) sl = caps ((yield (dom_advance s'))⦇ cur := idl ⦈) sl" by (simp add: ni_eqD(8)[OF eu])
  next
    fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt ((yield (dom_advance s))⦇ cur := idl ⦈) sl = cdt ((yield (dom_advance s'))⦇ cur := idl ⦈) sl" by (simp add: ni_eqD(9)[OF eu])
  next
    fix i assume "lflow G (ilab G i) u" then show "irq_ntfn ((yield (dom_advance s))⦇ cur := idl ⦈) i = irq_ntfn ((yield (dom_advance s'))⦇ cur := idl ⦈) i" by (simp add: ni_eqD(10)[OF eu])
  next
    fix i assume "lflow G (ilab G i) u" then show "irq_state ((yield (dom_advance s))⦇ cur := idl ⦈) i = irq_state ((yield (dom_advance s'))⦇ cur := idl ⦈) i" by (simp add: ni_eqD(11)[OF eu])
  qed
next
  case False
  have False': "¬ cur_dom (dom_advance s') ≠ cur_dom s'" using dom_advance_pos_agree[OF sp] False by simp
  have n1: "ni_tick idl s = dom_advance s" using False by (simp add: ni_tick_def Let_def)
  have n2: "ni_tick idl s' = dom_advance s'" using False' by (simp add: ni_tick_def Let_def)
  show ?thesis unfolding n1 n2
  proof (rule ni_eq_intro)
    show "sched_pos (dom_advance s) (dom_advance s')" by (rule dom_advance_sched_pos[OF sp])
  next
    have a: "cur_view G idl u (dom_advance s) = cur_view G idl u s" by (simp add: cur_view_def)
    have b: "cur_view G idl u (dom_advance s') = cur_view G idl u s'" by (simp add: cur_view_def)
    show "cur_view G idl u (dom_advance s) = cur_view G idl u (dom_advance s')"
      using ni_eqD(2)[OF eu] a b by simp
  next
    fix x assume "lflow G (lab G x) u" then show "tcbs (dom_advance s) x = tcbs (dom_advance s') x" by (simp add: ni_eqD(3)[OF eu])
  next
    fix x assume "lflow G (lab G x) u" then show "eps (dom_advance s) x = eps (dom_advance s') x" by (simp add: ni_eqD(4)[OF eu])
  next
    fix x assume "lflow G (lab G x) u" then show "ntfns (dom_advance s) x = ntfns (dom_advance s') x" by (simp add: ni_eqD(5)[OF eu])
  next
    fix x assume "lflow G (lab G x) u" then show "cnodes (dom_advance s) x = cnodes (dom_advance s') x" by (simp add: ni_eqD(6)[OF eu])
  next
    fix x assume "lflow G (lab G x) u" then show "vcpus (dom_advance s) x = vcpus (dom_advance s') x" by (simp add: ni_eqD(7)[OF eu])
  next
    fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps (dom_advance s) sl = caps (dom_advance s') sl" by (simp add: ni_eqD(8)[OF eu])
  next
    fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt (dom_advance s) sl = cdt (dom_advance s') sl" by (simp add: ni_eqD(9)[OF eu])
  next
    fix i assume "lflow G (ilab G i) u" then show "irq_ntfn (dom_advance s) i = irq_ntfn (dom_advance s') i" by (simp add: ni_eqD(10)[OF eu])
  next
    fix i assume "lflow G (ilab G i) u" then show "irq_state (dom_advance s) i = irq_state (dom_advance s') i" by (simp add: ni_eqD(11)[OF eu])
  qed
qed

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 (PROOF-SCHED-IPC, rows F8-F17): kernel non-interference extended to FAULT,
   RESTART and IRQ in the same system as the scheduler, IPC, signals and capability operations.

   `kernel_noninterference3` is an instance of the same unwinding theorem as `kernel_noninterference2`
   (Synthyrion_NI2).  New actions: a thread faults (OpFault), a thread restarts another through a thread
   capability (OpRestart), a thread binds an IRQ to a notification (OpIrqHandler), and the hardware
   delivers an IRQ (an environment action in the IRQ's own domain).  Strength: UNBOUNDED, SPEC-LEVEL
   (the abstract specification of Synthyrion_State..Synthyrion_Step, not the Rust code).
   Not covered: VCPU binding, set-priority, call/reply, declassification, timing channels. 
   MODEL MISMATCH (found 2026-11-04 against SPEC-FOLLOWS-KERNEL-1; NOT fixed here): the IPC part of this
   abstract spec (Synthyrion_Ipc: send_op/recv_op BLOCK on standalone synchronous endpoint queues; signal_op takes
   max, not OR; fault_op has no handler/reply slot) is seL4's, not the kernel's inbox/call-reply design
   (ipcx.rs).  Until re-based on the inbox model these theorems do NOT count for rows F13b, F14, F16, F17. *)
theory Synthyrion_NI3
  imports SYNTHYRION_Core.Synthyrion_NI2
begin

section ‹Local respect from integrity (any operation)›

lemma flow_from_ctl: "Control ∈ pol G a b ⟹ lflow G a b"
  by (rule lflow_fwd) auto

lemma tcb_integ_flow:
  assumes "tcb_integrity G l s s1 x" shows "lflow G l (lab G x)"
proof -
  from assms have d: "Control ∈ pol G l (lab G x) ∨ (∃e.
        (SyncSend ∈ pol G l (lab G e) ∧ Receive ∈ pol G (lab G x) (lab G e))
      ∨ (Receive ∈ pol G l (lab G e) ∧ SyncSend ∈ pol G (lab G x) (lab G e))
      ∨ (Signal ∈ pol G l (lab G e) ∧ Wait ∈ pol G (lab G x) (lab G e)))"
    unfolding tcb_integrity_def by blast
  from d show ?thesis
  proof
    assume "Control ∈ pol G l (lab G x)" then show ?thesis by (rule flow_from_ctl)
  next
    assume "∃e. (SyncSend ∈ pol G l (lab G e) ∧ Receive ∈ pol G (lab G x) (lab G e))
      ∨ (Receive ∈ pol G l (lab G e) ∧ SyncSend ∈ pol G (lab G x) (lab G e))
      ∨ (Signal ∈ pol G l (lab G e) ∧ Wait ∈ pol G (lab G x) (lab G e))"
    then obtain e where e: "(SyncSend ∈ pol G l (lab G e) ∧ Receive ∈ pol G (lab G x) (lab G e))
      ∨ (Receive ∈ pol G l (lab G e) ∧ SyncSend ∈ pol G (lab G x) (lab G e))
      ∨ (Signal ∈ pol G l (lab G e) ∧ Wait ∈ pol G (lab G x) (lab G e))" by blast
    have l1: "lflow G l (lab G e)" using e by (intro lflow_fwd) auto
    have l2: "fe G (lab G e) (lab G x)" using e by (auto simp: fe_def)
    show ?thesis using l1 l2 lflow_trans lflow_step by blast
  qed
qed

lemma cdt_anc_flow:
  assumes P: "pas_cdt G s" and a: "cdt_anc_ok G l s sl"
  shows "lflow G l (lab G (fst sl))"
proof -
  from a have "Control ∈ pol G l (lab G (fst sl)) ∨ (∃a. (sl, a) ∈ (cdt_rel s)^+ ∧ Control ∈ pol G l (lab G (fst a)))"
    unfolding cdt_anc_ok_def by blast
  then show ?thesis
  proof
    assume "Control ∈ pol G l (lab G (fst sl))" then show ?thesis by (rule flow_from_ctl)
  next
    assume "∃a. (sl, a) ∈ (cdt_rel s)^+ ∧ Control ∈ pol G l (lab G (fst a))"
    then obtain a where r: "(sl, a) ∈ (cdt_rel s)^+" and c: "Control ∈ pol G l (lab G (fst a))" by blast
    have d: "sl ∈ descendants s a" using r by (simp add: descendants_def)
    have "lflow G (lab G (fst a)) (lab G (fst sl))" by (rule desc_flow(1)[OF P d])
    then show ?thesis using flow_from_ctl[OF c] lflow_trans by blast
  qed
qed

text ‹The generic local-respect lemma: whatever operation produced `s1` from `s`, if it satisfies
  integrity for the label `l` of its actor and `l` does not flow to `u`, nothing `u` can see changed.›
lemma integ_ni_eq:
  assumes P: "pas_cdt G s" and it: "integrity G l s s1" and nf: "¬ lflow G l u"
  shows "ni_eq G idl u s s1"
proof -
  have fl: "⋀y. lflow G l y ⟹ ¬ lflow G y u" using nf lflow_trans by blast
  have fp: "⋀y. pol G l y ≠ {} ⟹ ¬ lflow G y u" using fl lflow_fwd by blast
  show ?thesis
  proof (rule ni_eq_intro)
    show "sched_pos s s1" using it unfolding integrity_def sched_pos_def by simp
  next
    show "cur_view G idl u s = cur_view G idl u s1" using it unfolding integrity_def cur_view_def by simp
  next
    fix x assume vx: "lflow G (lab G x) u"
    show "tcbs s x = tcbs s1 x"
    proof (rule ccontr)
      assume "tcbs s x ≠ tcbs s1 x"
      then have "tcb_integrity G l s s1 x" using it unfolding integrity_def by blast
      from fl[OF tcb_integ_flow[OF this]] vx show False by blast
    qed
  next
    fix x assume vx: "lflow G (lab G x) u"
    show "eps s x = eps s1 x"
    proof (rule ccontr)
      assume "eps s x ≠ eps s1 x"
      then have "Control ∈ pol G l (lab G x) ∨ SyncSend ∈ pol G l (lab G x) ∨ Receive ∈ pol G l (lab G x)"
        using it unfolding integrity_def by blast
      then have "pol G l (lab G x) ≠ {}" by auto
      from fp[OF this] vx show False by blast
    qed
  next
    fix x assume vx: "lflow G (lab G x) u"
    show "ntfns s x = ntfns s1 x"
    proof (rule ccontr)
      assume "ntfns s x ≠ ntfns s1 x"
      then have "Control ∈ pol G l (lab G x) ∨ Signal ∈ pol G l (lab G x) ∨ Wait ∈ pol G l (lab G x)"
        using it unfolding integrity_def by blast
      then have "pol G l (lab G x) ≠ {}" by auto
      from fp[OF this] vx show False by blast
    qed
  next
    fix x assume vx: "lflow G (lab G x) u"
    show "cnodes s x = cnodes s1 x"
    proof (rule ccontr)
      assume "cnodes s x ≠ cnodes s1 x"
      then have "Control ∈ pol G l (lab G x)" using it unfolding integrity_def by blast
      then have "pol G l (lab G x) ≠ {}" by auto
      from fp[OF this] vx show False by blast
    qed
  next
    fix x assume vx: "lflow G (lab G x) u"
    show "vcpus s x = vcpus s1 x"
    proof (rule ccontr)
      assume "vcpus s x ≠ vcpus s1 x"
      then have "Control ∈ pol G l (lab G x)" using it unfolding integrity_def by blast
      then have "pol G l (lab G x) ≠ {}" by auto
      from fp[OF this] vx show False by blast
    qed
  next
    fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u"
    show "caps s sl = caps s1 sl"
    proof (rule ccontr)
      assume "caps s sl ≠ caps s1 sl"
      then have "cdt_anc_ok G l s sl" using it unfolding integrity_def by blast
      from fl[OF cdt_anc_flow[OF P this]] vx show False by blast
    qed
  next
    fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u"
    show "cdt s sl = cdt s1 sl"
    proof (rule ccontr)
      assume ne: "cdt s sl ≠ cdt s1 sl"
      then have "cdt_anc_ok G l s sl ∨ (∃p. cdt s sl = Some p ∧ Control ∈ pol G l (lab G (fst p)))"
        using it unfolding integrity_def by blast
      then show False
      proof
        assume "cdt_anc_ok G l s sl" from fl[OF cdt_anc_flow[OF P this]] vx show False by blast
      next
        assume "∃p. cdt s sl = Some p ∧ Control ∈ pol G l (lab G (fst p))"
        then obtain p where e: "cdt s sl = Some p" and c: "Control ∈ pol G l (lab G (fst p))" by blast
        have "lflow G (lab G (fst p)) (lab G (fst sl))" by (rule pas_cdtD(1)[OF P e])
        then have "lflow G l (lab G (fst sl))" using flow_from_ctl[OF c] lflow_trans by blast
        from fl[OF this] vx show False by blast
      qed
    qed
  next
    fix i assume vi: "lflow G (ilab G i) u"
    show "irq_ntfn s i = irq_ntfn s1 i"
    proof (rule ccontr)
      assume "irq_ntfn s i ≠ irq_ntfn s1 i"
      then have "Control ∈ pol G l (ilab G i)" using it unfolding integrity_def by blast
      then have "pol G l (ilab G i) ≠ {}" by auto
      from fp[OF this] vi show False by blast
    qed
  next
    fix i assume vi: "lflow G (ilab G i) u"
    show "irq_state s i = irq_state s1 i"
    proof (rule ccontr)
      assume "irq_state s i ≠ irq_state s1 i"
      then have "Control ∈ pol G l (ilab G i)" using it unfolding integrity_def by blast
      then have "pol G l (ilab G i) ≠ {}" by auto
      from fp[OF this] vi show False by blast
    qed
  qed
qed

section ‹Gated step: local respect›

lemma capstep_lr3:
  assumes sp: "⋀s1. step s t op = Some s1 ⟹ sched_pos s s1"
    and lr: "⋀s1 l. authorised G s t op ⟹ ¬ lflow G (lab G t) l ⟹ step s t op = Some s1 ⟹ ni_eq G idl l s s1"
    and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G gate s t op)"
proof (cases "lab G t = cur_dom s ∧ authorised G s t op ∧ gate s")
  case False then show ?thesis by (simp only: capstep_off[of G t _ op gate, OF False] ni_equiv_refl)
next
  case True
  show ?thesis
  proof (cases "step s t op")
    case None then show ?thesis by (simp only: capstep_none[of G t _ op gate, OF True None] ni_equiv_refl)
  next
    case (Some s1)
    have st1: "step s t op = Some s1" by (rule Some)
    have c: "capstep G gate s t op = s1" by (rule capstep_some[of G t _ op gate, OF True st1])
    have au: "authorised G s t op" using True by blast
    show ?thesis
    proof (cases u)
      case None then show ?thesis using c sp[OF st1] by (simp add: ni_equiv_def)
    next
      case (Some l)
      with nf have nl: "¬ lflow G (lab G t) l" by (simp add: dflow_def)
      then show ?thesis using c lr[OF au nl st1] Some by (simp add: ni_equiv_def)
    qed
  qed
qed

section ‹Gated step: step consistency›

lemma capstep_sc3:
  assumes ev: "ni_eq G idl (lab G t) s s'" and eu: "ni_equiv G idl u s s'"
    and AU: "⋀a b. step s t op = Some a ⟹ step s' t op = Some b ⟹ authorised G s t op = authorised G s' t op"
    and GT: "⋀a b. step s t op = Some a ⟹ step s' t op = Some b ⟹ gate s = gate s'"
    and TR: "⋀l z. ni_eq G idl l s s' ⟹ step s t op = Some z ⟹ ∃z'. step s' t op = Some z' ∧ ni_eq G idl l z z'"
    and TR': "⋀l z. ni_eq G idl l s' s ⟹ step s' t op = Some z ⟹ ∃z'. step s t op = Some z' ∧ ni_eq G idl l z z'"
    and SP: "⋀z. step s t op = Some z ⟹ sched_pos s z"
    and SP': "⋀z. step s' t op = Some z ⟹ sched_pos s' z"
  shows "ni_equiv G idl u (capstep G gate s t op) (capstep G gate s' t op)"
proof -
  have sps: "sched_pos s s'" using ev unfolding ni_eq_def by blast
  have cd: "cur_dom s = cur_dom s'" using sps by (simp add: sched_pos_def)
  have ev': "ni_eq G idl (lab G t) s' s" by (rule ni_eq_sym[OF ev])
  have both: "⋀z z'. step s t op = Some z ⟹ step s' t op = Some z' ⟹ ni_equiv G idl u z z'"
  proof -
    fix z z' assume a: "step s t op = Some z" and b: "step s' t op = Some z'"
    show "ni_equiv G idl u z z'"
    proof (cases u)
      case None
      have "sched_pos s z" by (rule SP[OF a])
      moreover have "sched_pos s' z'" by (rule SP'[OF b])
      ultimately show ?thesis using sps None by (simp add: ni_equiv_def sched_pos_def)
    next
      case (Some l)
      have "ni_eq G idl l s s'" using eu Some by (simp add: ni_equiv_def)
      from TR[OF this a] b show ?thesis using Some by (auto simp: ni_equiv_def)
    qed
  qed
  show ?thesis
  proof (cases "lab G t = cur_dom s ∧ authorised G s t op ∧ gate s")
    case g: True
    show ?thesis
    proof (cases "step s t op")
      case (Some z)
      from TR[OF ev Some] obtain z' where b: "step s' t op = Some z'" by blast
      have "gate s = gate s'" by (rule GT[OF Some b])
      with g cd AU[OF Some b] have g': "lab G t = cur_dom s' ∧ authorised G s' t op ∧ gate s'" by simp
      have "capstep G gate s t op = z" by (rule capstep_some[of G t _ op gate, OF g Some])
      moreover have "capstep G gate s' t op = z'" by (rule capstep_some[of G t _ op gate, OF g' b])
      ultimately show ?thesis using both[OF Some b] by simp
    next
      case n1: None
      have c1: "capstep G gate s t op = s" by (rule capstep_none[of G t _ op gate, OF g n1])
      show ?thesis
      proof (cases "lab G t = cur_dom s' ∧ authorised G s' t op ∧ gate s'")
        case g': True
        show ?thesis
        proof (cases "step s' t op")
          case (Some z')
          from TR'[OF ev' Some] obtain z where "step s t op = Some z" by blast
          with n1 show ?thesis by simp
        next
          case n2: None
          have "capstep G gate s' t op = s'" by (rule capstep_none[of G t _ op gate, OF g' n2])
          then show ?thesis using c1 eu by simp
        qed
      next
        case g': False
        have "capstep G gate s' t op = s'" by (rule capstep_off[of G t _ op gate, OF g'])
        then show ?thesis using c1 eu by simp
      qed
    qed
  next
    case g: False
    have c1: "capstep G gate s t op = s" by (rule capstep_off[of G t _ op gate, OF g])
    show ?thesis
    proof (cases "lab G t = cur_dom s' ∧ authorised G s' t op ∧ gate s'")
      case g': True
      show ?thesis
      proof (cases "step s' t op")
        case (Some z')
        from TR'[OF ev' Some] obtain z where a: "step s t op = Some z" by blast
        have "gate s = gate s'" by (rule GT[OF a Some])
        with g' cd AU[OF a Some] have "lab G t = cur_dom s ∧ authorised G s t op ∧ gate s" by simp
        with g show ?thesis by simp
      next
        case n2: None
        have "capstep G gate s' t op = s'" by (rule capstep_none[of G t _ op gate, OF g' n2])
        then show ?thesis using c1 eu by simp
      qed
    next
      case g': False
      have "capstep G gate s' t op = s'" by (rule capstep_off[of G t _ op gate, OF g'])
      then show ?thesis using c1 eu by simp
    qed
  qed
qed


section ‹Invariant preservation for operations that only touch thread records›

lemma dom_keep:
  assumes ts: "tcbs s t = Some tc" and dm: "tcb_dom tc' = tcb_dom tc" and tz: "tcbs z = (tcbs s)(t ↦ tc')"
    and h: "tcbs z x = Some c"
  shows "∃tc0. tcbs s x = Some tc0 ∧ tcb_dom c = tcb_dom tc0"
proof (cases "x = t")
  case True with h tz ts dm show ?thesis by auto
next
  case False with h tz show ?thesis by auto
qed

lemma ni_inv_gen:
  assumes inv: "ni_inv G idl s" and au: "authorised G s t op" and st: "step s t op = Some s1"
    and tc: "⋀x tc. tcbs s1 x = Some tc ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_dom tc = tcb_dom tc0"
    and cu: "cur s1 = cur s" "cur_dom s1 = cur_dom s"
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
    from tc[OF h] obtain tc0 where "tcbs s x = Some tc0" "tcb_dom tc = tcb_dom tc0" by blast
    with dm show "tcb_dom tc = lab G x" by simp
  qed
  have idn1: "tcbs s1 idl = None"
  proof (rule ccontr)
    assume "tcbs s1 idl ≠ None"
    then obtain tc where "tcbs s1 idl = Some tc" by blast
    from tc[OF this] idn show False by auto
  qed
  show ?thesis unfolding ni_inv_def using ic1 R1 dm1 idn1 co cu by simp
qed

lemma lr_gen:
  assumes i: "ni2_inv G idl s" and au: "authorised G s t op" and st: "step s t op = Some s1"
    and nf: "¬ lflow G (lab G t) l"
  shows "ni_eq G idl l s s1"
proof -
  have ic: "inv_caps s" and R: "pas_refined G s" using i unfolding ni2_inv_def ni_inv_def by blast+
  have P: "pas_cdt G s" using i unfolding ni2_inv_def by blast
  have it: "integrity G (lab G t) s s1" using step_integrity[OF ic R au st] by blast
  show ?thesis by (rule integ_ni_eq[OF P it nf])
qed

lemma sp_gen:
  assumes i: "ni2_inv G idl s" and au: "authorised G s t op" and st: "step s t op = Some s1"
  shows "sched_pos s s1"
proof -
  have ic: "inv_caps s" and R: "pas_refined G s" using i unfolding ni2_inv_def ni_inv_def by blast+
  have it: "integrity G (lab G t) s s1" using step_integrity[OF ic R au st] by blast
  show ?thesis using it unfolding integrity_def sched_pos_def by simp
qed

section ‹Pointwise update lemmas for ni_eq›

lemma cur_view_cong: "cur s1 = cur s ⟹ cur_view G idl l s1 = cur_view G idl l s"
  by (simp add: cur_view_def)

lemma ni_eq_tcb_upd:
  assumes e: "ni_eq G idl l s s'" and tt: "⋀x. lflow G (lab G x) l ⟹ T x = T' x"
  shows "ni_eq G idl l (s⦇ tcbs := T ⦈) (s'⦇ tcbs := T' ⦈)"
proof (rule ni_eq_intro)
  show "sched_pos (s⦇ tcbs := T ⦈) (s'⦇ tcbs := T' ⦈)" using ni_eqD(1)[OF e] unfolding sched_pos_def by simp
next
  have "cur_view G idl l (s⦇ tcbs := T ⦈) = cur_view G idl l s" "cur_view G idl l (s'⦇ tcbs := T' ⦈) = cur_view G idl l s'"
    by (rule cur_view_cong, simp)+
  then show "cur_view G idl l (s⦇ tcbs := T ⦈) = cur_view G idl l (s'⦇ tcbs := T' ⦈)" using ni_eqD(2)[OF e] by simp
next
  fix x assume "lflow G (lab G x) l" then show "tcbs (s⦇ tcbs := T ⦈) x = tcbs (s'⦇ tcbs := T' ⦈) x" using tt by simp
next
  fix x assume "lflow G (lab G x) l" then show "eps (s⦇ tcbs := T ⦈) x = eps (s'⦇ tcbs := T' ⦈) x" using ni_eqD(4)[OF e] by simp
next
  fix x assume "lflow G (lab G x) l" then show "ntfns (s⦇ tcbs := T ⦈) x = ntfns (s'⦇ tcbs := T' ⦈) x" using ni_eqD(5)[OF e] by simp
next
  fix x assume "lflow G (lab G x) l" then show "cnodes (s⦇ tcbs := T ⦈) x = cnodes (s'⦇ tcbs := T' ⦈) x" using ni_eqD(6)[OF e] by simp
next
  fix x assume "lflow G (lab G x) l" then show "vcpus (s⦇ tcbs := T ⦈) x = vcpus (s'⦇ tcbs := T' ⦈) x" using ni_eqD(7)[OF e] by simp
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) l" then show "caps (s⦇ tcbs := T ⦈) sl = caps (s'⦇ tcbs := T' ⦈) sl" using ni_eqD(8)[OF e] by simp
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) l" then show "cdt (s⦇ tcbs := T ⦈) sl = cdt (s'⦇ tcbs := T' ⦈) sl" using ni_eqD(9)[OF e] by simp
next
  fix i assume "lflow G (ilab G i) l" then show "irq_ntfn (s⦇ tcbs := T ⦈) i = irq_ntfn (s'⦇ tcbs := T' ⦈) i" using ni_eqD(10)[OF e] by simp
next
  fix i assume "lflow G (ilab G i) l" then show "irq_state (s⦇ tcbs := T ⦈) i = irq_state (s'⦇ tcbs := T' ⦈) i" using ni_eqD(11)[OF e] by simp
qed

lemma ni_eq_irq_upd:
  assumes e: "ni_eq G idl l s s'" and a: "⋀i. lflow G (ilab G i) l ⟹ IN i = IN' i"
    and b: "⋀i. lflow G (ilab G i) l ⟹ IS i = IS' i"
  shows "ni_eq G idl l (s⦇ irq_ntfn := IN, irq_state := IS ⦈) (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈)"
proof (rule ni_eq_intro)
  show "sched_pos (s⦇ irq_ntfn := IN, irq_state := IS ⦈) (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈)"
    using ni_eqD(1)[OF e] unfolding sched_pos_def by simp
next
  have "cur_view G idl l (s⦇ irq_ntfn := IN, irq_state := IS ⦈) = cur_view G idl l s"
       "cur_view G idl l (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) = cur_view G idl l s'"
    by (rule cur_view_cong, simp)+
  then show "cur_view G idl l (s⦇ irq_ntfn := IN, irq_state := IS ⦈) = cur_view G idl l (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈)"
    using ni_eqD(2)[OF e] by simp
next
  fix x assume "lflow G (lab G x) l" then show "tcbs (s⦇ irq_ntfn := IN, irq_state := IS ⦈) x = tcbs (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) x" using ni_eqD(3)[OF e] by simp
next
  fix x assume "lflow G (lab G x) l" then show "eps (s⦇ irq_ntfn := IN, irq_state := IS ⦈) x = eps (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) x" using ni_eqD(4)[OF e] by simp
next
  fix x assume "lflow G (lab G x) l" then show "ntfns (s⦇ irq_ntfn := IN, irq_state := IS ⦈) x = ntfns (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) x" using ni_eqD(5)[OF e] by simp
next
  fix x assume "lflow G (lab G x) l" then show "cnodes (s⦇ irq_ntfn := IN, irq_state := IS ⦈) x = cnodes (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) x" using ni_eqD(6)[OF e] by simp
next
  fix x assume "lflow G (lab G x) l" then show "vcpus (s⦇ irq_ntfn := IN, irq_state := IS ⦈) x = vcpus (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) x" using ni_eqD(7)[OF e] by simp
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) l" then show "caps (s⦇ irq_ntfn := IN, irq_state := IS ⦈) sl = caps (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) sl" using ni_eqD(8)[OF e] by simp
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) l" then show "cdt (s⦇ irq_ntfn := IN, irq_state := IS ⦈) sl = cdt (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) sl" using ni_eqD(9)[OF e] by simp
next
  fix i assume "lflow G (ilab G i) l" then show "irq_ntfn (s⦇ irq_ntfn := IN, irq_state := IS ⦈) i = irq_ntfn (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) i" using a by simp
next
  fix i assume "lflow G (ilab G i) l" then show "irq_state (s⦇ irq_ntfn := IN, irq_state := IS ⦈) i = irq_state (s'⦇ irq_ntfn := IN', irq_state := IS' ⦈) i" using b by simp
qed

section ‹The actor is the same thread in equivalent states›

lemma actor_transfer:
  assumes i1: "ni_inv G idl s" and ev: "ni_eq G idl (lab G t) s s'"
    and cs: "cur s = t" and ts: "tstate s t = Some Running"
  shows "cur s' = t ∧ tstate s' t = Some Running ∧ tcbs s t = tcbs s' t"
proof -
  have idn: "tcbs s idl = None" using i1 unfolding ni_inv_def by blast
  have tne: "t ≠ idl" using ts idn by (auto simp: tstate_def)
  have cvs: "cur_view G idl (lab G t) s = Some t" using cs tne by (simp add: cur_view_def)
  have cs': "cur s' = t" using ni_eqD(2)[OF ev] cvs by (auto simp: cur_view_def split: if_splits)
  have tt: "tcbs s t = tcbs s' t" using ni_eqD(3)[OF ev, of t] by simp
  have ts': "tstate s' t = Some Running" using ts tt by (simp add: tstate_def)
  show ?thesis using cs' ts' tt by blast
qed

section ‹Fault›

lemma fault_step_form:
  assumes st: "step s t (OpFault f) = Some z"
  shows "cur s = t ∧ tstate s t = Some Running ∧ fault_op s t f = Some z"
  using st by (auto simp: step_def split: if_splits)

lemma fault_op_form:
  assumes op: "fault_op s t f = Some z"
  shows "∃tc. tcbs s t = Some tc ∧ tcb_state tc = Running ∧
           z = s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈"
  using op by (auto simp: fault_op_def split: option.splits if_splits)

lemma tr_fault:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and h: "ni_eq G idl l s s'" and st: "step s t (OpFault f) = Some z"
  shows "∃z'. step s' t (OpFault f) = Some z' ∧ ni_eq G idl l z z'"
proof -
  have j1: "ni_inv G idl s" using i1 by (simp add: ni2_inv_def)
  from fault_step_form[OF st] have cs: "cur s = t" and ts: "tstate s t = Some Running" and op: "fault_op s t f = Some z" by blast+
  from actor_transfer[OF j1 ev cs ts] have cs': "cur s' = t" and ts': "tstate s' t = Some Running" and tt: "tcbs s t = tcbs s' t" by blast+
  from fault_op_form[OF op] obtain tc where tc: "tcbs s t = Some tc" and rn: "tcb_state tc = Running"
    and z: "z = s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈" by blast
  have tc': "tcbs s' t = Some tc" using tc tt by simp
  define z' where "z' = s'⦇ tcbs := (tcbs s')(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈"
  have op': "fault_op s' t f = Some z'" using tc' rn by (simp add: fault_op_def z'_def)
  have st': "step s' t (OpFault f) = Some z'" using cs' ts' op' by (simp add: step_def)
  have "ni_eq G idl l z z'" unfolding z z'_def
  proof (rule ni_eq_tcb_upd[OF h])
    fix x assume vx: "lflow G (lab G x) l"
    show "((tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈)) x = ((tcbs s')(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈)) x"
      using ni_eqD(3)[OF h vx] by simp
  qed
  with st' show ?thesis by blast
qed

lemma fault_authorised: "authorised G s t (OpFault f)" by (simp add: authorised_def)

lemma ni_inv_fault:
  assumes i: "ni_inv G idl s" and st: "step s t (OpFault f) = Some z"
  shows "ni_inv G idl z"
proof -
  from fault_step_form[OF st] have op: "fault_op s t f = Some z" by blast
  from fault_op_form[OF op] obtain tc where ts: "tcbs s t = Some tc"
    and z: "z = s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈" by blast
  show ?thesis
  proof (rule ni_inv_gen[OF i fault_authorised st])
    fix x c assume h: "tcbs z x = Some c"
    show "∃tc0. tcbs s x = Some tc0 ∧ tcb_dom c = tcb_dom tc0"
      by (rule dom_keep[OF ts _ _ h]) (simp_all add: z)
  next
    show "cur z = cur s" "cur_dom z = cur_dom s" by (simp_all add: z)
  qed
qed

section ‹Restart›

lemma restart_step_form:
  assumes st: "step s t (OpRestart sl) = Some z"
  shows "cur s = t ∧ tstate s t = Some Running ∧
         (∃tt. in_cspace s t sl ∧ caps s sl = ThreadCap tt ∧ restart_op s tt = Some z)"
proof -
  have g: "cur s = t ∧ tstate s t = Some Running" using st by (auto simp: step_def split: if_splits)
  from step_forms(6)[OF st] show ?thesis using g by blast
qed

lemma restart_op_form:
  assumes op: "restart_op s tt = Some z"
  shows "∃tc. tcbs s tt = Some tc ∧ tcb_state tc = BlockedFault ∧
           z = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈"
  using op by (auto simp: restart_op_def split: option.splits if_splits)

lemma tr_restart:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and h: "ni_eq G idl l s s'" and st: "step s t (OpRestart sl) = Some z"
  shows "∃z'. step s' t (OpRestart sl) = Some z' ∧ ni_eq G idl l z z'"
proof -
  have j1: "ni_inv G idl s" using i1 by (simp add: ni2_inv_def)
  have R: "pas_refined G s" using j1 unfolding ni_inv_def by blast
  have P: "pas_heap G s" using pas_refinedD[OF R] by simp
  from restart_step_form[OF st] obtain tt where cs: "cur s = t" and ts: "tstate s t = Some Running"
    and ic: "in_cspace s t sl" and cp: "caps s sl = ThreadCap tt" and op: "restart_op s tt = Some z" by blast
  from actor_transfer[OF j1 ev cs ts] have cs': "cur s' = t" and ts': "tstate s' t = Some Running" by blast+
  have ic': "in_cspace s' t sl" by (rule in_cspace_transfer[OF R P ev ic])
  have vis: "lflow G (lab G (fst sl)) (lab G t)" by (rule slot_visible_to_actor[OF R ic])
  have cp': "caps s' sl = ThreadCap tt" using ni_eqD(8)[OF ev vis] cp by simp
  have ctl: "Control ∈ pol G (lab G t) (lab G tt)" using cap_auth_in[OF R ic, of Control tt] cp by simp
  have vt: "lflow G (lab G tt) (lab G t)" by (rule lflow_back_control[OF ctl])
  have tte: "tcbs s tt = tcbs s' tt" using ni_eqD(3)[OF ev vt] .
  from restart_op_form[OF op] obtain tc where tc: "tcbs s tt = Some tc" and bf: "tcb_state tc = BlockedFault"
    and z: "z = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈" by blast
  have tc': "tcbs s' tt = Some tc" using tc tte by simp
  define z' where "z' = s'⦇ tcbs := (tcbs s')(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈"
  have op': "restart_op s' tt = Some z'" using tc' bf by (simp add: restart_op_def z'_def)
  have st': "step s' t (OpRestart sl) = Some z'" using cs' ts' ic' cp' op' by (simp add: step_def)
  have "ni_eq G idl l z z'" unfolding z z'_def
  proof (rule ni_eq_tcb_upd[OF h])
    fix x assume vx: "lflow G (lab G x) l"
    show "((tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈)) x = ((tcbs s')(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈)) x"
      using ni_eqD(3)[OF h vx] by simp
  qed
  with st' show ?thesis by blast
qed

lemma restart_authorised: "authorised G s t (OpRestart sl)" by (simp add: authorised_def)

lemma ni_inv_restart:
  assumes i: "ni_inv G idl s" and st: "step s t (OpRestart sl) = Some z"
  shows "ni_inv G idl z"
proof -
  from restart_step_form[OF st] obtain tt where op: "restart_op s tt = Some z" by blast
  from restart_op_form[OF op] obtain tc where ts: "tcbs s tt = Some tc"
    and z: "z = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈" by blast
  show ?thesis
  proof (rule ni_inv_gen[OF i restart_authorised st])
    fix x c assume h: "tcbs z x = Some c"
    show "∃tc0. tcbs s x = Some tc0 ∧ tcb_dom c = tcb_dom tc0"
      by (rule dom_keep[OF ts _ _ h]) (simp_all add: z)
  next
    show "cur z = cur s" "cur_dom z = cur_dom s" by (simp_all add: z)
  qed
qed

section ‹IRQ handler binding›

lemma irqh_step_form:
  assumes st: "step s t (OpIrqHandler hs i ns) = Some z"
  shows "cur s = t ∧ tstate s t = Some Running ∧
         (∃n bd r. in_cspace s t hs ∧ in_cspace s t ns ∧ caps s hs = IrqHandlerCap i
            ∧ caps s ns = NotificationCap n bd r ∧ Write ∈ r ∧ irq_set_handler_op s i n = Some z)"
proof -
  have g: "cur s = t ∧ tstate s t = Some Running" using st by (auto simp: step_def split: if_splits)
  from step_forms(7)[OF st] show ?thesis using g by blast
qed

lemma irqh_op_form:
  assumes op: "irq_set_handler_op s i n = Some z"
  shows "ntfns s n ≠ None ∧ z = s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈"
  using op by (auto simp: irq_set_handler_op_def split: if_splits)

lemma tr_irqh:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and h: "ni_eq G idl l s s'" and st: "step s t (OpIrqHandler hs i ns) = Some z"
  shows "∃z'. step s' t (OpIrqHandler hs i ns) = Some z' ∧ ni_eq G idl l z z'"
proof -
  have j1: "ni_inv G idl s" using i1 by (simp add: ni2_inv_def)
  have R: "pas_refined G s" using j1 unfolding ni_inv_def by blast
  have P: "pas_heap G s" using pas_refinedD[OF R] by simp
  have ic2: "inv_caps s'" using i2 unfolding ni2_inv_def ni_inv_def by blast
  from irqh_step_form[OF st] obtain n bd r where cs: "cur s = t" and ts: "tstate s t = Some Running"
    and ich: "in_cspace s t hs" and icn: "in_cspace s t ns" and cph: "caps s hs = IrqHandlerCap i"
    and cpn: "caps s ns = NotificationCap n bd r" and w: "Write ∈ r" and op: "irq_set_handler_op s i n = Some z" by blast
  from actor_transfer[OF j1 ev cs ts] have cs': "cur s' = t" and ts': "tstate s' t = Some Running" by blast+
  have ich': "in_cspace s' t hs" by (rule in_cspace_transfer[OF R P ev ich])
  have icn': "in_cspace s' t ns" by (rule in_cspace_transfer[OF R P ev icn])
  have vh: "lflow G (lab G (fst hs)) (lab G t)" by (rule slot_visible_to_actor[OF R ich])
  have vn: "lflow G (lab G (fst ns)) (lab G t)" by (rule slot_visible_to_actor[OF R icn])
  have cph': "caps s' hs = IrqHandlerCap i" using ni_eqD(8)[OF ev vh] cph by simp
  have cpn': "caps s' ns = NotificationCap n bd r" using ni_eqD(8)[OF ev vn] cpn by simp
  have "cap_valid s' (caps s' ns)" using inv_capsD(4)[OF ic2] .
  then have nn: "ntfns s' n ≠ None" using cpn' by simp
  have z: "z = s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈" using irqh_op_form[OF op] by blast
  define z' where "z' = s'⦇ irq_ntfn := (irq_ntfn s')(i ↦ n), irq_state := (irq_state s')(i := IRQSignal) ⦈"
  have op': "irq_set_handler_op s' i n = Some z'" using nn by (simp add: irq_set_handler_op_def z'_def)
  have st': "step s' t (OpIrqHandler hs i ns) = Some z'"
    using cs' ts' ich' icn' cph' cpn' w op' by (simp add: step_def)
  have "ni_eq G idl l z z'" unfolding z z'_def
  proof (rule ni_eq_irq_upd[OF h])
    fix j assume vj: "lflow G (ilab G j) l"
    show "((irq_ntfn s)(i ↦ n)) j = ((irq_ntfn s')(i ↦ n)) j" using ni_eqD(10)[OF h vj] by simp
  next
    fix j assume vj: "lflow G (ilab G j) l"
    show "((irq_state s)(i := IRQSignal)) j = ((irq_state s')(i := IRQSignal)) j" using ni_eqD(11)[OF h vj] by simp
  qed
  with st' show ?thesis by blast
qed

lemma irqh_au_agree:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and st: "step s t (OpIrqHandler hs i ns) = Some a" and st': "step s' t (OpIrqHandler hs i ns) = Some b"
  shows "authorised G s t (OpIrqHandler hs i ns) = authorised G s' t (OpIrqHandler hs i ns)"
proof -
  have j1: "ni_inv G idl s" using i1 by (simp add: ni2_inv_def)
  have R: "pas_refined G s" using j1 unfolding ni_inv_def by blast
  from irqh_step_form[OF st] obtain n bd r where icn: "in_cspace s t ns" by blast
  from irqh_step_form[OF st] obtain n bd r where cpn: "caps s ns = NotificationCap n bd r" by blast
  have vn: "lflow G (lab G (fst ns)) (lab G t)" by (rule slot_visible_to_actor[OF R icn])
  have "caps s' ns = caps s ns" using ni_eqD(8)[OF ev vn] by simp
  then show ?thesis by (simp add: authorised_def)
qed

lemma ni_inv_irqh:
  assumes i: "ni2_inv G idl s" and au: "authorised G s t (OpIrqHandler hs j ns)" and st: "step s t (OpIrqHandler hs j ns) = Some z"
  shows "ni_inv G idl z"
proof -
  have j1: "ni_inv G idl s" using i by (simp add: ni2_inv_def)
  from irqh_step_form[OF st] obtain n bd r where op: "irq_set_handler_op s j n = Some z" by blast
  from irqh_op_form[OF op] have z: "z = s⦇ irq_ntfn := (irq_ntfn s)(j ↦ n), irq_state := (irq_state s)(j := IRQSignal) ⦈" by blast
  show ?thesis
  proof (rule ni_inv_gen[OF j1 au st])
    fix x c assume "tcbs z x = Some c"
    then show "∃tc0. tcbs s x = Some tc0 ∧ tcb_dom c = tcb_dom tc0" by (auto simp: z)
  next
    show "cur z = cur s" "cur_dom z = cur_dom s" by (simp_all add: z)
  qed
qed


section ‹Every IRQ binding names a live notification›

text ‹The hardware IRQ action needs one more invariant than the user operations: a bound IRQ's
  notification exists (the spec's `irq_set_handler_op` checks it, and no operation destroys objects).›
definition irq_live :: "kstate ⇒ bool" where
  "irq_live s ≡ ∀i n. irq_ntfn s i = Some n ⟶ ntfns s n ≠ None"

definition ni3_inv :: "aag ⇒ oid ⇒ kstate ⇒ bool" where
  "ni3_inv G idl s ≡ ni2_inv G idl s ∧ irq_live s"

lemma irq_live_cong: "ntfns s1 = ntfns s ⟹ irq_ntfn s1 = irq_ntfn s ⟹ irq_live s1 = irq_live s"
  by (simp add: irq_live_def)

lemma irq_live_shape:
  assumes il: "irq_live s" and sh: "same_shape s s1" and ir: "irq_ntfn s1 = irq_ntfn s"
  shows "irq_live s1"
proof -
  have "⋀x. (ntfns s1 x = None) = (ntfns s x = None)" using sh unfolding same_shape_def by blast
  then show ?thesis using il ir unfolding irq_live_def by metis
qed

lemma irq_live_frame:
  assumes il: "irq_live s" and fr: "ntfns s1 = ntfns s" "irq_ntfn s1 = irq_ntfn s"
  shows "irq_live s1"
  using il fr by (simp add: irq_live_def)

lemma irq_live_tick: "irq_live s ⟹ irq_live (ni_tick idl s)"
proof -
  assume il: "irq_live s"
  have "ntfns (ni_tick idl s) = ntfns s ∧ irq_ntfn (ni_tick idl s) = irq_ntfn s"
    by (auto simp: ni_tick_def dom_advance_def yield_def set_state_def Let_def split: if_splits option.splits)
  then show ?thesis using il by (simp add: irq_live_def)
qed

lemma irq_live_sched: "irq_live s ⟹ irq_live (sched_apply s t)"
proof -
  assume il: "irq_live s"
  have "ntfns (sched_apply s t) = ntfns s ∧ irq_ntfn (sched_apply s t) = irq_ntfn s"
    by (auto simp: sched_apply_def yield_def set_state_def charge_def split: if_splits option.splits)
  then show ?thesis using il by (simp add: irq_live_def)
qed

lemma irq_live_step:
  assumes il: "irq_live s" and st: "step s t op = Some z"
  shows "irq_live z"
proof (cases op)
  case (OpCopy src dst rs b)
  from step_forms(9)[OF st[unfolded OpCopy]] have "cap_derive_op s src dst rs b = Some z" by blast
  from derive_frame[OF this] show ?thesis using il by (auto simp: cap_frame_def irq_live_def)
next
  case (OpMove src dst)
  from step_forms(10)[OF st[unfolded OpMove]] have "cap_move_op s src dst = Some z" by blast
  from move_frame[OF this] show ?thesis using il by (auto simp: cap_frame_def irq_live_def)
next
  case (OpDelete sl)
  from step_forms(11)[OF st[unfolded OpDelete]] have "cap_delete_op s sl = Some z" by blast
  from delete_frame[OF this] show ?thesis using il by (auto simp: cap_frame_def irq_live_def)
next
  case (OpRevoke sl)
  from step_forms(12)[OF st[unfolded OpRevoke]] have "cap_revoke_op s sl = Some z" by blast
  from revoke_frame[OF this] show ?thesis using il by (auto simp: cap_frame_def irq_live_def)
next
  case (OpRetype us dst ty)
  from step_forms(13)[OF st[unfolded OpRetype]] have op: "retype_op s us dst ty = Some z" by blast
  from retype_form[OF op] obtain b sz fr where z: "z = (new_obj s (b + fr) ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈" by blast
  show ?thesis using il by (cases ty) (auto simp: z irq_live_def new_obj_def)
next
  case (OpSend sl m)
  from step_forms(1)[OF st[unfolded OpSend]] obtain e bd r where op: "send_op s t e bd m = Some z" by blast
  show ?thesis by (rule irq_live_shape[OF il send_shape[OF op]]) (use send_frame(1)[OF op] in ‹simp add: ipc_frame_def›)
next
  case (OpRecv sl)
  from step_forms(2)[OF st[unfolded OpRecv]] obtain e bd r where op: "recv_op s t e = Some z" by blast
  show ?thesis by (rule irq_live_shape[OF il recv_shape[OF op]]) (use recv_frame(1)[OF op] in ‹simp add: ipc_frame_def›)
next
  case (OpSignal sl)
  from step_forms(3)[OF st[unfolded OpSignal]] obtain n bd r where op: "signal_op s n bd = Some z" by blast
  show ?thesis by (rule irq_live_shape[OF il signal_shape[OF op]]) (rule signal_frame(6)[OF op])
next
  case (OpWait sl)
  from step_forms(4)[OF st[unfolded OpWait]] obtain n bd r where op: "wait_op s t n = Some z" by blast
  show ?thesis by (rule irq_live_shape[OF il wait_shape[OF op]]) (use wait_frame(1)[OF op] in ‹simp add: ipc_frame_def›)
next
  case (OpSetPrio sl p)
  from step_forms(5)[OF st[unfolded OpSetPrio]] obtain tt where op: "set_prio_op s t tt p = Some z" by blast
  have "ntfns z = ntfns s ∧ irq_ntfn z = irq_ntfn s" using op by (auto simp: set_prio_op_def split: option.splits if_splits)
  then show ?thesis using il by (simp add: irq_live_def)
next
  case (OpRestart sl)
  from restart_step_form[OF st[unfolded OpRestart]] obtain tt where op: "restart_op s tt = Some z" by blast
  from restart_op_form[OF op] obtain tc where z: "z = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈" by blast
  show ?thesis using il by (simp add: z irq_live_def)
next
  case (OpFault f)
  from fault_step_form[OF st[unfolded OpFault]] have op: "fault_op s t f = Some z" by blast
  from fault_op_form[OF op] obtain tc where z: "z = s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈" by blast
  show ?thesis using il by (simp add: z irq_live_def)
next
  case (OpIrqHandler hs i ns)
  from irqh_step_form[OF st[unfolded OpIrqHandler]] obtain n bd r where op: "irq_set_handler_op s i n = Some z" by blast
  from irqh_op_form[OF op] have nn: "ntfns s n ≠ None" and z: "z = s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈" by blast+
  show ?thesis using il nn by (auto simp: z irq_live_def)
next
  case (OpVcpuBind vs ts)
  from step_forms(8)[OF st[unfolded OpVcpuBind]] obtain v tt where op: "vcpu_bind_op s v tt = Some z" by blast
  have "ntfns z = ntfns s ∧ irq_ntfn z = irq_ntfn s" using op by (auto simp: vcpu_bind_op_def split: option.splits if_splits)
  then show ?thesis using il by (simp add: irq_live_def)
qed

section ‹The hardware IRQ action›

definition irq_step :: "kstate ⇒ irq ⇒ kstate" where
  "irq_step s i ≡ (if irq_state s i = IRQSignal then (case irq_event_op s i of Some z ⇒ z | None ⇒ s) else s)"

lemma irq_event_form:
  assumes op: "irq_event_op s i = Some z"
  shows "∃n s2. irq_ntfn s i = Some n ∧ signal_op s n (Suc i) = Some s2 ∧ z = s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈"
  using op by (auto simp: irq_event_op_def split: option.splits)

lemma irq_event_frame:
  assumes op: "irq_event_op s i = Some z"
  shows "caps z = caps s" "cdt z = cdt s" "cnodes z = cnodes s" "eps z = eps s" "vcpus z = vcpus s"
    "irq_ntfn z = irq_ntfn s" "cur z = cur s" "cur_dom z = cur_dom s"
    "dom_sched z = dom_sched s" "dom_idx z = dom_idx s" "dom_left z = dom_left s"
    "irq_state z = (irq_state s)(i := IRQMasked)"
proof -
  from irq_event_form[OF op] obtain n s2 where op2: "signal_op s n (Suc i) = Some s2" and z: "z = s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈" by blast
  note fr = signal_frame[OF op2]
  show "caps z = caps s" "cdt z = cdt s" "cnodes z = cnodes s" "eps z = eps s" "vcpus z = vcpus s"
    "irq_ntfn z = irq_ntfn s" "cur z = cur s" "cur_dom z = cur_dom s"
    "dom_sched z = dom_sched s" "dom_idx z = dom_idx s" "dom_left z = dom_left s"
    "irq_state z = (irq_state s)(i := IRQMasked)"
    using fr by (simp_all add: z)
qed

lemma irq_pas_heap_flow:
  assumes R: "pas_refined G s" and b: "irq_ntfn s i = Some n"
  shows "lflow G (ilab G i) (lab G n)"
proof -
  have "Signal ∈ pol G (ilab G i) (lab G n)" using pas_refinedD(3)[OF R] b unfolding pas_heap_def by blast
  then have "pol G (ilab G i) (lab G n) ≠ {}" by auto
  then show ?thesis by (rule lflow_fwd)
qed

lemma signal_pas_refined:
  assumes R: "pas_refined G s" and op: "signal_op s n bd' = Some s'"
  shows "pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  from op obtain nf where nf: "ntfns s n = Some nf" by (auto simp: signal_op_def split: option.splits)
  show ?thesis
  proof (cases "wait_head nf")
    case (Some p)
    obtain w' ws where p: "p = (w', ws)" by (cases p)
    with Some have hd: "wait_head nf = Some (w', ws)" by simp
    from wait_headD[OF hd] nf have eq: "ntfns s n = Some (WaitNtfn (w' # ws))" by simp
    let ?S = "(wake s w' 0 bd')⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈"
    have s': "s' = ?S" using op nf hd by (simp add: signal_op_def)
    have nqs: "ntfq s n = w' # ws" using eq by (simp add: ntfq_def)
    show ?thesis
      unfolding pas_refined_def s'
    proof (intro conjI)
      show "pol_wf G" by (rule wf)
      show "pas_caps G (caps ?S)" using pc by simp
      show "pas_heap G ?S"
      proof (rule pas_heap_gen[OF ph])
        fix y tc r' assume "tcbs ?S y = Some tc" "tcb_croot tc = Some r'"
        then show "∃tc0. tcbs s y = Some tc0 ∧ tcb_croot tc0 = Some r'" by (rule cr_wake_n)
      next
        fix y e' assume "y ∈ set (sendq ?S e')" then show "y ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G y) (lab G e')" by (simp add: sendq_def)
      next
        fix y e' assume "y ∈ set (recvq ?S e')" then show "y ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G y) (lab G e')" by (simp add: recvq_def)
      next
        fix y m assume y: "y ∈ set (ntfq ?S m)"
        have "⋀z. z ∈ set ws ⟹ z ∈ set (ntfq s n)" using nqs by simp
        with y show "y ∈ set (ntfq s m) ∨ Wait ∈ pol G (lab G y) (lab G m)"
          by (cases "m = n") (auto simp: ntfq_def mk_wait_def split: if_splits)
      next
        fix i m assume "irq_ntfn ?S i = Some m" then show "irq_ntfn s i = Some m ∨ Signal ∈ pol G (ilab G i) (lab G m)" by simp
      qed
    qed
  next
    case None
    define nf' where "nf' = (case nf of ActiveNtfn b ⇒ ActiveNtfn (max b bd') | _ ⇒ ActiveNtfn bd')"
    have nf': "s' = s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈"
      using op nf None by (cases nf) (auto simp: signal_op_def nf'_def)
    have nf'_not_wait: "(case nf' of WaitNtfn q ⇒ q | _ ⇒ []) = []" unfolding nf'_def by (cases nf) auto
    show ?thesis
      unfolding pas_refined_def nf'
    proof (intro conjI)
      show "pol_wf G" by (rule wf)
      show "pas_caps G (caps (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈))" using pc by simp
      show "pas_heap G (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈)"
      proof (rule pas_heap_gen[OF ph])
        fix y tc r' assume "tcbs (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) y = Some tc" "tcb_croot tc = Some r'"
        then show "∃tc0. tcbs s y = Some tc0 ∧ tcb_croot tc0 = Some r'" by auto
      next
        fix y e' assume "y ∈ set (sendq (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) e')" then show "y ∈ set (sendq s e') ∨ SyncSend ∈ pol G (lab G y) (lab G e')" by (simp add: sendq_def)
      next
        fix y e' assume "y ∈ set (recvq (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) e')" then show "y ∈ set (recvq s e') ∨ Receive ∈ pol G (lab G y) (lab G e')" by (simp add: recvq_def)
      next
        fix y m assume y: "y ∈ set (ntfq (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) m)"
        then show "y ∈ set (ntfq s m) ∨ Wait ∈ pol G (lab G y) (lab G m)"
          using nf'_not_wait by (cases "m = n") (auto simp: ntfq_def split: if_splits)
      next
        fix i m assume "irq_ntfn (s⦇ ntfns := (ntfns s)(n ↦ nf') ⦈) i = Some m" then show "irq_ntfn s i = Some m ∨ Signal ∈ pol G (ilab G i) (lab G m)" by simp
      qed
    qed
  qed
qed

lemma ni_inv_irq:
  assumes inv: "ni_inv G idl s" and op: "irq_event_op s i = Some z"
  shows "ni_inv G idl z"
proof -
  have ic: "inv_caps s" and R: "pas_refined G s"
    and dm: "⋀x tc. tcbs s x = Some tc ⟹ tcb_dom tc = lab G x" and co: "cur s = idl ∨ lab G (cur s) = cur_dom s"
    and idn: "tcbs s idl = None" using inv unfolding ni_inv_def by blast+
  from irq_event_form[OF op] obtain n s2 where op2: "signal_op s n (Suc i) = Some s2"
    and z: "z = s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈" by blast
  have sh: "same_shape s s2" by (rule signal_shape[OF op2])
  have sh2: "same_shape s z" using sh by (simp add: z same_shape_def)
  have ic1: "inv_caps z" by (rule inv_caps_shape[OF ic sh2])
  have "pas_refined G z = pas_refined G s2" by (simp add: z pas_refined_def pas_heap_def pas_caps_def sendq_def recvq_def ntfq_def)
  then have R1: "pas_refined G z" using signal_pas_refined[OF R op2] by simp
  have dm1: "⋀x tc. tcbs z x = Some tc ⟹ tcb_dom tc = lab G x"
  proof -
    fix x tc assume h: "tcbs z x = Some tc"
    from signal_tcb_form[OF op2, of x] show "tcb_dom tc = lab G x"
    proof
      assume "tcbs s2 x = tcbs s x" with h dm show ?thesis by (simp add: z)
    next
      assume "∃tc0. tcbs s x = Some tc0 ∧ tcbs s2 x = Some (tc0⦇ tcb_state := Ready, tcb_msg := 0, tcb_badge := Suc i ⦈)"
      then obtain tc0 where "tcbs s x = Some tc0" "tcbs s2 x = Some (tc0⦇ tcb_state := Ready, tcb_msg := 0, tcb_badge := Suc i ⦈)" by blast
      with h dm show ?thesis by (auto simp: z)
    qed
  qed
  have idn1: "tcbs z idl = None" using signal_tcb_form[OF op2, of idl] idn by (auto simp: z)
  show ?thesis unfolding ni_inv_def
    using ic1 R1 dm1 idn1 co irq_event_frame(7,8)[OF op] by simp
qed


section ‹The hardware IRQ action: invariant, local respect, step consistency›

lemma ni3_inv_irq_step:
  assumes i: "ni3_inv G idl s" shows "ni3_inv G idl (irq_step s i)"
proof (cases "irq_state s i = IRQSignal ∧ (∃z. irq_event_op s i = Some z)")
  case False
  then have "irq_step s i = s" by (auto simp: irq_step_def split: option.splits)
  then show ?thesis using i by simp
next
  case True
  then obtain z where g: "irq_state s i = IRQSignal" and op: "irq_event_op s i = Some z" by blast
  have c: "irq_step s i = z" by (simp add: irq_step_def g op)
  have i2: "ni2_inv G idl s" and il: "irq_live s" using i by (simp_all add: ni3_inv_def)
  have j1: "ni_inv G idl s" and P: "pas_cdt G s" using i2 by (simp_all add: ni2_inv_def)
  from irq_event_form[OF op] obtain n s2 where op2: "signal_op s n (Suc i) = Some s2"
    and z: "z = s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈" by blast
  have sh2: "same_shape s z" using signal_shape[OF op2] by (simp add: z same_shape_def)
  have "ni_inv G idl z" by (rule ni_inv_irq[OF j1 op])
  moreover have "pas_cdt G z" using P irq_event_frame(2)[OF op] by (simp add: pas_cdt_def)
  moreover have "irq_live z" by (rule irq_live_shape[OF il sh2 irq_event_frame(6)[OF op]])
  ultimately show ?thesis unfolding c by (simp add: ni3_inv_def ni2_inv_def)
qed

lemma lr_irq:
  assumes i: "ni_inv G idl s" and nf: "¬ lflow G (ilab G i) u"
  shows "ni_eq G idl u s (irq_step s i)"
proof (cases "irq_state s i = IRQSignal ∧ (∃z. irq_event_op s i = Some z)")
  case False
  then have "irq_step s i = s" by (auto simp: irq_step_def split: option.splits)
  then show ?thesis by (simp add: ni_eq_refl)
next
  case True
  then obtain z where g: "irq_state s i = IRQSignal" and op: "irq_event_op s i = Some z" by blast
  have c: "irq_step s i = z" by (simp add: irq_step_def g op)
  have R: "pas_refined G s" using i unfolding ni_inv_def by blast
  from irq_event_form[OF op] obtain n s2 where bn: "irq_ntfn s i = Some n" and op2: "signal_op s n (Suc i) = Some s2"
    and z: "z = s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈" by blast
  have fl: "lflow G (ilab G i) (lab G n)" by (rule irq_pas_heap_flow[OF R bn])
  have inv_n: "¬ lflow G (lab G n) u"
  proof
    assume "lflow G (lab G n) u"
    with fl have "lflow G (ilab G i) u" by (rule lflow_trans)
    with nf show False by blast
  qed
  note fr = irq_event_frame[OF op]
  show ?thesis unfolding c
  proof (rule ni_eq_intro)
    show "sched_pos s z" using fr by (simp add: sched_pos_def)
  next
    show "cur_view G idl u s = cur_view G idl u z" using fr by (simp add: cur_view_def)
  next
    fix x assume vx: "lflow G (lab G x) u" then show "tcbs s x = tcbs z x" using signal_invisible(1)[OF R op2 inv_n vx] by (simp add: z)
  next
    fix x assume "lflow G (lab G x) u" then show "eps s x = eps z x" using fr by simp
  next
    fix x assume vx: "lflow G (lab G x) u" then show "ntfns s x = ntfns z x" using signal_invisible(2)[OF R op2 inv_n vx] by (simp add: z)
  next
    fix x assume "lflow G (lab G x) u" then show "cnodes s x = cnodes z x" using fr by simp
  next
    fix x assume "lflow G (lab G x) u" then show "vcpus s x = vcpus z x" using fr by simp
  next
    fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps s sl = caps z sl" using fr by simp
  next
    fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt s sl = cdt z sl" using fr by simp
  next
    fix j assume "lflow G (ilab G j) u" then show "irq_ntfn s j = irq_ntfn z j" using fr by simp
  next
    fix j assume vj: "lflow G (ilab G j) u"
    have "j ≠ i" using vj nf by blast
    then show "irq_state s j = irq_state z j" using fr by simp
  qed
qed

lemma sc_irq:
  assumes i1: "ni3_inv G idl s" and i2: "ni3_inv G idl s'" and ev: "ni_eq G idl (ilab G i) s s'" and eu: "ni_eq G idl u s s'"
  shows "ni_eq G idl u (irq_step s i) (irq_step s' i)"
proof -
  have R: "pas_refined G s" and R': "pas_refined G s'" using i1 i2 unfolding ni3_inv_def ni2_inv_def ni_inv_def by blast+
  have il: "irq_live s" and il': "irq_live s'" using i1 i2 by (simp_all add: ni3_inv_def)
  have es: "irq_state s i = irq_state s' i" using ni_eqD(11)[OF ev lflow_refl] .
  have en: "irq_ntfn s i = irq_ntfn s' i" using ni_eqD(10)[OF ev lflow_refl] .
  show ?thesis
  proof (cases "irq_state s i = IRQSignal")
    case False
    then have "irq_step s i = s" "irq_step s' i = s'" using es by (simp_all add: irq_step_def)
    then show ?thesis using eu by simp
  next
    case g: True
    show ?thesis
    proof (cases "irq_ntfn s i")
      case None
      then have "irq_event_op s i = None" "irq_event_op s' i = None" using en by (simp_all add: irq_event_op_def)
      then have "irq_step s i = s" "irq_step s' i = s'" by (simp_all add: irq_step_def)
      then show ?thesis using eu by simp
    next
      case bn: (Some n)
      have bn': "irq_ntfn s' i = Some n" using en bn by simp
      have nn: "ntfns s n ≠ None" using il bn unfolding irq_live_def by blast
      have nn': "ntfns s' n ≠ None" using il' bn' unfolding irq_live_def by blast
      from signal_op_total[OF nn, of "Suc i"] obtain s2 where op2: "signal_op s n (Suc i) = Some s2" by blast
      from signal_op_total[OF nn', of "Suc i"] obtain s2' where op2': "signal_op s' n (Suc i) = Some s2'" by blast
      define z where "z = s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈"
      define z' where "z' = s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈"
      have op: "irq_event_op s i = Some z" using bn op2 by (simp add: irq_event_op_def z_def)
      have op': "irq_event_op s' i = Some z'" using bn' op2' by (simp add: irq_event_op_def z'_def)
      have g': "irq_state s' i = IRQSignal" using g es by simp
      have c1: "irq_step s i = z" by (simp add: irq_step_def g op)
      have c2: "irq_step s' i = z'" by (simp add: irq_step_def g' op')
      note f1 = signal_frame[OF op2]
      note f2 = signal_frame[OF op2']
      have pair: "⋀x. lflow G (lab G x) u ⟹ tcbs s2 x = tcbs s2' x ∧ ntfns s2 x = ntfns s2' x"
      proof -
        fix x assume vx: "lflow G (lab G x) u"
        show "tcbs s2 x = tcbs s2' x ∧ ntfns s2 x = ntfns s2' x"
        proof (cases "lflow G (lab G n) u")
          case True
          from signal_visible[OF R R' eu True op2 op2'] vx show ?thesis by blast
        next
          case False
          have a: "tcbs s2 x = tcbs s x" "ntfns s2 x = ntfns s x" using signal_invisible[OF R op2 False] vx by blast+
          have b: "tcbs s2' x = tcbs s' x" "ntfns s2' x = ntfns s' x" using signal_invisible[OF R' op2' False] vx by blast+
          have c: "tcbs s x = tcbs s' x" "ntfns s x = ntfns s' x" using ni_eqD(3)[OF eu vx] ni_eqD(5)[OF eu vx] by blast+
          from a b c show ?thesis by simp
        qed
      qed
      show ?thesis unfolding c1 c2 z_def z'_def
      proof (rule ni_eq_intro)
        show "sched_pos (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈)"
          using eu by (simp add: sched_pos_def ni_eq_def f1 f2)
      next
        have a: "cur_view G idl u (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) = cur_view G idl u s"
          by (rule cur_view_cong) (simp add: f1)
        have b: "cur_view G idl u (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) = cur_view G idl u s'"
          by (rule cur_view_cong) (simp add: f2)
        show "cur_view G idl u (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) = cur_view G idl u (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈)"
          using ni_eqD(2)[OF eu] a b by simp
      next
        fix x assume "lflow G (lab G x) u" then show "tcbs (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) x = tcbs (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) x" using pair by simp
      next
        fix x assume "lflow G (lab G x) u" then show "eps (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) x = eps (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) x"
          using ni_eqD(4)[OF eu] by (simp add: f1 f2)
      next
        fix x assume "lflow G (lab G x) u" then show "ntfns (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) x = ntfns (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) x" using pair by simp
      next
        fix x assume "lflow G (lab G x) u" then show "cnodes (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) x = cnodes (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) x"
          using ni_eqD(6)[OF eu] by (simp add: f1 f2)
      next
        fix x assume "lflow G (lab G x) u" then show "vcpus (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) x = vcpus (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) x"
          using ni_eqD(7)[OF eu] by (simp add: f1 f2)
      next
        fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) sl = caps (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) sl"
          using ni_eqD(8)[OF eu] by (simp add: f1 f2)
      next
        fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) sl = cdt (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) sl"
          using ni_eqD(9)[OF eu] by (simp add: f1 f2)
      next
        fix j assume "lflow G (ilab G j) u" then show "irq_ntfn (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) j = irq_ntfn (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) j"
          using ni_eqD(10)[OF eu] by (simp add: f1 f2)
      next
        fix j assume vj: "lflow G (ilab G j) u"
        show "irq_state (s2⦇ irq_state := (irq_state s2)(i := IRQMasked) ⦈) j = irq_state (s2'⦇ irq_state := (irq_state s2')(i := IRQMasked) ⦈) j"
          using ni_eqD(11)[OF eu vj] by (simp add: f1 f2)
      qed
    qed
  qed
qed


section ‹Frames: none of the new operations touches the scheduler position›

lemma sp_fault: "step s t (OpFault f) = Some z ⟹ sched_pos s z"
proof -
  assume st: "step s t (OpFault f) = Some z"
  from fault_step_form[OF st] have op: "fault_op s t f = Some z" by blast
  from fault_op_form[OF op] obtain tc where "z = s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈" by blast
  then show "sched_pos s z" by (simp add: sched_pos_def)
qed

lemma sp_restart: "step s t (OpRestart sl) = Some z ⟹ sched_pos s z"
proof -
  assume st: "step s t (OpRestart sl) = Some z"
  from restart_step_form[OF st] obtain tt where op: "restart_op s tt = Some z" by blast
  from restart_op_form[OF op] obtain tc where "z = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈" by blast
  then show "sched_pos s z" by (simp add: sched_pos_def)
qed

lemma sp_irqh: "step s t (OpIrqHandler hs i ns) = Some z ⟹ sched_pos s z"
proof -
  assume st: "step s t (OpIrqHandler hs i ns) = Some z"
  from irqh_step_form[OF st] obtain n bd r where op: "irq_set_handler_op s i n = Some z" by blast
  from irqh_op_form[OF op] have "z = s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈" by blast
  then show "sched_pos s z" by (simp add: sched_pos_def)
qed

section ‹Invariant preservation of the gated operations›

lemma pas_cdt_same: "cdt z = cdt s ⟹ pas_cdt G z = pas_cdt G s" by (rule pas_cdt_cong)

lemma ni2_inv_fault:
  assumes i: "ni2_inv G idl s" and st: "step s t (OpFault f) = Some z" shows "ni2_inv G idl z"
proof -
  have j1: "ni_inv G idl s" and P: "pas_cdt G s" using i by (simp_all add: ni2_inv_def)
  from fault_step_form[OF st] have op: "fault_op s t f = Some z" by blast
  from fault_op_form[OF op] obtain tc where z: "z = s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈" by blast
  show ?thesis using ni_inv_fault[OF j1 st] P by (simp add: ni2_inv_def pas_cdt_def z)
qed

lemma ni2_inv_restart:
  assumes i: "ni2_inv G idl s" and st: "step s t (OpRestart sl) = Some z" shows "ni2_inv G idl z"
proof -
  have j1: "ni_inv G idl s" and P: "pas_cdt G s" using i by (simp_all add: ni2_inv_def)
  from restart_step_form[OF st] obtain tt where op: "restart_op s tt = Some z" by blast
  from restart_op_form[OF op] obtain tc where z: "z = s⦇ tcbs := (tcbs s)(tt ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈" by blast
  show ?thesis using ni_inv_restart[OF j1 st] P by (simp add: ni2_inv_def pas_cdt_def z)
qed

lemma ni2_inv_irqh:
  assumes i: "ni2_inv G idl s" and au: "authorised G s t (OpIrqHandler hs j ns)" and st: "step s t (OpIrqHandler hs j ns) = Some z"
  shows "ni2_inv G idl z"
proof -
  have P: "pas_cdt G s" using i by (simp add: ni2_inv_def)
  from irqh_step_form[OF st] obtain n bd r where op: "irq_set_handler_op s j n = Some z" by blast
  from irqh_op_form[OF op] have z: "z = s⦇ irq_ntfn := (irq_ntfn s)(j ↦ n), irq_state := (irq_state s)(j := IRQSignal) ⦈" by blast
  show ?thesis using ni_inv_irqh[OF i au st] P by (simp add: ni2_inv_def pas_cdt_def z)
qed

lemma irq_live_ni_step: "irq_live s ⟹ irq_live (ni_step G idl s a)"
  by (cases a) (auto simp: ni_step_def split: if_splits option.splits intro: irq_live_tick irq_live_sched irq_live_step)

lemma irq_live_capstep: "irq_live s ⟹ irq_live (capstep G gate s t op)"
  by (auto simp: capstep_def split: if_splits option.splits intro: irq_live_step)

lemma irq_live_ni2_step: "irq_live s ⟹ irq_live (ni2_step G idl s a)"
  by (cases a) (auto simp: ni2_step_def intro: irq_live_ni_step irq_live_capstep)

section ‹The system›

datatype niact3 = NB niact2 | NFault oid fault | NRestart oid slot | NIrqH oid slot irq slot | NIrq irq

definition ni3_step :: "aag ⇒ oid ⇒ kstate ⇒ niact3 ⇒ kstate" where
  "ni3_step G idl s a ≡ (case a of
       NB b ⇒ ni2_step G idl s b
     | NFault t f ⇒ capstep G (λ_. True) s t (OpFault f)
     | NRestart t sl ⇒ capstep G (λ_. True) s t (OpRestart sl)
     | NIrqH t hs i ns ⇒ capstep G (λ_. True) s t (OpIrqHandler hs i ns)
     | NIrq i ⇒ irq_step s i)"

definition ni3_dom :: "aag ⇒ niact3 ⇒ nat option" where
  "ni3_dom G a ≡ (case a of
       NB b ⇒ ni2_dom G b
     | NFault t _ ⇒ Some (lab G t) | NRestart t _ ⇒ Some (lab G t) | NIrqH t _ _ _ ⇒ Some (lab G t)
     | NIrq i ⇒ Some (ilab G i))"

lemma ni3_inv_step:
  assumes i: "ni3_inv G idl s" shows "ni3_inv G idl (ni3_step G idl s a)"
proof -
  have i2: "ni2_inv G idl s" and il: "irq_live s" using i by (simp_all add: ni3_inv_def)
  show ?thesis
  proof (cases a)
    case (NB b)
    then show ?thesis using ni2_inv_step[OF i2, of b] irq_live_ni2_step[OF il, of G idl b] by (simp add: ni3_step_def ni3_inv_def)
  next
    case (NFault t f)
    have "ni2_inv G idl (capstep G (λ_. True) s t (OpFault f))"
      by (rule ni2_inv_capstep_gen[OF i2]) (use ni2_inv_fault[OF i2] in blast)
    moreover have "irq_live (capstep G (λ_. True) s t (OpFault f))" by (rule irq_live_capstep[OF il])
    ultimately show ?thesis using NFault by (simp add: ni3_step_def ni3_inv_def)
  next
    case (NRestart t sl)
    have "ni2_inv G idl (capstep G (λ_. True) s t (OpRestart sl))"
      by (rule ni2_inv_capstep_gen[OF i2]) (use ni2_inv_restart[OF i2] in blast)
    moreover have "irq_live (capstep G (λ_. True) s t (OpRestart sl))" by (rule irq_live_capstep[OF il])
    ultimately show ?thesis using NRestart by (simp add: ni3_step_def ni3_inv_def)
  next
    case (NIrqH t hs j ns)
    have "ni2_inv G idl (capstep G (λ_. True) s t (OpIrqHandler hs j ns))"
      by (rule ni2_inv_capstep_gen[OF i2]) (use ni2_inv_irqh[OF i2] in blast)
    moreover have "irq_live (capstep G (λ_. True) s t (OpIrqHandler hs j ns))" by (rule irq_live_capstep[OF il])
    ultimately show ?thesis using NIrqH by (simp add: ni3_step_def ni3_inv_def)
  next
    case (NIrq j) then show ?thesis using ni3_inv_irq_step[OF i] by (simp add: ni3_step_def)
  qed
qed

lemma lr_fault_act:
  assumes i: "ni2_inv G idl s" and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G (λ_. True) s t (OpFault f))"
proof (rule capstep_lr3[OF _ _ nf])
  fix s1 assume "step s t (OpFault f) = Some s1" then show "sched_pos s s1" by (rule sp_fault)
next
  fix s1 l assume au: "authorised G s t (OpFault f)" and nl: "¬ lflow G (lab G t) l" and st: "step s t (OpFault f) = Some s1"
  show "ni_eq G idl l s s1" by (rule lr_gen[OF i au st nl])
qed

lemma lr_restart_act:
  assumes i: "ni2_inv G idl s" and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G (λ_. True) s t (OpRestart sl))"
proof (rule capstep_lr3[OF _ _ nf])
  fix s1 assume "step s t (OpRestart sl) = Some s1" then show "sched_pos s s1" by (rule sp_restart)
next
  fix s1 l assume au: "authorised G s t (OpRestart sl)" and nl: "¬ lflow G (lab G t) l" and st: "step s t (OpRestart sl) = Some s1"
  show "ni_eq G idl l s s1" by (rule lr_gen[OF i au st nl])
qed

lemma lr_irqh_act:
  assumes i: "ni2_inv G idl s" and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G (λ_. True) s t (OpIrqHandler hs j ns))"
proof (rule capstep_lr3[OF _ _ nf])
  fix s1 assume "step s t (OpIrqHandler hs j ns) = Some s1" then show "sched_pos s s1" by (rule sp_irqh)
next
  fix s1 l assume au: "authorised G s t (OpIrqHandler hs j ns)" and nl: "¬ lflow G (lab G t) l" and st: "step s t (OpIrqHandler hs j ns) = Some s1"
  show "ni_eq G idl l s s1" by (rule lr_gen[OF i au st nl])
qed

lemma sc_fault_act:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_equiv G idl (Some (lab G t)) s s'" and eu: "ni_equiv G idl u s s'"
  shows "ni_equiv G idl u (capstep G (λ_. True) s t (OpFault f)) (capstep G (λ_. True) s' t (OpFault f))"
proof -
  have e: "ni_eq G idl (lab G t) s s'" using ev by (simp add: ni_equiv_def)
  show ?thesis
  proof (rule capstep_sc3[OF e eu])
    show "⋀a b. step s t (OpFault f) = Some a ⟹ step s' t (OpFault f) = Some b ⟹ authorised G s t (OpFault f) = authorised G s' t (OpFault f)"
      by (simp add: authorised_def)
  next
    show "⋀a b. step s t (OpFault f) = Some a ⟹ step s' t (OpFault f) = Some b ⟹ (λ_. True) s = (λ_. True) s'" by simp
  next
    fix l z assume h: "ni_eq G idl l s s'" "step s t (OpFault f) = Some z"
    show "∃z'. step s' t (OpFault f) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_fault[OF i1 i2 e h])
  next
    fix l z assume h: "ni_eq G idl l s' s" "step s' t (OpFault f) = Some z"
    show "∃z'. step s t (OpFault f) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_fault[OF i2 i1 ni_eq_sym[OF e] h])
  next
    fix z show "step s t (OpFault f) = Some z ⟹ sched_pos s z" by (rule sp_fault)
  next
    fix z show "step s' t (OpFault f) = Some z ⟹ sched_pos s' z" by (rule sp_fault)
  qed
qed

lemma sc_restart_act:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_equiv G idl (Some (lab G t)) s s'" and eu: "ni_equiv G idl u s s'"
  shows "ni_equiv G idl u (capstep G (λ_. True) s t (OpRestart sl)) (capstep G (λ_. True) s' t (OpRestart sl))"
proof -
  have e: "ni_eq G idl (lab G t) s s'" using ev by (simp add: ni_equiv_def)
  show ?thesis
  proof (rule capstep_sc3[OF e eu])
    show "⋀a b. step s t (OpRestart sl) = Some a ⟹ step s' t (OpRestart sl) = Some b ⟹ authorised G s t (OpRestart sl) = authorised G s' t (OpRestart sl)"
      by (simp add: authorised_def)
  next
    show "⋀a b. step s t (OpRestart sl) = Some a ⟹ step s' t (OpRestart sl) = Some b ⟹ (λ_. True) s = (λ_. True) s'" by simp
  next
    fix l z assume h: "ni_eq G idl l s s'" "step s t (OpRestart sl) = Some z"
    show "∃z'. step s' t (OpRestart sl) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_restart[OF i1 i2 e h])
  next
    fix l z assume h: "ni_eq G idl l s' s" "step s' t (OpRestart sl) = Some z"
    show "∃z'. step s t (OpRestart sl) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_restart[OF i2 i1 ni_eq_sym[OF e] h])
  next
    fix z show "step s t (OpRestart sl) = Some z ⟹ sched_pos s z" by (rule sp_restart)
  next
    fix z show "step s' t (OpRestart sl) = Some z ⟹ sched_pos s' z" by (rule sp_restart)
  qed
qed

lemma sc_irqh_act:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_equiv G idl (Some (lab G t)) s s'" and eu: "ni_equiv G idl u s s'"
  shows "ni_equiv G idl u (capstep G (λ_. True) s t (OpIrqHandler hs j ns)) (capstep G (λ_. True) s' t (OpIrqHandler hs j ns))"
proof -
  have e: "ni_eq G idl (lab G t) s s'" using ev by (simp add: ni_equiv_def)
  show ?thesis
  proof (rule capstep_sc3[OF e eu])
    show "⋀a b. step s t (OpIrqHandler hs j ns) = Some a ⟹ step s' t (OpIrqHandler hs j ns) = Some b ⟹
            authorised G s t (OpIrqHandler hs j ns) = authorised G s' t (OpIrqHandler hs j ns)"
      by (rule irqh_au_agree[OF i1 i2 e])
  next
    show "⋀a b. step s t (OpIrqHandler hs j ns) = Some a ⟹ step s' t (OpIrqHandler hs j ns) = Some b ⟹ (λ_. True) s = (λ_. True) s'" by simp
  next
    fix l z assume h: "ni_eq G idl l s s'" "step s t (OpIrqHandler hs j ns) = Some z"
    show "∃z'. step s' t (OpIrqHandler hs j ns) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_irqh[OF i1 i2 e h])
  next
    fix l z assume h: "ni_eq G idl l s' s" "step s' t (OpIrqHandler hs j ns) = Some z"
    show "∃z'. step s t (OpIrqHandler hs j ns) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_irqh[OF i2 i1 ni_eq_sym[OF e] h])
  next
    fix z show "step s t (OpIrqHandler hs j ns) = Some z ⟹ sched_pos s z" by (rule sp_irqh)
  next
    fix z show "step s' t (OpIrqHandler hs j ns) = Some z ⟹ sched_pos s' z" by (rule sp_irqh)
  qed
qed

lemma sched_pos_irq_step: "sched_pos s (irq_step s i)"
proof (cases "irq_state s i = IRQSignal ∧ (∃z. irq_event_op s i = Some z)")
  case False
  then have "irq_step s i = s" by (auto simp: irq_step_def split: option.splits)
  then show ?thesis by (simp add: sched_pos_def)
next
  case True
  then obtain z where g: "irq_state s i = IRQSignal" and op: "irq_event_op s i = Some z" by blast
  have "irq_step s i = z" by (simp add: irq_step_def g op)
  then show ?thesis using irq_event_frame[OF op] by (simp add: sched_pos_def)
qed

interpretation ni3: unwinding_inv "ni3_step G idl" "ni3_dom G" "dflow G" "ni_equiv G idl" "ni3_inv G idl"
proof
  fix d show "dflow G d d" by (rule dflow_refl)
next
  fix d1 d2 d3 show "dflow G d1 d2 ⟹ dflow G d2 d3 ⟹ dflow G d1 d3" by (rule dflow_trans)
next
  fix u s show "ni_equiv G idl u s s" by (rule ni_equiv_refl)
next
  fix u s t show "ni_equiv G idl u s t ⟹ ni_equiv G idl u t s" by (rule ni_equiv_sym)
next
  fix u s t r show "ni_equiv G idl u s t ⟹ ni_equiv G idl u t r ⟹ ni_equiv G idl u s r" by (rule ni_equiv_trans)
next
  fix s a show "ni3_inv G idl s ⟹ ni3_inv G idl (ni3_step G idl s a)" by (rule ni3_inv_step)
next
  fix s a u
  assume i: "ni3_inv G idl s" and nf: "¬ dflow G (ni3_dom G a) u"
  have i2: "ni2_inv G idl s" using i by (simp add: ni3_inv_def)
  have j1: "ni_inv G idl s" using i2 by (simp add: ni2_inv_def)
  show "ni_equiv G idl u s (ni3_step G idl s a)"
  proof (cases a)
    case (NB b) then show ?thesis using ni2.local_respect[OF i2, of b u] nf by (simp add: ni3_step_def ni3_dom_def)
  next
    case (NFault t f) then show ?thesis using lr_fault_act[OF i2, of t u f] nf by (simp add: ni3_step_def ni3_dom_def)
  next
    case (NRestart t sl) then show ?thesis using lr_restart_act[OF i2, of t u sl] nf by (simp add: ni3_step_def ni3_dom_def)
  next
    case (NIrqH t hs j ns) then show ?thesis using lr_irqh_act[OF i2, of t u hs j ns] nf by (simp add: ni3_step_def ni3_dom_def)
  next
    case (NIrq j)
    show ?thesis
    proof (cases u)
      case None then show ?thesis using NIrq sched_pos_irq_step[of s j] by (simp add: ni3_step_def ni_equiv_def)
    next
      case (Some l)
      have "¬ lflow G (ilab G j) l" using nf NIrq Some by (simp add: ni3_dom_def dflow_def)
      then show ?thesis using NIrq Some lr_irq[OF j1, of j l] by (simp add: ni3_step_def ni_equiv_def)
    qed
  qed
next
  fix s s' a u
  assume i1: "ni3_inv G idl s" and i2: "ni3_inv G idl s'"
    and ea: "ni_equiv G idl (ni3_dom G a) s s'" and eu: "ni_equiv G idl u s s'"
  have k1: "ni2_inv G idl s" and k2: "ni2_inv G idl s'" using i1 i2 by (simp_all add: ni3_inv_def)
  show "ni_equiv G idl u (ni3_step G idl s a) (ni3_step G idl s' a)"
  proof (cases a)
    case (NB b) then show ?thesis using ni2.step_consistency[OF k1 k2, of b u] ea eu by (simp add: ni3_step_def ni3_dom_def)
  next
    case (NFault t f) then show ?thesis using sc_fault_act[OF k1 k2, of t u f] ea eu by (simp add: ni3_step_def ni3_dom_def)
  next
    case (NRestart t sl) then show ?thesis using sc_restart_act[OF k1 k2, of t u sl] ea eu by (simp add: ni3_step_def ni3_dom_def)
  next
    case (NIrqH t hs j ns) then show ?thesis using sc_irqh_act[OF k1 k2, of t u hs j ns] ea eu by (simp add: ni3_step_def ni3_dom_def)
  next
    case (NIrq j)
    have ev: "ni_eq G idl (ilab G j) s s'" using ea NIrq by (simp add: ni3_dom_def ni_equiv_def)
    show ?thesis
    proof (cases u)
      case None
      have "sched_pos s (irq_step s j)" "sched_pos s' (irq_step s' j)" by (rule sched_pos_irq_step)+
      moreover have "sched_pos s s'" using eu None by (simp add: ni_equiv_def)
      ultimately show ?thesis using NIrq None by (simp add: ni3_step_def ni_equiv_def sched_pos_def)
    next
      case (Some l)
      have "ni_eq G idl l s s'" using eu Some by (simp add: ni_equiv_def)
      from sc_irq[OF i1 i2 ev this] show ?thesis using NIrq Some by (simp add: ni3_step_def ni_equiv_def)
    qed
  qed
qed

section ‹The theorem›

text ‹Run any sequence of kernel ticks, thread-scheduler decisions, signals, sends, receives, waits,
  the five capability operations (copy/mint, move, delete, revoke, retype), thread faults, restarts of
  another thread through a thread capability, IRQ-handler bindings, and the hardware delivery of an
  IRQ (an action in the IRQ's own domain); remove every action whose domain may not flow to u.  If the two
  start states satisfy the invariant (capability-valid, policy-refined, CDT-edge-refined, running thread in
  the running domain, every IRQ bound to an existing notification) and look the same to every domain that
  may flow to u, domain u cannot tell the two runs apart.  STRENGTH: unbounded, spec-level (the abstract
  specification, not the Rust code).  NOT covered: VCPU binding, set-priority, call/reply, declassification
  (the flow policy is transitive), timing channels (TIME-PROT-1).›
theorem kernel_noninterference3:
  assumes i1: "ni3_inv G idl s" and i2: "ni3_inv G idl t"
    and H: "∀v. dflow G v u ⟶ ni_equiv G idl v s t"
  shows "ni_equiv G idl u (ni3.run G idl s as) (ni3.run G idl t (ni3.purge G u as))"
  by (rule ni3.noninterference[OF i1 i2 H])

end

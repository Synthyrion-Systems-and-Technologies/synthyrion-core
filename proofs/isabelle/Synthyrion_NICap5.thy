(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 for capability operations, part 6: retype.  A retype creates one
   object at an address inside an untyped region the actor controls (Control both ways, so
   the object flows to and from the actor), and its value is a constant of the object type:
   the result depends only on the actor's view. *)
theory Synthyrion_NICap5
  imports Synthyrion_NICap4
begin

lemma new_obj_tcbs: "tcbs (new_obj s a ty) x = (if x = a ∧ ty = TcbObj then Some (default_tcb⦇ tcb_dom := cur_dom s ⦈) else tcbs s x)"
  by (cases ty) (auto simp: new_obj_def)
lemma new_obj_eps: "eps (new_obj s a ty) x = (if x = a ∧ ty = EpObj then Some IdleEP else eps s x)"
  by (cases ty) (auto simp: new_obj_def)
lemma new_obj_ntfns: "ntfns (new_obj s a ty) x = (if x = a ∧ ty = NtfnObj then Some IdleNtfn else ntfns s x)"
  by (cases ty) (auto simp: new_obj_def)
lemma new_obj_vcpus: "vcpus (new_obj s a ty) x = (if x = a ∧ ty = VcpuObj then Some ⦇ vcpu_tcb = None ⦈ else vcpus s x)"
  by (cases ty) (auto simp: new_obj_def)
lemma new_obj_cnodes: "cnodes (new_obj s a ty) x = (if x = a then (case ty of CNodeObj n ⇒ Some n | _ ⇒ cnodes s x) else cnodes s x)"
  by (cases ty) (auto simp: new_obj_def)

lemma retype_form:
  assumes op: "retype_op s us dst ty = Some s1"
  shows "∃b sz fr. caps s us = UntypedCap b sz fr ∧ otype_wf ty ∧ empty_slot s dst ∧ fr + otype_size ty ≤ sz
        ∧ s1 = (new_obj s (b + fr) ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈"
  using op unfolding retype_op_def by (auto split: cap.splits if_splits)

section ‹Generic local respect and step consistency when objects, capabilities and the CDT change›

lemma ni_eq_of_touch_all:
  assumes nf: "¬ lflow G (lab G t) u"
    and fr: "irq_ntfn s1 = irq_ntfn s" "irq_state s1 = irq_state s" "cur s1 = cur s" "cur_dom s1 = cur_dom s"
            "dom_sched s1 = dom_sched s" "dom_idx s1 = dom_idx s" "dom_left s1 = dom_left s"
    and tcb: "⋀x. tcbs s1 x ≠ tcbs s x ⟹ lflow G (lab G t) (lab G x)"
    and ep: "⋀x. eps s1 x ≠ eps s x ⟹ lflow G (lab G t) (lab G x)"
    and nt: "⋀x. ntfns s1 x ≠ ntfns s x ⟹ lflow G (lab G t) (lab G x)"
    and cn: "⋀x. cnodes s1 x ≠ cnodes s x ⟹ lflow G (lab G t) (lab G x)"
    and vc: "⋀x. vcpus s1 x ≠ vcpus s x ⟹ lflow G (lab G t) (lab G x)"
    and tc: "⋀sl. caps s1 sl ≠ caps s sl ⟹ lflow G (lab G t) (lab G (fst sl))"
    and td: "⋀sl. cdt s1 sl ≠ cdt s sl ⟹ lflow G (lab G t) (lab G (fst sl))"
  shows "ni_eq G idl u s s1"
proof -
  have inv: "⋀x. lflow G (lab G x) u ⟹ ¬ lflow G (lab G t) (lab G x)"
  proof
    fix x assume a: "lflow G (lab G x) u" and b: "lflow G (lab G t) (lab G x)"
    from b a have "lflow G (lab G t) u" by (rule lflow_trans)
    with nf show False by blast
  qed
  show ?thesis
  proof (rule ni_eq_intro)
    show "sched_pos s s1" using fr by (simp add: sched_pos_def)
  next
    have "cur_view G idl u s1 = cur_view G idl u s" using fr by (simp add: cur_view_def)
    then show "cur_view G idl u s = cur_view G idl u s1" by simp
  next
    fix x assume vx: "lflow G (lab G x) u" show "tcbs s x = tcbs s1 x" using inv[OF vx] tcb[of x] by metis
  next
    fix x assume vx: "lflow G (lab G x) u" show "eps s x = eps s1 x" using inv[OF vx] ep[of x] by metis
  next
    fix x assume vx: "lflow G (lab G x) u" show "ntfns s x = ntfns s1 x" using inv[OF vx] nt[of x] by metis
  next
    fix x assume vx: "lflow G (lab G x) u" show "cnodes s x = cnodes s1 x" using inv[OF vx] cn[of x] by metis
  next
    fix x assume vx: "lflow G (lab G x) u" show "vcpus s x = vcpus s1 x" using inv[OF vx] vc[of x] by metis
  next
    fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u" show "caps s sl = caps s1 sl" using inv[OF vx] tc[of sl] by metis
  next
    fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u" show "cdt s sl = cdt s1 sl" using inv[OF vx] td[of sl] by metis
  next
    fix i assume "lflow G (ilab G i) u" then show "irq_ntfn s i = irq_ntfn s1 i" using fr by simp
  next
    fix i assume "lflow G (ilab G i) u" then show "irq_state s i = irq_state s1 i" using fr by simp
  qed
qed

lemma ni_eq_of_pair_all:
  assumes eu: "ni_eq G idl u s s'"
    and fr: "irq_ntfn s1 = irq_ntfn s" "irq_state s1 = irq_state s" "cur s1 = cur s" "cur_dom s1 = cur_dom s"
            "dom_sched s1 = dom_sched s" "dom_idx s1 = dom_idx s" "dom_left s1 = dom_left s"
    and fr': "irq_ntfn s1' = irq_ntfn s'" "irq_state s1' = irq_state s'" "cur s1' = cur s'" "cur_dom s1' = cur_dom s'"
            "dom_sched s1' = dom_sched s'" "dom_idx s1' = dom_idx s'" "dom_left s1' = dom_left s'"
    and tcb: "⋀x. lflow G (lab G x) u ⟹ tcbs s1 x = tcbs s1' x"
    and ep: "⋀x. lflow G (lab G x) u ⟹ eps s1 x = eps s1' x"
    and nt: "⋀x. lflow G (lab G x) u ⟹ ntfns s1 x = ntfns s1' x"
    and cn: "⋀x. lflow G (lab G x) u ⟹ cnodes s1 x = cnodes s1' x"
    and vc: "⋀x. lflow G (lab G x) u ⟹ vcpus s1 x = vcpus s1' x"
    and tc: "⋀sl. lflow G (lab G (fst sl)) u ⟹ caps s1 sl = caps s1' sl"
    and td: "⋀sl. lflow G (lab G (fst sl)) u ⟹ cdt s1 sl = cdt s1' sl"
  shows "ni_eq G idl u s1 s1'"
proof (rule ni_eq_intro)
  show "sched_pos s1 s1'" using eu fr fr' by (simp add: sched_pos_def ni_eq_def)
next
  have a: "cur_view G idl u s1 = cur_view G idl u s" using fr by (simp add: cur_view_def)
  have b: "cur_view G idl u s1' = cur_view G idl u s'" using fr' by (simp add: cur_view_def)
  show "cur_view G idl u s1 = cur_view G idl u s1'" using ni_eqD(2)[OF eu] a b by simp
next
  fix x assume "lflow G (lab G x) u" then show "tcbs s1 x = tcbs s1' x" by (rule tcb)
next
  fix x assume "lflow G (lab G x) u" then show "eps s1 x = eps s1' x" by (rule ep)
next
  fix x assume "lflow G (lab G x) u" then show "ntfns s1 x = ntfns s1' x" by (rule nt)
next
  fix x assume "lflow G (lab G x) u" then show "cnodes s1 x = cnodes s1' x" by (rule cn)
next
  fix x assume "lflow G (lab G x) u" then show "vcpus s1 x = vcpus s1' x" by (rule vc)
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps s1 sl = caps s1' sl" by (rule tc)
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt s1 sl = cdt s1' sl" by (rule td)
next
  fix i assume "lflow G (ilab G i) u" then show "irq_ntfn s1 i = irq_ntfn s1' i" using ni_eqD(10)[OF eu] fr fr' by simp
next
  fix i assume "lflow G (ilab G i) u" then show "irq_state s1 i = irq_state s1' i" using ni_eqD(11)[OF eu] fr fr' by simp
qed

section ‹Retype›

lemma retype_obj_flow:
  assumes R: "pas_refined G s" and ics: "in_cspace s t us" and usc: "caps s us = UntypedCap b sz fr"
    and rng: "b ≤ a" "a < b + sz"
  shows "lflow G (lab G t) (lab G a)"
proof -
  have pc: "pas_caps G (caps s)" using pas_refinedD[OF R] by simp
  have "pas_cap_ok G (lab G (fst us)) (caps s us)" using pc unfolding pas_caps_def by blast
  then have "Control ∈ pol G (lab G (fst us)) (lab G a)" using usc rng unfolding pas_cap_ok_def by blast
  then have "pol G (lab G (fst us)) (lab G a) ≠ {}" by auto
  then have f2: "lflow G (lab G (fst us)) (lab G a)" by (rule lflow_fwd)
  show ?thesis by (rule lflow_trans[OF fwd_ctl[OF R ics] f2])
qed

lemma lr_retype:
  assumes inv: "ni_inv G idl s" and nf: "¬ lflow G (lab G t) u"
    and st: "step s t (OpRetype us dst ty) = Some s1"
  shows "ni_eq G idl u s s1"
proof -
  have R: "pas_refined G s" and ic: "inv_caps s" using inv unfolding ni_inv_def by blast+
  from step_forms(13)[OF st] have ics: "in_cspace s t us" and icd: "in_cspace s t dst" and op: "retype_op s us dst ty = Some s1" by blast+
  from retype_form[OF op] obtain b sz fr where usc: "caps s us = UntypedCap b sz fr" and wfty: "otype_wf ty"
    and fit: "fr + otype_size ty ≤ sz"
    and s1: "s1 = (new_obj s (b + fr) ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈" by blast
  have npos: "0 < otype_size ty" using wfty by (cases ty) simp_all
  have fo: "lflow G (lab G t) (lab G (b + fr))" by (rule retype_obj_flow[OF R ics usc]) (use npos fit in simp_all)
  have fu: "lflow G (lab G t) (lab G (fst us))" by (rule fwd_ctl[OF R ics])
  have fd: "lflow G (lab G t) (lab G (fst dst))" by (rule fwd_ctl[OF R icd])
  show ?thesis
  proof (rule ni_eq_of_touch_all[OF nf])
    show "irq_ntfn s1 = irq_ntfn s" "irq_state s1 = irq_state s" "cur s1 = cur s" "cur_dom s1 = cur_dom s"
         "dom_sched s1 = dom_sched s" "dom_idx s1 = dom_idx s" "dom_left s1 = dom_left s" by (simp_all add: s1)
  next
    fix x assume "tcbs s1 x ≠ tcbs s x" then have "x = b + fr" by (auto simp: s1 new_obj_tcbs split: if_splits)
    with fo show "lflow G (lab G t) (lab G x)" by simp
  next
    fix x assume "eps s1 x ≠ eps s x" then have "x = b + fr" by (auto simp: s1 new_obj_eps split: if_splits)
    with fo show "lflow G (lab G t) (lab G x)" by simp
  next
    fix x assume "ntfns s1 x ≠ ntfns s x" then have "x = b + fr" by (auto simp: s1 new_obj_ntfns split: if_splits)
    with fo show "lflow G (lab G t) (lab G x)" by simp
  next
    fix x assume "cnodes s1 x ≠ cnodes s x" then have "x = b + fr" by (auto simp: s1 new_obj_cnodes split: if_splits)
    with fo show "lflow G (lab G t) (lab G x)" by simp
  next
    fix x assume "vcpus s1 x ≠ vcpus s x" then have "x = b + fr" by (auto simp: s1 new_obj_vcpus split: if_splits)
    with fo show "lflow G (lab G t) (lab G x)" by simp
  next
    fix sl :: slot assume "caps s1 sl ≠ caps s sl"
    then have "sl = us ∨ sl = dst" by (auto simp: s1 split: if_splits)
    then show "lflow G (lab G t) (lab G (fst sl))" using fu fd by blast
  next
    fix sl :: slot assume "cdt s1 sl ≠ cdt s sl"
    then have "sl = dst" by (auto simp: s1 split: if_splits)
    with fd show "lflow G (lab G t) (lab G (fst sl))" by simp
  qed
qed

lemma tr_retype:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and eu: "ni_eq G idl u s s'" and st: "step s t (OpRetype us dst ty) = Some s1"
  shows "∃s1'. step s' t (OpRetype us dst ty) = Some s1' ∧ ni_eq G idl u s1 s1'"
proof -
  have R: "pas_refined G s" using i1 unfolding ni_inv_def by blast
  have P: "pas_heap G s" using pas_refinedD[OF R] by simp
  from cap_step_guard[OF st] have cs: "cur s = t" and ts: "tstate s t = Some Running" by blast+
  from step_forms(13)[OF st] have ics: "in_cspace s t us" and icd: "in_cspace s t dst" and op: "retype_op s us dst ty = Some s1" by blast+
  from retype_form[OF op] obtain b sz fr where usc: "caps s us = UntypedCap b sz fr" and wfty: "otype_wf ty"
    and es: "empty_slot s dst" and fit: "fr + otype_size ty ≤ sz"
    and s1: "s1 = (new_obj s (b + fr) ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈" by blast
  from guard_transfer[OF i1 i2 ev cs ts ics] have cs': "cur s' = t" and ts': "tstate s' t = Some Running"
    and ics': "in_cspace s' t us" and cpu: "caps s' us = caps s us" by blast+
  have icd': "in_cspace s' t dst" by (rule in_cspace_transfer[OF R P ev icd])
  have fd: "lflow G (lab G (fst dst)) (lab G t)" by (rule slot_visible_to_actor[OF R icd])
  have es': "empty_slot s' dst"
    using es slot_vis_valid(1)[OF ev fd] slot_vis_valid(2)[OF ev fd] by (simp add: empty_slot_def)
  let ?s1' = "(new_obj s' (b + fr) ty)⦇ caps := (caps s')(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s')(dst ↦ us) ⦈"
  have op': "retype_op s' us dst ty = Some ?s1'" using cpu usc wfty es' fit by (simp add: retype_op_def)
  have st': "step s' t (OpRetype us dst ty) = Some ?s1'" using cs' ts' ics' icd' op' by (simp add: step_def)
  have "ni_eq G idl u s1 ?s1'"
  proof (rule ni_eq_of_pair_all[OF eu])
    show "irq_ntfn s1 = irq_ntfn s" "irq_state s1 = irq_state s" "cur s1 = cur s" "cur_dom s1 = cur_dom s"
         "dom_sched s1 = dom_sched s" "dom_idx s1 = dom_idx s" "dom_left s1 = dom_left s" by (simp_all add: s1)
    show "irq_ntfn ?s1' = irq_ntfn s'" "irq_state ?s1' = irq_state s'" "cur ?s1' = cur s'" "cur_dom ?s1' = cur_dom s'"
         "dom_sched ?s1' = dom_sched s'" "dom_idx ?s1' = dom_idx s'" "dom_left ?s1' = dom_left s'" by simp_all
  next
    fix x assume vx: "lflow G (lab G x) u"
    show "tcbs s1 x = tcbs ?s1' x" using ni_eqD(3)[OF eu vx] ni_eqD(1)[OF eu] by (simp add: s1 new_obj_tcbs sched_pos_def)
    show "eps s1 x = eps ?s1' x" using ni_eqD(4)[OF eu vx] by (simp add: s1 new_obj_eps)
    show "ntfns s1 x = ntfns ?s1' x" using ni_eqD(5)[OF eu vx] by (simp add: s1 new_obj_ntfns)
    show "cnodes s1 x = cnodes ?s1' x" using ni_eqD(6)[OF eu vx] by (cases ty) (auto simp: s1 new_obj_cnodes)
    show "vcpus s1 x = vcpus ?s1' x" using ni_eqD(7)[OF eu vx] by (simp add: s1 new_obj_vcpus)
  next
    fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u"
    have c8: "caps s sl = caps s' sl" by (rule ni_eqD(8)[OF eu vx])
    have c9: "cdt s sl = cdt s' sl" by (rule ni_eqD(9)[OF eu vx])
    show "caps s1 sl = caps ?s1' sl" by (simp add: s1 c8)
    show "cdt s1 sl = cdt ?s1' sl" by (simp add: s1 c9)
  qed
  with st' show ?thesis by blast
qed

end

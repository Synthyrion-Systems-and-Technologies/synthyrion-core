(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A5: integrity.  For every user operation, from a policy-refined state:
     (1) the operation changes only what the actor's authority (the policy) permits; and
     (2) the result is again policy-refined (so the theorem chains over executions).
   This file covers the capability operations; Synthyrion_IntegrityIpc covers the rest. *)
theory Synthyrion_Integrity
  imports Synthyrion_Policy
begin

lemma pas_heap_caps_upd [simp]: "pas_heap G (s⦇ caps := c', cdt := t' ⦈) = pas_heap G s"
  by (simp add: pas_heap_def sendq_def recvq_def ntfq_def)

lemma ctl_slot:
  assumes "pas_refined G s" "in_cspace s t sl"
  shows "Control ∈ pol G (lab G t) (lab G (fst sl))"
  using assms in_cspace_control pas_refinedD by blast

lemma pas_ok_at:
  assumes "pas_refined G s"
  shows "pas_cap_ok G (lab G (fst sl)) (caps s sl)"
  using pas_refinedD(2)[OF assms] unfolding pas_caps_def by blast

lemma integ_assemble:
  assumes c1: "⋀sl. caps s sl ≠ caps s' sl ⟹ cdt_anc_ok G l s sl"
    and c2: "⋀sl. cdt s sl ≠ cdt s' sl ⟹ cdt_anc_ok G l s sl ∨ (∃p. cdt s sl = Some p ∧ Control ∈ pol G l (lab G (fst p)))"
    and c3: "⋀x. cnodes s x ≠ cnodes s' x ⟹ Control ∈ pol G l (lab G x)"
    and c4: "⋀x. tcbs s x ≠ tcbs s' x ⟹ tcb_integrity G l s s' x"
    and c5: "⋀x. eps s x ≠ eps s' x ⟹ Control ∈ pol G l (lab G x) ∨ SyncSend ∈ pol G l (lab G x) ∨ Receive ∈ pol G l (lab G x)"
    and c6: "⋀x. ntfns s x ≠ ntfns s' x ⟹ Control ∈ pol G l (lab G x) ∨ Signal ∈ pol G l (lab G x) ∨ Wait ∈ pol G l (lab G x)"
    and c7: "⋀x. vcpus s x ≠ vcpus s' x ⟹ Control ∈ pol G l (lab G x)"
    and c8: "⋀i. irq_ntfn s i ≠ irq_ntfn s' i ∨ irq_state s i ≠ irq_state s' i ⟹ Control ∈ pol G l (ilab G i)"
    and c9: "cur s' = cur s" "cur_dom s' = cur_dom s" "dom_sched s' = dom_sched s" "dom_idx s' = dom_idx s" "dom_left s' = dom_left s"
  shows "integrity G l s s'"
  unfolding integrity_def using c1 c2 c3 c4 c5 c6 c7 c8 c9 by blast

section ‹Copy / mint›

lemma integ_derive:
  assumes R: "pas_refined G s" and ics: "in_cspace s t src" and icd: "in_cspace s t dst"
    and da: "lab G (fst dst) = lab G t"
    and op: "cap_derive_op s src dst rs b = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  from op obtain c where dc: "derive_cap (caps s src) rs b = Some c"
    and s': "s' = s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst ↦ src) ⦈"
    unfolding cap_derive_op_def by (auto split: if_splits option.splits)
  have cs: "Control ∈ pol G (lab G t) (lab G (fst src))" by (rule ctl_slot[OF R ics])
  have cd: "Control ∈ pol G (lab G t) (lab G (fst dst))" by (rule ctl_slot[OF R icd])
  have ok: "pas_cap_ok G (lab G (fst dst)) c"
    using pas_cap_ok_down[OF wf cs pas_cap_ok_derive[OF pas_ok_at[OF R] dc]] da by simp
  have anc: "cdt_anc_ok G (lab G t) s dst" using cd unfolding cdt_anc_ok_def by blast
  show ?thesis
  proof (intro conjI)
    show "integrity G (lab G t) s s'"
    proof (rule integ_assemble)
      fix sl assume "caps s sl ≠ caps s' sl"
      then have "sl = dst" by (auto simp: s' split: if_splits)
      then show "cdt_anc_ok G (lab G t) s sl" using anc by blast
    next
      fix sl assume "cdt s sl ≠ cdt s' sl"
      then have "sl = dst" by (auto simp: s' split: if_splits)
      then show "cdt_anc_ok G (lab G t) s sl ∨ (∃p. cdt s sl = Some p ∧ Control ∈ pol G (lab G t) (lab G (fst p)))" using anc by blast
    qed (simp_all add: s')
    show "pas_refined G s'"
      unfolding pas_refined_def s' using wf ph pas_caps_upd[OF pc ok] by simp
  qed
qed

section ‹Move›

lemma integ_move:
  assumes R: "pas_refined G s" and ics: "in_cspace s t src" and icd: "in_cspace s t dst"
    and da: "lab G (fst dst) = lab G t"
    and op: "cap_move_op s src dst = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  from op have ne: "src ≠ dst" and s': "s' = s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x)) ⦈"
    unfolding cap_move_op_def empty_slot_def by (auto split: if_splits)
  have cs: "Control ∈ pol G (lab G t) (lab G (fst src))" by (rule ctl_slot[OF R ics])
  have cd: "Control ∈ pol G (lab G t) (lab G (fst dst))" by (rule ctl_slot[OF R icd])
  have anc_s: "cdt_anc_ok G (lab G t) s src" using cs unfolding cdt_anc_ok_def by blast
  have anc_d: "cdt_anc_ok G (lab G t) s dst" using cd unfolding cdt_anc_ok_def by blast
  have ok: "pas_cap_ok G (lab G (fst dst)) (caps s src)"
    using pas_cap_ok_down[OF wf cs pas_ok_at[OF R, of src]] da by simp
  show ?thesis
  proof (intro conjI)
    show "integrity G (lab G t) s s'"
    proof (rule integ_assemble)
      fix sl assume h: "caps s sl ≠ caps s' sl"
      then have "sl = src ∨ sl = dst" by (auto simp: s' split: if_splits)
      then show "cdt_anc_ok G (lab G t) s sl" using anc_s anc_d by blast
    next
      fix sl assume h: "cdt s sl ≠ cdt s' sl"
      show "cdt_anc_ok G (lab G t) s sl ∨ (∃p. cdt s sl = Some p ∧ Control ∈ pol G (lab G t) (lab G (fst p)))"
      proof (cases "sl = src")
        case True with anc_s show ?thesis by blast
      next
        case F1: False
        show ?thesis
        proof (cases "sl = dst")
          case True with anc_d show ?thesis by blast
        next
          case F2: False
          from h F1 F2 have h2: "cdt s sl ≠ map_option (λy. if y = src then dst else y) (cdt s sl)" by (simp add: s')
          then obtain p where p: "cdt s sl = Some p" by (cases "cdt s sl") auto
          with h2 have "p = src" by (auto split: if_splits)
          with p cs show ?thesis by blast
        qed
      qed
    qed (simp_all add: s')
    show "pas_refined G s'"
      unfolding pas_refined_def s' using wf ph pas_caps_upd2[OF pc ok pas_cap_ok_null] by simp
  qed
qed

section ‹Delete›

lemma integ_delete:
  assumes R: "pas_refined G s" and ics: "in_cspace s t sl"
    and op: "cap_delete_op s sl = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  from op have s': "s' = s⦇ caps := (caps s)(sl := NullCap),
                cdt := (λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p)) ⦈"
    unfolding cap_delete_op_def by (auto split: if_splits)
  have cs: "Control ∈ pol G (lab G t) (lab G (fst sl))" by (rule ctl_slot[OF R ics])
  have anc: "cdt_anc_ok G (lab G t) s sl" using cs unfolding cdt_anc_ok_def by blast
  show ?thesis
  proof (intro conjI)
    show "integrity G (lab G t) s s'"
    proof (rule integ_assemble)
      fix x assume "caps s x ≠ caps s' x"
      then have "x = sl" by (auto simp: s' split: if_splits)
      then show "cdt_anc_ok G (lab G t) s x" using anc by blast
    next
      fix x assume h: "cdt s x ≠ cdt s' x"
      show "cdt_anc_ok G (lab G t) s x ∨ (∃p. cdt s x = Some p ∧ Control ∈ pol G (lab G t) (lab G (fst p)))"
      proof (cases "x = sl")
        case True with anc show ?thesis by blast
      next
        case False
        then obtain p where p: "cdt s x = Some p" using h by (cases "cdt s x") (auto simp: s')
        with h False have "p = sl" by (auto simp: s' split: if_splits)
        with p cs show ?thesis by blast
      qed
    qed (simp_all add: s')
    show "pas_refined G s'"
      unfolding pas_refined_def s' using wf ph pas_caps_upd[OF pc pas_cap_ok_null] by simp
  qed
qed

section ‹Revoke›

lemma integ_revoke:
  assumes R: "pas_refined G s" and ics: "in_cspace s t sl"
    and op: "cap_revoke_op s sl = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  from op have s': "s' = s⦇ caps := (λx. if x ∈ descendants s sl then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl then None else cdt s x) ⦈"
    unfolding cap_revoke_op_def by (auto split: if_splits)
  have cs: "Control ∈ pol G (lab G t) (lab G (fst sl))" by (rule ctl_slot[OF R ics])
  have anc: "⋀x. x ∈ descendants s sl ⟹ cdt_anc_ok G (lab G t) s x"
  proof -
    fix x assume "x ∈ descendants s sl"
    then have "(x, sl) ∈ (cdt_rel s)^+" by (simp add: descendants_def)
    with cs show "cdt_anc_ok G (lab G t) s x" unfolding cdt_anc_ok_def by blast
  qed
  show ?thesis
  proof (intro conjI)
    show "integrity G (lab G t) s s'"
    proof (rule integ_assemble)
      fix x assume "caps s x ≠ caps s' x"
      then have "x ∈ descendants s sl" by (auto simp: s' split: if_splits)
      then show "cdt_anc_ok G (lab G t) s x" by (rule anc)
    next
      fix x assume "cdt s x ≠ cdt s' x"
      then have "x ∈ descendants s sl" by (auto simp: s' split: if_splits)
      then show "cdt_anc_ok G (lab G t) s x ∨ (∃p. cdt s x = Some p ∧ Control ∈ pol G (lab G t) (lab G (fst p)))"
        using anc by blast
    qed (simp_all add: s')
    show "pas_refined G s'"
    proof -
      have "pas_caps G (λx. if x ∈ descendants s sl then NullCap else caps s x)"
        using pc unfolding pas_caps_def by (auto split: if_splits)
      then show ?thesis unfolding pas_refined_def s' using wf ph by simp
    qed
  qed
qed

section ‹Retype›

lemma new_obj_changes:
  "cnodes (new_obj s a ty) x ≠ cnodes s x ⟹ x = a"
  "tcbs (new_obj s a ty) x ≠ tcbs s x ⟹ x = a"
  "eps (new_obj s a ty) x ≠ eps s x ⟹ x = a"
  "ntfns (new_obj s a ty) x ≠ ntfns s x ⟹ x = a"
  "vcpus (new_obj s a ty) x ≠ vcpus s x ⟹ x = a"
  by (cases ty; auto simp: new_obj_def split: if_splits)+

lemma new_obj_irq [simp]:
  "irq_ntfn (new_obj s a ty) = irq_ntfn s" "irq_state (new_obj s a ty) = irq_state s"
  "cur (new_obj s a ty) = cur s" "cur_dom (new_obj s a ty) = cur_dom s"
  "dom_sched (new_obj s a ty) = dom_sched s" "dom_idx (new_obj s a ty) = dom_idx s"
  "dom_left (new_obj s a ty) = dom_left s"
  by (cases ty; simp add: new_obj_def)+

lemma new_obj_pas_heap:
  assumes "pas_heap G s" "¬ obj_exists s a"
  shows "pas_heap G (new_obj s a ty)"
proof -
  have eps_none: "eps s a = None" and ntf_none: "ntfns s a = None" using assms(2) by (simp_all add: obj_exists_def)
  show ?thesis
    using assms(1) unfolding pas_heap_def
    by (cases ty) (auto simp: new_obj_def sendq_def recvq_def ntfq_def default_tcb_def eps_none ntf_none
                        split: if_splits)
qed

lemma integ_retype:
  assumes I: "inv_caps s" and R: "pas_refined G s" and icu: "in_cspace s t us" and icd: "in_cspace s t dst"
    and da: "lab G (fst dst) = lab G t"
    and op: "retype_op s us dst ty = Some s'"
  shows "integrity G (lab G t) s s' ∧ pas_refined G s'"
proof -
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  from op obtain b sz fr where
    usc: "caps s us = UntypedCap b sz fr" and wfty: "otype_wf ty" and emp: "empty_slot s dst"
    and fit: "fr + otype_size ty ≤ sz"
    and s0: "s' = (new_obj s (b + fr) ty)⦇
                    caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈"
    unfolding retype_op_def by (auto split: cap.splits if_splits)
  obtain a n where a_def: "a = b + fr" and n_def: "n = otype_size ty" by blast
  have s': "s' = (new_obj s a ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + n), dst := new_cap a ty),
                    cdt := (cdt s)(dst ↦ us) ⦈" using s0 a_def n_def by simp
  have npos: "0 < n" using wfty by (cases ty) (simp_all add: n_def)
  have fit': "fr + n ≤ sz" using fit by (simp add: n_def)
  have cu: "Control ∈ pol G (lab G t) (lab G (fst us))" by (rule ctl_slot[OF R icu])
  have cd: "Control ∈ pol G (lab G t) (lab G (fst dst))" by (rule ctl_slot[OF R icd])
  have oku: "pas_cap_ok G (lab G (fst us)) (UntypedCap b sz fr)"
    using pas_ok_at[OF R, of us] usc by simp
  have ctl_rng: "⋀x. b ≤ x ⟹ x < b + sz ⟹ Control ∈ pol G (lab G (fst us)) (lab G x)"
    using oku unfolding pas_cap_ok_def by blast
  have a_in: "b ≤ a" "a < b + sz" using npos fit' by (simp_all add: a_def)
  have ctl_a_l: "Control ∈ pol G (lab G t) (lab G a)"
    by (rule pol_wfD(2)[OF wf cu ctl_rng[OF a_in]])
  have ctl_a_d: "Control ∈ pol G (lab G (fst dst)) (lab G a)" using ctl_a_l da by simp
  have allauth: "⋀x. x ∈ pol G (lab G (fst dst)) (lab G a)" by (rule pol_wfD(3)[OF wf ctl_a_d])
  have ok_us: "pas_cap_ok G (lab G (fst us)) (UntypedCap b sz (fr + n))"
    using oku unfolding pas_cap_ok_def by simp
  have ok_dst: "pas_cap_ok G (lab G (fst dst)) (new_cap a ty)"
  proof (cases ty)
    case (UntypedObj k)
    have kn: "k = n" using UntypedObj n_def by simp
    have "pas_cap_ok G (lab G (fst us)) (UntypedCap a k 0)"
      unfolding pas_cap_ok_def using ctl_rng a_in kn fit' by (auto simp: a_def)
    then show ?thesis using UntypedObj pas_cap_ok_down[OF wf cu, of "UntypedCap a k 0"] da
      by (simp add: new_cap_def)
  qed (use allauth ctl_a_d in ‹auto simp: new_cap_def pas_cap_ok_def›)
  have fresh: "¬ obj_exists s a"
  proof -
    have "a ∈ free_range b sz fr" using npos fit' by (simp add: a_def free_range_def)
    from inv_capsD(5)[OF I usc this] show ?thesis .
  qed
  have ancu: "cdt_anc_ok G (lab G t) s us" using cu unfolding cdt_anc_ok_def by blast
  have ancd: "cdt_anc_ok G (lab G t) s dst" using cd unfolding cdt_anc_ok_def by blast
  show ?thesis
  proof (intro conjI)
    show "integrity G (lab G t) s s'"
    proof (rule integ_assemble)
      fix sl assume "caps s sl ≠ caps s' sl"
      then have "sl = us ∨ sl = dst" by (auto simp: s' split: if_splits)
      then show "cdt_anc_ok G (lab G t) s sl" using ancu ancd by blast
    next
      fix sl assume "cdt s sl ≠ cdt s' sl"
      then have "sl = dst" by (auto simp: s' split: if_splits)
      then show "cdt_anc_ok G (lab G t) s sl ∨ (∃p. cdt s sl = Some p ∧ Control ∈ pol G (lab G t) (lab G (fst p)))"
        using ancd by blast
    next
      fix x assume "cnodes s x ≠ cnodes s' x"
      then have "cnodes (new_obj s a ty) x ≠ cnodes s x" by (simp add: s')
      then show "Control ∈ pol G (lab G t) (lab G x)" using new_obj_changes(1) ctl_a_l by blast
    next
      fix x assume "tcbs s x ≠ tcbs s' x"
      then have "tcbs (new_obj s a ty) x ≠ tcbs s x" by (simp add: s')
      then have "x = a" by (rule new_obj_changes(2))
      then show "tcb_integrity G (lab G t) s s' x" unfolding tcb_integrity_def using ctl_a_l by blast
    next
      fix x assume "eps s x ≠ eps s' x"
      then have "eps (new_obj s a ty) x ≠ eps s x" by (simp add: s')
      then show "Control ∈ pol G (lab G t) (lab G x) ∨ SyncSend ∈ pol G (lab G t) (lab G x) ∨ Receive ∈ pol G (lab G t) (lab G x)"
        using new_obj_changes(3) ctl_a_l by blast
    next
      fix x assume "ntfns s x ≠ ntfns s' x"
      then have "ntfns (new_obj s a ty) x ≠ ntfns s x" by (simp add: s')
      then show "Control ∈ pol G (lab G t) (lab G x) ∨ Signal ∈ pol G (lab G t) (lab G x) ∨ Wait ∈ pol G (lab G t) (lab G x)"
        using new_obj_changes(4) ctl_a_l by blast
    next
      fix x assume "vcpus s x ≠ vcpus s' x"
      then have "vcpus (new_obj s a ty) x ≠ vcpus s x" by (simp add: s')
      then show "Control ∈ pol G (lab G t) (lab G x)" using new_obj_changes(5) ctl_a_l by blast
    next
      fix i assume "irq_ntfn s i ≠ irq_ntfn s' i ∨ irq_state s i ≠ irq_state s' i"
      then show "Control ∈ pol G (lab G t) (ilab G i)" by (simp add: s')
    qed (simp_all add: s')
    show "pas_refined G s'"
    proof -
      have "pas_caps G ((caps s)(us := UntypedCap b sz (fr + n), dst := new_cap a ty))"
        by (rule pas_caps_upd2[OF pc ok_us ok_dst])
      moreover have "pas_heap G (new_obj s a ty)" by (rule new_obj_pas_heap[OF ph fresh])
      ultimately show ?thesis unfolding pas_refined_def s' using wf
        by (simp add: pas_heap_def sendq_def recvq_def ntfq_def)
    qed
  qed
qed

end

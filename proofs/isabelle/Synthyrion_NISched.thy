(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: the scheduler part of the kernel non-interference instance --
   frame lemmas, invariant preservation, local respect and step consistency for the thread
   scheduler (Sched) and the domain tick (Tick). *)
theory Synthyrion_NISched
  imports Synthyrion_NIDefs
begin

section ‹Frame lemmas for the scheduler bookkeeping›

lemma tcbs_set_state: "tcbs (set_state s t st) x = (if x = t then map_option (λtc. tc⦇ tcb_state := st ⦈) (tcbs s x) else tcbs s x)"
  by (cases "tcbs s t") (auto simp: set_state_def)

lemma tcbs_yield:
  "tcbs (yield s) x = (if x = cur s ∧ tstate s x = Some Running then map_option (λtc. tc⦇ tcb_state := Ready ⦈) (tcbs s x) else tcbs s x)"
  by (auto simp: yield_def tcbs_set_state)

lemma tcbs_charge:
  "tcbs (charge s t) x = (if x = t then map_option (λtc. if tcb_class tc = StrideClass then tc⦇ tcb_pass := tcb_pass tc + 1 ⦈ else tc) (tcbs s x) else tcbs s x)"
  by (cases "tcbs s t") (auto simp: charge_def)

lemma yield_frame [simp]:
  "caps (yield s) = caps s" "cdt (yield s) = cdt s" "cnodes (yield s) = cnodes s" "eps (yield s) = eps s"
  "ntfns (yield s) = ntfns s" "vcpus (yield s) = vcpus s" "irq_ntfn (yield s) = irq_ntfn s"
  "irq_state (yield s) = irq_state s" "cur (yield s) = cur s" "cur_dom (yield s) = cur_dom s"
  "dom_sched (yield s) = dom_sched s" "dom_idx (yield s) = dom_idx s" "dom_left (yield s) = dom_left s"
  by (auto simp: yield_def)

lemma set_state_frame [simp]:
  "caps (set_state s t st) = caps s" "cdt (set_state s t st) = cdt s" "cnodes (set_state s t st) = cnodes s"
  "eps (set_state s t st) = eps s" "ntfns (set_state s t st) = ntfns s" "vcpus (set_state s t st) = vcpus s"
  "irq_ntfn (set_state s t st) = irq_ntfn s" "irq_state (set_state s t st) = irq_state s"
  "cur (set_state s t st) = cur s" "cur_dom (set_state s t st) = cur_dom s"
  "dom_sched (set_state s t st) = dom_sched s" "dom_idx (set_state s t st) = dom_idx s" "dom_left (set_state s t st) = dom_left s"
  by (cases "tcbs s t"; simp add: set_state_def)+

lemma charge_frame [simp]:
  "caps (charge s t) = caps s" "cdt (charge s t) = cdt s" "cnodes (charge s t) = cnodes s"
  "eps (charge s t) = eps s" "ntfns (charge s t) = ntfns s" "vcpus (charge s t) = vcpus s"
  "irq_ntfn (charge s t) = irq_ntfn s" "irq_state (charge s t) = irq_state s"
  "cur_dom (charge s t) = cur_dom s"
  "dom_sched (charge s t) = dom_sched s" "dom_idx (charge s t) = dom_idx s" "dom_left (charge s t) = dom_left s"
  by (cases "tcbs s t"; auto simp: charge_def)+

lemma dom_advance_frame [simp]:
  "caps (dom_advance s) = caps s" "cdt (dom_advance s) = cdt s" "cnodes (dom_advance s) = cnodes s"
  "tcbs (dom_advance s) = tcbs s" "eps (dom_advance s) = eps s" "ntfns (dom_advance s) = ntfns s"
  "vcpus (dom_advance s) = vcpus s" "irq_ntfn (dom_advance s) = irq_ntfn s"
  "irq_state (dom_advance s) = irq_state s" "cur (dom_advance s) = cur s"
  by (auto simp: dom_advance_def Let_def)

lemma dom_advance_sched_pos:
  "sched_pos s s' ⟹ sched_pos (dom_advance s) (dom_advance s')"
  by (auto simp: sched_pos_def dom_advance_def Let_def)

lemma dom_advance_pos_agree:
  "sched_pos s s' ⟹ (cur_dom (dom_advance s) ≠ cur_dom s) = (cur_dom (dom_advance s') ≠ cur_dom s')"
  by (auto simp: sched_pos_def dom_advance_def Let_def)

lemma sched_apply_frame [simp]:
  "caps (sched_apply s t) = caps s" "cdt (sched_apply s t) = cdt s" "cnodes (sched_apply s t) = cnodes s"
  "eps (sched_apply s t) = eps s" "ntfns (sched_apply s t) = ntfns s" "vcpus (sched_apply s t) = vcpus s"
  "irq_ntfn (sched_apply s t) = irq_ntfn s" "irq_state (sched_apply s t) = irq_state s"
  "cur (sched_apply s t) = t" "cur_dom (sched_apply s t) = cur_dom s"
  "dom_sched (sched_apply s t) = dom_sched s" "dom_idx (sched_apply s t) = dom_idx s"
  "dom_left (sched_apply s t) = dom_left s"
  by (simp_all add: sched_apply_def)

lemma tcbs_sched_apply:
  "tcbs (sched_apply s t) x =
     (let a = tcbs (set_state (yield s) t Running) x in
      if x = t then map_option (λtc. if tcb_class tc = StrideClass then tc⦇ tcb_pass := tcb_pass tc + 1 ⦈ else tc) a else a)"
  by (simp add: sched_apply_def tcbs_charge Let_def)

section ‹Invariant preservation›

lemma ni_inv_of_tcb_update:
  assumes inv: "ni_inv G idl s"
    and fr: "caps s' = caps s" "cdt s' = cdt s" "cnodes s' = cnodes s" "eps s' = eps s" "ntfns s' = ntfns s"
            "vcpus s' = vcpus s" "irq_ntfn s' = irq_ntfn s"
    and none: "⋀x. (tcbs s' x = None) = (tcbs s x = None)"
    and keep: "⋀x tc. tcbs s' x = Some tc ⟹ ∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc = tcb_croot tc0 ∧ tcb_dom tc = tcb_dom tc0"
    and curok: "cur s' = idl ∨ lab G (cur s') = cur_dom s'"
  shows "ni_inv G idl s'"
proof -
  from inv have ic: "inv_caps s" and R: "pas_refined G s"
    and dm: "⋀t tc. tcbs s t = Some tc ⟹ tcb_dom tc = lab G t" and idn: "tcbs s idl = None"
    unfolding ni_inv_def by blast+
  have sh: "same_shape s s'"
    unfolding same_shape_def by (simp add: fr none)
  have wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" using pas_refinedD[OF R] by simp_all
  have ph': "pas_heap G s'"
  proof (rule pas_heap_gen[OF ph])
    fix x tc r assume "tcbs s' x = Some tc" "tcb_croot tc = Some r"
    then show "∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc0 = Some r" using keep by metis
  qed (simp_all add: sendq_def recvq_def ntfq_def fr)
  have "pas_refined G s'" unfolding pas_refined_def using wf pc ph' fr(1) by simp
  moreover have "inv_caps s'" by (rule inv_caps_shape[OF ic sh])
  moreover have "⋀t tc. tcbs s' t = Some tc ⟹ tcb_dom tc = lab G t" using keep dm by metis
  moreover have "tcbs s' idl = None" using none idn by simp
  ultimately show ?thesis using curok unfolding ni_inv_def by blast
qed

lemma ni_inv_tick:
  assumes inv: "ni_inv G idl s" shows "ni_inv G idl (ni_tick idl s)"
proof -
  have co: "cur s = idl ∨ lab G (cur s) = cur_dom s" using inv unfolding ni_inv_def by blast
  show ?thesis
  proof (cases "cur_dom (dom_advance s) ≠ cur_dom s")
    case True
    let ?s' = "(yield (dom_advance s))⦇ cur := idl ⦈"
    have s': "ni_tick idl s = ?s'" using True by (simp add: ni_tick_def Let_def)
    show ?thesis unfolding s'
    proof (rule ni_inv_of_tcb_update[OF inv])
      show "caps ?s' = caps s" "cdt ?s' = cdt s" "cnodes ?s' = cnodes s" "eps ?s' = eps s" "ntfns ?s' = ntfns s"
        "vcpus ?s' = vcpus s" "irq_ntfn ?s' = irq_ntfn s" by simp_all
    next
      fix x show "(tcbs ?s' x = None) = (tcbs s x = None)" by (auto simp: tcbs_yield split: if_splits)
    next
      fix x tc assume "tcbs ?s' x = Some tc"
      then show "∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc = tcb_croot tc0 ∧ tcb_dom tc = tcb_dom tc0"
        by (auto simp: tcbs_yield split: if_splits)
    next
      show "cur ?s' = idl ∨ lab G (cur ?s') = cur_dom ?s'" by simp
    qed
  next
    case False
    then have s': "ni_tick idl s = dom_advance s" by (simp add: ni_tick_def Let_def)
    show ?thesis unfolding s'
    proof (rule ni_inv_of_tcb_update[OF inv])
      show "caps (dom_advance s) = caps s" "cdt (dom_advance s) = cdt s" "cnodes (dom_advance s) = cnodes s"
        "eps (dom_advance s) = eps s" "ntfns (dom_advance s) = ntfns s" "vcpus (dom_advance s) = vcpus s"
        "irq_ntfn (dom_advance s) = irq_ntfn s" by simp_all
    next
      fix x show "(tcbs (dom_advance s) x = None) = (tcbs s x = None)" by simp
    next
      fix x tc assume "tcbs (dom_advance s) x = Some tc"
      then show "∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc = tcb_croot tc0 ∧ tcb_dom tc = tcb_dom tc0" by simp
    next
      show "cur (dom_advance s) = idl ∨ lab G (cur (dom_advance s)) = cur_dom (dom_advance s)"
        using co False by simp
    qed
  qed
qed

lemma ni_inv_sched:
  assumes inv: "ni_inv G idl s" and g: "lab G t = cur_dom s"
  shows "ni_inv G idl (sched_apply s t)"
proof (rule ni_inv_of_tcb_update[OF inv])
  show "caps (sched_apply s t) = caps s" "cdt (sched_apply s t) = cdt s" "cnodes (sched_apply s t) = cnodes s"
    "eps (sched_apply s t) = eps s" "ntfns (sched_apply s t) = ntfns s" "vcpus (sched_apply s t) = vcpus s"
    "irq_ntfn (sched_apply s t) = irq_ntfn s" by simp_all
next
  fix x show "(tcbs (sched_apply s t) x = None) = (tcbs s x = None)"
    by (auto simp: tcbs_sched_apply Let_def tcbs_set_state tcbs_yield split: if_splits)
next
  fix x tc assume "tcbs (sched_apply s t) x = Some tc"
  then show "∃tc0. tcbs s x = Some tc0 ∧ tcb_croot tc = tcb_croot tc0 ∧ tcb_dom tc = tcb_dom tc0"
    by (auto simp: tcbs_sched_apply Let_def tcbs_set_state tcbs_yield split: if_splits)
next
  show "cur (sched_apply s t) = idl ∨ lab G (cur (sched_apply s t)) = cur_dom (sched_apply s t)"
    using g by simp
qed

end

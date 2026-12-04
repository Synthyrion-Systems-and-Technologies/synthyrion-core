(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 for capability operations, part 3: local respect and the transfer
   of a successful invocation between equivalent states, for copy/mint, move, delete, revoke. *)
theory Synthyrion_NICap2
  imports Synthyrion_NICap
begin

section ‹Copy / mint›

lemma lr_copy:
  assumes inv: "ni_inv G idl s" and nf: "¬ lflow G (lab G t) u"
    and st: "step s t (OpCopy src dst rs b) = Some s1"
  shows "ni_eq G idl u s s1"
proof -
  have R: "pas_refined G s" using inv unfolding ni_inv_def by blast
  from step_forms(9)[OF st] have icd: "in_cspace s t dst" and op: "cap_derive_op s src dst rs b = Some s1" by blast+
  from derive_form[OF op] obtain c where s1: "s1 = s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst ↦ src) ⦈" by blast
  have fd: "lflow G (lab G t) (lab G (fst dst))"
  proof -
    have "Control ∈ pol G (lab G t) (lab G (fst dst))" by (rule ctl_slot[OF R icd])
    then have "pol G (lab G t) (lab G (fst dst)) ≠ {}" by auto
    then show ?thesis by (rule lflow_fwd)
  qed
  show ?thesis
  proof (rule ni_eq_of_touch_cap[OF nf derive_frame[OF op]])
    fix sl :: slot assume "caps s1 sl ≠ caps s sl"
    then have "sl = dst" by (auto simp: s1 split: if_splits)
    with fd show "lflow G (lab G t) (lab G (fst sl))" by simp
  next
    fix sl :: slot assume "cdt s1 sl ≠ cdt s sl"
    then have "sl = dst" by (auto simp: s1 split: if_splits)
    with fd show "lflow G (lab G t) (lab G (fst sl))" by simp
  qed
qed

lemma tr_copy:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and eu: "ni_eq G idl u s s'" and st: "step s t (OpCopy src dst rs b) = Some s1"
  shows "∃s1'. step s' t (OpCopy src dst rs b) = Some s1' ∧ ni_eq G idl u s1 s1'"
proof -
  have R: "pas_refined G s" and R': "pas_refined G s'" using i1 i2 unfolding ni_inv_def by blast+
  have P: "pas_heap G s" using pas_refinedD[OF R] by simp
  from cap_step_guard[OF st] have cs: "cur s = t" and ts: "tstate s t = Some Running" by blast+
  from step_forms(9)[OF st] have ics: "in_cspace s t src" and icd: "in_cspace s t dst"
    and op: "cap_derive_op s src dst rs b = Some s1" by blast+
  from derive_form[OF op] obtain c where vs: "valid_slot s src" and es: "empty_slot s dst"
    and dc: "derive_cap (caps s src) rs b = Some c"
    and s1: "s1 = s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst ↦ src) ⦈" by blast
  from guard_transfer[OF i1 i2 ev cs ts ics] have cs': "cur s' = t" and ts': "tstate s' t = Some Running"
    and ics': "in_cspace s' t src" and cps: "caps s' src = caps s src" by blast+
  have icd': "in_cspace s' t dst" by (rule in_cspace_transfer[OF R P ev icd])
  have fs: "lflow G (lab G (fst src)) (lab G t)" by (rule slot_visible_to_actor[OF R ics])
  have fd: "lflow G (lab G (fst dst)) (lab G t)" by (rule slot_visible_to_actor[OF R icd])
  have vs': "valid_slot s' src" using vs slot_vis_valid(1)[OF ev fs] by simp
  have es': "empty_slot s' dst"
    using es slot_vis_valid(1)[OF ev fd] slot_vis_valid(2)[OF ev fd] by (simp add: empty_slot_def)
  have op': "cap_derive_op s' src dst rs b = Some (s'⦇ caps := (caps s')(dst := c), cdt := (cdt s')(dst ↦ src) ⦈)"
    using vs' es' dc cps by (simp add: cap_derive_op_def)
  have st': "step s' t (OpCopy src dst rs b) = Some (s'⦇ caps := (caps s')(dst := c), cdt := (cdt s')(dst ↦ src) ⦈)"
    using cs' ts' ics' icd' op' by (simp add: step_def)
  have "ni_eq G idl u s1 (s'⦇ caps := (caps s')(dst := c), cdt := (cdt s')(dst ↦ src) ⦈)"
  proof (rule ni_eq_of_pair_cap[OF eu derive_frame[OF op] derive_frame[OF op']])
    fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u"
    show "caps s1 sl = caps (s'⦇ caps := (caps s')(dst := c), cdt := (cdt s')(dst ↦ src) ⦈) sl"
      using ni_eqD(8)[OF eu vx] by (simp add: s1)
    show "cdt s1 sl = cdt (s'⦇ caps := (caps s')(dst := c), cdt := (cdt s')(dst ↦ src) ⦈) sl"
      using ni_eqD(9)[OF eu vx] by (simp add: s1)
  qed
  with st' show ?thesis by blast
qed

end

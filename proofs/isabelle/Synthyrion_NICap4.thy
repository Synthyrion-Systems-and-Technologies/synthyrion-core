(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 for capability operations, part 5: revoke.  The descendant set of a
   slot the actor can reach is the same in two states that agree on the actor's view, because
   every derivation edge below such a slot joins CNodes visible to the actor. *)
theory Synthyrion_NICap4
  imports Synthyrion_NICap3
begin

lemma desc_transfer0:
  assumes P: "pas_cdt G s" and ev: "ni_eq G idl (lab G t) s s'" and r: "(x, z) ∈ (cdt_rel s)^+"
  shows "lflow G (lab G (fst z)) (lab G t) ⟶ (x, z) ∈ (cdt_rel s')^+"
  using r
proof (induction rule: trancl_induct)
  case (base z)
  show ?case
  proof
    assume fz: "lflow G (lab G (fst z)) (lab G t)"
    from base have e: "cdt s x = Some z" by (simp add: cdt_rel_def)
    have fx: "lflow G (lab G (fst x)) (lab G t)" by (rule lflow_trans[OF pas_cdtD(2)[OF P e] fz])
    have "cdt s' x = cdt s x" by (rule slot_vis_valid(3)[OF ev fx])
    with e have "cdt s' x = Some z" by simp
    then show "(x, z) ∈ (cdt_rel s')^+" by (auto simp: cdt_rel_def)
  qed
next
  case (step y z)
  show ?case
  proof
    assume fz: "lflow G (lab G (fst z)) (lab G t)"
    from step.hyps(2) have e: "cdt s y = Some z" by (simp add: cdt_rel_def)
    have fy: "lflow G (lab G (fst y)) (lab G t)" by (rule lflow_trans[OF pas_cdtD(2)[OF P e] fz])
    from step.IH fy have a: "(x, y) ∈ (cdt_rel s')^+" by blast
    have "cdt s' y = cdt s y" by (rule slot_vis_valid(3)[OF ev fy])
    with e have "(y, z) ∈ cdt_rel s'" by (simp add: cdt_rel_def)
    with a show "(x, z) ∈ (cdt_rel s')^+" by (rule trancl_into_trancl)
  qed
qed

lemma desc_eq:
  assumes P: "pas_cdt G s" and P': "pas_cdt G s'" and ev: "ni_eq G idl (lab G t) s s'"
    and fl: "lflow G (lab G (fst sl0)) (lab G t)"
  shows "descendants s sl0 = descendants s' sl0"
proof (rule set_eqI)
  fix x
  have ev': "ni_eq G idl (lab G t) s' s" by (rule ni_eq_sym[OF ev])
  show "(x ∈ descendants s sl0) = (x ∈ descendants s' sl0)"
  proof
    assume "x ∈ descendants s sl0"
    then have "(x, sl0) ∈ (cdt_rel s)^+" by (simp add: descendants_def)
    with desc_transfer0[OF P ev this] fl show "x ∈ descendants s' sl0" by (simp add: descendants_def)
  next
    assume "x ∈ descendants s' sl0"
    then have "(x, sl0) ∈ (cdt_rel s')^+" by (simp add: descendants_def)
    with desc_transfer0[OF P' ev' this] fl show "x ∈ descendants s sl0" by (simp add: descendants_def)
  qed
qed

lemma lr_revoke:
  assumes inv: "ni_inv G idl s" and P: "pas_cdt G s" and nf: "¬ lflow G (lab G t) u"
    and st: "step s t (OpRevoke sl0) = Some s1"
  shows "ni_eq G idl u s s1"
proof -
  have R: "pas_refined G s" using inv unfolding ni_inv_def by blast
  from step_forms(12)[OF st] have ics: "in_cspace s t sl0" and op: "cap_revoke_op s sl0 = Some s1" by blast+
  from revoke_form[OF op] have s1: "s1 = s⦇ caps := (λx. if x ∈ descendants s sl0 then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl0 then None else cdt s x) ⦈" by blast
  have fs: "lflow G (lab G t) (lab G (fst sl0))" by (rule fwd_ctl[OF R ics])
  show ?thesis
  proof (rule ni_eq_of_touch_cap[OF nf revoke_frame[OF op]])
    fix sl :: slot assume "caps s1 sl ≠ caps s sl"
    then have "sl ∈ descendants s sl0" by (auto simp: s1 split: if_splits)
    from fs desc_flow(1)[OF P this] show "lflow G (lab G t) (lab G (fst sl))" by (rule lflow_trans)
  next
    fix sl :: slot assume "cdt s1 sl ≠ cdt s sl"
    then have "sl ∈ descendants s sl0" by (auto simp: s1 split: if_splits)
    from fs desc_flow(1)[OF P this] show "lflow G (lab G t) (lab G (fst sl))" by (rule lflow_trans)
  qed
qed

lemma tr_revoke:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and P: "pas_cdt G s" and P': "pas_cdt G s'"
    and ev: "ni_eq G idl (lab G t) s s'"
    and eu: "ni_eq G idl u s s'" and st: "step s t (OpRevoke sl0) = Some s1"
  shows "∃s1'. step s' t (OpRevoke sl0) = Some s1' ∧ ni_eq G idl u s1 s1'"
proof -
  have R: "pas_refined G s" using i1 unfolding ni_inv_def by blast
  from cap_step_guard[OF st] have cs: "cur s = t" and ts: "tstate s t = Some Running" by blast+
  from step_forms(12)[OF st] have ics: "in_cspace s t sl0" and op: "cap_revoke_op s sl0 = Some s1" by blast+
  from revoke_form[OF op] have vs: "valid_slot s sl0"
    and s1: "s1 = s⦇ caps := (λx. if x ∈ descendants s sl0 then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl0 then None else cdt s x) ⦈" by blast+
  from guard_transfer[OF i1 i2 ev cs ts ics] have cs': "cur s' = t" and ts': "tstate s' t = Some Running"
    and ics': "in_cspace s' t sl0" by blast+
  have fs: "lflow G (lab G (fst sl0)) (lab G t)" by (rule slot_visible_to_actor[OF R ics])
  have vs': "valid_slot s' sl0" using vs slot_vis_valid(1)[OF ev fs] by simp
  have de: "descendants s' sl0 = descendants s sl0" by (rule desc_eq[OF P P' ev fs, symmetric])
  let ?s1' = "s'⦇ caps := (λx. if x ∈ descendants s' sl0 then NullCap else caps s' x),
                cdt := (λx. if x ∈ descendants s' sl0 then None else cdt s' x) ⦈"
  have op': "cap_revoke_op s' sl0 = Some ?s1'" using vs' by (simp add: cap_revoke_op_def)
  have st': "step s' t (OpRevoke sl0) = Some ?s1'" using cs' ts' ics' op' by (simp add: step_def)
  have "ni_eq G idl u s1 ?s1'"
  proof (rule ni_eq_of_pair_cap[OF eu revoke_frame[OF op] revoke_frame[OF op']])
    fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u"
    have c8: "caps s sl = caps s' sl" by (rule ni_eqD(8)[OF eu vx])
    have c9: "cdt s sl = cdt s' sl" by (rule ni_eqD(9)[OF eu vx])
    show "caps s1 sl = caps ?s1' sl" by (simp add: s1 de c8)
    show "cdt s1 sl = cdt ?s1' sl" by (simp add: s1 de c9)
  qed
  with st' show ?thesis by blast
qed

end

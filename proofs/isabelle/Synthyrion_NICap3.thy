(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 for capability operations, part 4: move, delete, revoke. *)
theory Synthyrion_NICap3
  imports Synthyrion_NICap2
begin

lemma fwd_ctl: "pas_refined G s ⟹ in_cspace s t a ⟹ lflow G (lab G t) (lab G (fst a))"
proof -
  assume R: "pas_refined G s" and ic: "in_cspace s t a"
  have "Control ∈ pol G (lab G t) (lab G (fst a))" by (rule ctl_slot[OF R ic])
  then have "pol G (lab G t) (lab G (fst a)) ≠ {}" by auto
  then show ?thesis by (rule lflow_fwd)
qed

section ‹Move›

lemma lr_move:
  assumes inv: "ni_inv G idl s" and P: "pas_cdt G s" and nf: "¬ lflow G (lab G t) u"
    and st: "step s t (OpMove src dst) = Some s1"
  shows "ni_eq G idl u s s1"
proof -
  have R: "pas_refined G s" using inv unfolding ni_inv_def by blast
  from step_forms(10)[OF st] have ics: "in_cspace s t src" and icd: "in_cspace s t dst"
    and op: "cap_move_op s src dst = Some s1" by blast+
  from move_form[OF op] have s1: "s1 = s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x)) ⦈" by blast
  have fs: "lflow G (lab G t) (lab G (fst src))" by (rule fwd_ctl[OF R ics])
  have fd: "lflow G (lab G t) (lab G (fst dst))" by (rule fwd_ctl[OF R icd])
  show ?thesis
  proof (rule ni_eq_of_touch_cap[OF nf move_frame[OF op]])
    fix sl :: slot assume "caps s1 sl ≠ caps s sl"
    then have "sl = src ∨ sl = dst" by (auto simp: s1 split: if_splits)
    then show "lflow G (lab G t) (lab G (fst sl))" using fs fd by blast
  next
    fix sl :: slot assume h: "cdt s1 sl ≠ cdt s sl"
    show "lflow G (lab G t) (lab G (fst sl))"
    proof (cases "sl = src")
      case True with fs show ?thesis by simp
    next
      case F1: False
      show ?thesis
      proof (cases "sl = dst")
        case True with fd show ?thesis by simp
      next
        case F2: False
        from h F1 F2 have "map_option (λy. if y = src then dst else y) (cdt s sl) ≠ cdt s sl" by (simp add: s1)
        then obtain p where p: "cdt s sl = Some p" by (cases "cdt s sl") auto
        with ‹map_option (λy. if y = src then dst else y) (cdt s sl) ≠ cdt s sl› have "p = src" by (auto split: if_splits)
        with p have "cdt s sl = Some src" by simp
        from pas_cdtD(1)[OF P this] have "lflow G (lab G (fst src)) (lab G (fst sl))" .
        from fs this show ?thesis by (rule lflow_trans)
      qed
    qed
  qed
qed

lemma tr_move:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and eu: "ni_eq G idl u s s'" and st: "step s t (OpMove src dst) = Some s1"
  shows "∃s1'. step s' t (OpMove src dst) = Some s1' ∧ ni_eq G idl u s1 s1'"
proof -
  have R: "pas_refined G s" using i1 unfolding ni_inv_def by blast
  have P: "pas_heap G s" using pas_refinedD[OF R] by simp
  from cap_step_guard[OF st] have cs: "cur s = t" and ts: "tstate s t = Some Running" by blast+
  from step_forms(10)[OF st] have ics: "in_cspace s t src" and icd: "in_cspace s t dst"
    and op: "cap_move_op s src dst = Some s1" by blast+
  from move_form[OF op] have vs: "valid_slot s src" and es: "empty_slot s dst" and nn: "caps s src ≠ NullCap"
    and s1: "s1 = s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x)) ⦈" by blast+
  from guard_transfer[OF i1 i2 ev cs ts ics] have cs': "cur s' = t" and ts': "tstate s' t = Some Running"
    and ics': "in_cspace s' t src" and cps: "caps s' src = caps s src" by blast+
  have icd': "in_cspace s' t dst" by (rule in_cspace_transfer[OF R P ev icd])
  have fs: "lflow G (lab G (fst src)) (lab G t)" by (rule slot_visible_to_actor[OF R ics])
  have fd: "lflow G (lab G (fst dst)) (lab G t)" by (rule slot_visible_to_actor[OF R icd])
  have cds: "cdt s' src = cdt s src" by (rule slot_vis_valid(3)[OF ev fs])
  have vs': "valid_slot s' src" using vs slot_vis_valid(1)[OF ev fs] by simp
  have es': "empty_slot s' dst"
    using es slot_vis_valid(1)[OF ev fd] slot_vis_valid(2)[OF ev fd] by (simp add: empty_slot_def)
  let ?s1' = "s'⦇ caps := (caps s')(dst := caps s' src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s' src else cdt s' x)) ⦈"
  have op': "cap_move_op s' src dst = Some ?s1'" using vs' es' nn cps by (simp add: cap_move_op_def)
  have st': "step s' t (OpMove src dst) = Some ?s1'" using cs' ts' ics' icd' op' by (simp add: step_def)
  have "ni_eq G idl u s1 ?s1'"
  proof (rule ni_eq_of_pair_cap[OF eu move_frame[OF op] move_frame[OF op']])
    fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u"
    have c8: "caps s sl = caps s' sl" by (rule ni_eqD(8)[OF eu vx])
    have c9: "cdt s sl = cdt s' sl" by (rule ni_eqD(9)[OF eu vx])
    show "caps s1 sl = caps ?s1' sl"
      by (cases "sl = src"; cases "sl = dst") (simp_all add: s1 cps c8)
    show "cdt s1 sl = cdt ?s1' sl"
      by (cases "sl = src"; cases "sl = dst") (simp_all add: s1 cds c9)
  qed
  with st' show ?thesis by blast
qed

section ‹Delete›

lemma lr_delete:
  assumes inv: "ni_inv G idl s" and P: "pas_cdt G s" and nf: "¬ lflow G (lab G t) u"
    and st: "step s t (OpDelete sl0) = Some s1"
  shows "ni_eq G idl u s s1"
proof -
  have R: "pas_refined G s" using inv unfolding ni_inv_def by blast
  from step_forms(11)[OF st] have ics: "in_cspace s t sl0" and op: "cap_delete_op s sl0 = Some s1" by blast+
  from delete_form[OF op] have s1: "s1 = s⦇ caps := (caps s)(sl0 := NullCap),
                cdt := (λx. if x = sl0 then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl0 then cdt s sl0 else Some p)) ⦈" by blast
  have fs: "lflow G (lab G t) (lab G (fst sl0))" by (rule fwd_ctl[OF R ics])
  show ?thesis
  proof (rule ni_eq_of_touch_cap[OF nf delete_frame[OF op]])
    fix sl :: slot assume "caps s1 sl ≠ caps s sl"
    then have "sl = sl0" by (auto simp: s1 split: if_splits)
    with fs show "lflow G (lab G t) (lab G (fst sl))" by simp
  next
    fix sl :: slot assume h: "cdt s1 sl ≠ cdt s sl"
    show "lflow G (lab G t) (lab G (fst sl))"
    proof (cases "sl = sl0")
      case True with fs show ?thesis by simp
    next
      case False
      then obtain p where p: "cdt s sl = Some p" using h by (cases "cdt s sl") (auto simp: s1)
      with h False have "p = sl0" by (auto simp: s1 split: if_splits)
      with p have "cdt s sl = Some sl0" by simp
      from pas_cdtD(1)[OF P this] have "lflow G (lab G (fst sl0)) (lab G (fst sl))" .
      from fs this show ?thesis by (rule lflow_trans)
    qed
  qed
qed

lemma tr_delete:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl s'" and ev: "ni_eq G idl (lab G t) s s'"
    and eu: "ni_eq G idl u s s'" and st: "step s t (OpDelete sl0) = Some s1"
  shows "∃s1'. step s' t (OpDelete sl0) = Some s1' ∧ ni_eq G idl u s1 s1'"
proof -
  have R: "pas_refined G s" using i1 unfolding ni_inv_def by blast
  from cap_step_guard[OF st] have cs: "cur s = t" and ts: "tstate s t = Some Running" by blast+
  from step_forms(11)[OF st] have ics: "in_cspace s t sl0" and op: "cap_delete_op s sl0 = Some s1" by blast+
  from delete_form[OF op] have vs: "valid_slot s sl0" and nn: "caps s sl0 ≠ NullCap"
    and s1: "s1 = s⦇ caps := (caps s)(sl0 := NullCap),
                cdt := (λx. if x = sl0 then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl0 then cdt s sl0 else Some p)) ⦈" by blast+
  from guard_transfer[OF i1 i2 ev cs ts ics] have cs': "cur s' = t" and ts': "tstate s' t = Some Running"
    and ics': "in_cspace s' t sl0" and cps: "caps s' sl0 = caps s sl0" by blast+
  have fs: "lflow G (lab G (fst sl0)) (lab G t)" by (rule slot_visible_to_actor[OF R ics])
  have cds: "cdt s' sl0 = cdt s sl0" by (rule slot_vis_valid(3)[OF ev fs])
  have vs': "valid_slot s' sl0" using vs slot_vis_valid(1)[OF ev fs] by simp
  let ?s1' = "s'⦇ caps := (caps s')(sl0 := NullCap),
                cdt := (λx. if x = sl0 then None
                          else (case cdt s' x of None ⇒ None
                                | Some p ⇒ if p = sl0 then cdt s' sl0 else Some p)) ⦈"
  have op': "cap_delete_op s' sl0 = Some ?s1'" using vs' nn cps by (simp add: cap_delete_op_def)
  have st': "step s' t (OpDelete sl0) = Some ?s1'" using cs' ts' ics' op' by (simp add: step_def)
  have "ni_eq G idl u s1 ?s1'"
  proof (rule ni_eq_of_pair_cap[OF eu delete_frame[OF op] delete_frame[OF op']])
    fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u"
    have c8: "caps s sl = caps s' sl" by (rule ni_eqD(8)[OF eu vx])
    have c9: "cdt s sl = cdt s' sl" by (rule ni_eqD(9)[OF eu vx])
    show "caps s1 sl = caps ?s1' sl" by (cases "sl = sl0") (simp_all add: s1 c8)
    show "cdt s1 sl = cdt ?s1' sl" by (cases "sl = sl0") (simp_all add: s1 cds c9 split: option.splits)
  qed
  with st' show ?thesis by blast
qed

end

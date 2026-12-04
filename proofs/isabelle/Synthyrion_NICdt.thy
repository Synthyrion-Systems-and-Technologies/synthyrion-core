(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 for capability operations, part 1: the CDT-edge invariant.
   A derivation edge only joins CNodes whose labels flow into each other (both ways).  So
   the children and the descendants of a slot that an actor can reach are visible to that
   actor, and move, delete and revoke touch only objects that flow from the actor. *)
theory Synthyrion_NICdt
  imports Synthyrion_IpcInv3
begin

definition pas_cdt :: "aag ⇒ kstate ⇒ bool" where
  "pas_cdt G s ≡ ∀c p. cdt s c = Some p ⟶
       lflow G (lab G (fst p)) (lab G (fst c)) ∧ lflow G (lab G (fst c)) (lab G (fst p))"

lemma pas_cdtD:
  "pas_cdt G s ⟹ cdt s c = Some p ⟹ lflow G (lab G (fst p)) (lab G (fst c))"
  "pas_cdt G s ⟹ cdt s c = Some p ⟹ lflow G (lab G (fst c)) (lab G (fst p))"
  unfolding pas_cdt_def by blast+

lemma pas_cdt_cong: "cdt s1 = cdt s ⟹ pas_cdt G s1 = pas_cdt G s"
  by (simp add: pas_cdt_def)

lemma desc_flow:
  assumes P: "pas_cdt G s" and x: "x ∈ descendants s sl"
  shows "lflow G (lab G (fst sl)) (lab G (fst x))" "lflow G (lab G (fst x)) (lab G (fst sl))"
proof -
  have "(x, sl) ∈ (cdt_rel s)^+" using x by (simp add: descendants_def)
  then have "lflow G (lab G (fst sl)) (lab G (fst x)) ∧ lflow G (lab G (fst x)) (lab G (fst sl))"
  proof (induction rule: trancl_induct)
    case (base y)
    then have e: "cdt s x = Some y" by (simp add: cdt_rel_def)
    show ?case using pas_cdtD(1)[OF P e] pas_cdtD(2)[OF P e] by blast
  next
    case (step y z)
    then have e: "cdt s y = Some z" by (simp add: cdt_rel_def)
    have a: "lflow G (lab G (fst z)) (lab G (fst y))" "lflow G (lab G (fst y)) (lab G (fst z))"
      using pas_cdtD(1)[OF P e] pas_cdtD(2)[OF P e] by simp_all
    from step.IH have b: "lflow G (lab G (fst y)) (lab G (fst x))" "lflow G (lab G (fst x)) (lab G (fst y))" by blast+
    show ?case by (intro conjI) (rule lflow_trans[OF a(1) b(1)], rule lflow_trans[OF b(2) a(2)])
  qed
  then show "lflow G (lab G (fst sl)) (lab G (fst x))" "lflow G (lab G (fst x)) (lab G (fst sl))" by blast+
qed

lemma flows_of_cspace:
  assumes R: "pas_refined G s" and ia: "in_cspace s t a" and ib: "in_cspace s t b"
  shows "lflow G (lab G (fst a)) (lab G (fst b))"
proof -
  have x: "lflow G (lab G (fst a)) (lab G t)" by (rule slot_visible_to_actor[OF R ia])
  have "Control ∈ pol G (lab G t) (lab G (fst b))" by (rule ctl_slot[OF R ib])
  then have "pol G (lab G t) (lab G (fst b)) ≠ {}" by auto
  then have y: "lflow G (lab G t) (lab G (fst b))" by (rule lflow_fwd)
  show ?thesis by (rule lflow_trans[OF x y])
qed

section ‹The invariant is preserved by the capability operations›

lemma cdt_no_self:
  assumes ic: "inv_caps s" and e: "cdt s c = Some p" shows "p ≠ c"
proof
  assume "p = c"
  obtain d :: "slot ⇒ nat" where d: "⋀c p. cdt s c = Some p ⟹ d p < d c" using inv_capsD(1)[OF ic] by blast
  from d[OF e] ‹p = c› show False by simp
qed

lemma pas_cdt_derive:
  assumes R: "pas_refined G s" and P: "pas_cdt G s" and ics: "in_cspace s t src" and icd: "in_cspace s t dst"
    and op: "cap_derive_op s src dst rs b = Some s1"
  shows "pas_cdt G s1"
proof -
  from op obtain c where s1: "s1 = s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst ↦ src) ⦈"
    unfolding cap_derive_op_def by (auto split: if_splits option.splits)
  have f1: "lflow G (lab G (fst src)) (lab G (fst dst))" by (rule flows_of_cspace[OF R ics icd])
  have f2: "lflow G (lab G (fst dst)) (lab G (fst src))" by (rule flows_of_cspace[OF R icd ics])
  show ?thesis unfolding pas_cdt_def s1
  proof (intro allI impI)
    fix x p assume h: "cdt (s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst ↦ src) ⦈) x = Some p"
    show "lflow G (lab G (fst p)) (lab G (fst x)) ∧ lflow G (lab G (fst x)) (lab G (fst p))"
    proof (cases "x = dst")
      case True with h have "p = src" by simp
      with True f1 f2 show ?thesis by simp
    next
      case False with h have e: "cdt s x = Some p" by simp
      show ?thesis using pas_cdtD(1)[OF P e] pas_cdtD(2)[OF P e] by blast
    qed
  qed
qed

lemma pas_cdt_move:
  assumes ic: "inv_caps s" and R: "pas_refined G s" and P: "pas_cdt G s" and ics: "in_cspace s t src" and icd: "in_cspace s t dst"
    and op: "cap_move_op s src dst = Some s1"
  shows "pas_cdt G s1"
proof -
  from op have s1: "s1 = s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x)) ⦈"
    unfolding cap_move_op_def by (auto split: if_splits)
  have f1: "lflow G (lab G (fst src)) (lab G (fst dst))" by (rule flows_of_cspace[OF R ics icd])
  have f2: "lflow G (lab G (fst dst)) (lab G (fst src))" by (rule flows_of_cspace[OF R icd ics])
  show ?thesis unfolding pas_cdt_def s1
  proof (intro allI impI)
    fix x p assume h: "cdt (s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x)) ⦈) x = Some p"
    then have xs: "x ≠ src" by (auto split: if_splits)
    show "lflow G (lab G (fst p)) (lab G (fst x)) ∧ lflow G (lab G (fst x)) (lab G (fst p))"
    proof (cases "x = dst")
      case True
      from h xs True have mo: "map_option (λy. if y = src then dst else y) (cdt s src) = Some p" by simp
      from mo_Some[OF mo] obtain q where q: "cdt s src = Some q" and pq: "p = (if q = src then dst else q)" by auto
      from cdt_no_self[OF ic q] have qs: "q ≠ src" by simp
      with pq have pe: "p = q" by simp
      have a: "lflow G (lab G (fst q)) (lab G (fst src))" "lflow G (lab G (fst src)) (lab G (fst q))"
        using pas_cdtD(1)[OF P q] pas_cdtD(2)[OF P q] by simp_all
      show ?thesis using True pe lflow_trans[OF a(1) f1] lflow_trans[OF f2 a(2)] by simp
    next
      case False
      from h xs False have mo: "map_option (λy. if y = src then dst else y) (cdt s x) = Some p" by simp
      from mo_Some[OF mo] obtain q where q: "cdt s x = Some q" and pq: "p = (if q = src then dst else q)" by auto
      have a: "lflow G (lab G (fst q)) (lab G (fst x))" "lflow G (lab G (fst x)) (lab G (fst q))"
        using pas_cdtD(1)[OF P q] pas_cdtD(2)[OF P q] by simp_all
      show ?thesis
      proof (cases "q = src")
        case True
        with pq have "p = dst" by simp
        with True a f1 f2 show ?thesis using lflow_trans by blast
      next
        case F2: False
        with pq have "p = q" by simp
        with a show ?thesis by simp
      qed
    qed
  qed
qed

lemma pas_cdt_delete:
  assumes P: "pas_cdt G s" and op: "cap_delete_op s sl = Some s1"
  shows "pas_cdt G s1"
proof -
  from op have s1: "s1 = s⦇ caps := (caps s)(sl := NullCap),
                cdt := (λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p)) ⦈"
    unfolding cap_delete_op_def by (auto split: if_splits)
  show ?thesis unfolding pas_cdt_def s1
  proof (intro allI impI)
    fix x p assume h: "cdt (s⦇ caps := (caps s)(sl := NullCap),
                cdt := (λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p)) ⦈) x = Some p"
    then have xs: "x ≠ sl" by (auto split: if_splits)
    from h xs obtain q where q: "cdt s x = Some q" and pq: "(if q = sl then cdt s sl else Some q) = Some p"
      by (auto split: option.splits if_splits)
    show "lflow G (lab G (fst p)) (lab G (fst x)) ∧ lflow G (lab G (fst x)) (lab G (fst p))"
    proof (cases "q = sl")
      case True
      with pq have qp: "cdt s sl = Some p" by simp
      from True q have xq: "cdt s x = Some sl" by simp
      have a1: "lflow G (lab G (fst sl)) (lab G (fst x))" "lflow G (lab G (fst x)) (lab G (fst sl))"
        using pas_cdtD(1)[OF P xq] pas_cdtD(2)[OF P xq] by simp_all
      have a2: "lflow G (lab G (fst p)) (lab G (fst sl))" "lflow G (lab G (fst sl)) (lab G (fst p))"
        using pas_cdtD(1)[OF P qp] pas_cdtD(2)[OF P qp] by simp_all
      show ?thesis using lflow_trans[OF a2(1) a1(1)] lflow_trans[OF a1(2) a2(2)] by blast
    next
      case False
      with pq have "p = q" by simp
      show ?thesis using pas_cdtD(1)[OF P q] pas_cdtD(2)[OF P q] ‹p = q› by simp
    qed
  qed
qed

lemma pas_cdt_revoke:
  assumes P: "pas_cdt G s" and op: "cap_revoke_op s sl = Some s1"
  shows "pas_cdt G s1"
proof -
  from op have s1: "s1 = s⦇ caps := (λx. if x ∈ descendants s sl then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl then None else cdt s x) ⦈"
    unfolding cap_revoke_op_def by (auto split: if_splits)
  show ?thesis unfolding pas_cdt_def s1
  proof (intro allI impI)
    fix x p assume "cdt (s⦇ caps := (λx. if x ∈ descendants s sl then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl then None else cdt s x) ⦈) x = Some p"
    then have e: "cdt s x = Some p" by (auto split: if_splits)
    show "lflow G (lab G (fst p)) (lab G (fst x)) ∧ lflow G (lab G (fst x)) (lab G (fst p))"
      using pas_cdtD(1)[OF P e] pas_cdtD(2)[OF P e] by blast
  qed
qed

lemma pas_cdt_retype:
  assumes R: "pas_refined G s" and P: "pas_cdt G s" and icu: "in_cspace s t us" and icd: "in_cspace s t dst"
    and op: "retype_op s us dst ty = Some s1"
  shows "pas_cdt G s1"
proof -
  from op obtain b sz fr where
    s1: "s1 = (new_obj s (b + fr) ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈"
    unfolding retype_op_def by (auto split: cap.splits if_splits)
  have f1: "lflow G (lab G (fst us)) (lab G (fst dst))" by (rule flows_of_cspace[OF R icu icd])
  have f2: "lflow G (lab G (fst dst)) (lab G (fst us))" by (rule flows_of_cspace[OF R icd icu])
  show ?thesis unfolding pas_cdt_def s1
  proof (intro allI impI)
    fix x p assume h: "cdt ((new_obj s (b + fr) ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈) x = Some p"
    show "lflow G (lab G (fst p)) (lab G (fst x)) ∧ lflow G (lab G (fst x)) (lab G (fst p))"
    proof (cases "x = dst")
      case True with h have "p = us" by simp
      with True f1 f2 show ?thesis by simp
    next
      case False with h have e: "cdt s x = Some p" by simp
      show ?thesis using pas_cdtD(1)[OF P e] pas_cdtD(2)[OF P e] by blast
    qed
  qed
qed

end

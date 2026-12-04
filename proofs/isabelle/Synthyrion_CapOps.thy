(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core abstract specification, part 3: invariant preservation for
   move, delete and revoke (copy/mint is in Synthyrion_Cap). *)
theory Synthyrion_CapOps
  imports Synthyrion_Cap
begin

text ‹The invariant of a state whose caps and cdt components were replaced, stated about
  the new components over the unchanged object heaps; this keeps every proof below free of
  record-update bookkeeping.›
definition inv_caps_gen :: "kstate ⇒ (slot ⇒ cap) ⇒ (slot ⇒ slot option) ⇒ bool" where
  "inv_caps_gen s c' t' ≡
     (∃d::slot ⇒ nat. ∀c p. t' c = Some p ⟶ d p < d c)
   ∧ (∀c p. t' c = Some p ⟶ c' c ≠ NullCap ∧ c' p ≠ NullCap)
   ∧ (∀sl. c' sl ≠ NullCap ⟶ valid_slot s sl)
   ∧ (∀sl. cap_valid s (c' sl))
   ∧ (∀sl b sz fr a. c' sl = UntypedCap b sz fr ⟶ a ∈ free_range b sz fr ⟶ ¬ obj_exists s a)
   ∧ (∀sl1 sl2 b1 sz1 f1 b2 sz2 f2. sl1 ≠ sl2 ⟶ c' sl1 = UntypedCap b1 sz1 f1
        ⟶ c' sl2 = UntypedCap b2 sz2 f2
        ⟶ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {})"

lemma inv_caps_upd_eq:
  "inv_caps (s⦇ caps := c', cdt := t' ⦈) = inv_caps_gen s c' t'"
  by (simp add: inv_caps_def inv_caps_gen_def)

lemma inv_caps_gen_id: "inv_caps s ⟹ inv_caps_gen s (caps s) (cdt s)"
  by (simp add: inv_caps_def inv_caps_gen_def)

lemma mo_Some: "map_option f xo = Some y ⟹ ∃z. xo = Some z ∧ y = f z"
  by (cases xo) auto

section ‹Move›

lemma cap_move_op_inv:
  assumes inv: "inv_caps s" and op: "cap_move_op s src dst = Some s'"
  shows "inv_caps s'"
proof -
  from op have g: "valid_slot s src" "empty_slot s dst" "caps s src ≠ NullCap"
    and s': "s' = s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x)) ⦈"
    unfolding cap_move_op_def by (auto split: if_splits)
  have dst_null: "caps s dst = NullCap" and dst_valid: "valid_slot s dst"
    using g(2) by (simp_all add: empty_slot_def)
  have ne: "src ≠ dst" using g(3) dst_null by auto
  obtain d :: "slot ⇒ nat" where d: "⋀c p. cdt s c = Some p ⟹ d p < d c"
    using inv_capsD(1)[OF inv] by blast
  have c2: "⋀c p. cdt s c = Some p ⟹ caps s c ≠ NullCap ∧ caps s p ≠ NullCap"
    using inv_capsD(2)[OF inv] .
  have par_nn: "⋀x p. cdt s x = Some p ⟹ p ≠ dst" using c2 dst_null by blast
  have src_nn_par: "⋀p. cdt s src = Some p ⟹ p ≠ src" using d by force
  let ?c' = "(caps s)(dst := caps s src, src := NullCap)"
  let ?t' = "(λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x))"
  have cu: "⋀sl b sz fr. ?c' sl = UntypedCap b sz fr ⟹
              (sl = dst ∧ caps s src = UntypedCap b sz fr) ∨ (sl ≠ dst ∧ sl ≠ src ∧ caps s sl = UntypedCap b sz fr)"
    using ne by (auto simp: fun_upd_def split: if_splits)
  have rank: "∃d'::slot ⇒ nat. ∀c p. ?t' c = Some p ⟶ d' p < d' c"
  proof (rule exI[where x="λy. if y = dst then d src else d y"], intro allI impI)
    fix x q assume h: "?t' x = Some q"
    then have xs: "x ≠ src" by (auto split: if_splits)
    show "(if q = dst then d src else d q) < (if x = dst then d src else d x)"
    proof (cases "x = dst")
      case True
      from h xs True have mo: "map_option (λy. if y = src then dst else y) (cdt s src) = Some q" by simp
      from mo_Some[OF mo] obtain p where p: "cdt s src = Some p" and q: "q = (if p = src then dst else p)" by auto
      from p have "p ≠ src" using src_nn_par by blast
      moreover from p have "p ≠ dst" using par_nn by blast
      ultimately have "q = p" using q by simp
      then show ?thesis using True d[OF p] `p ≠ dst` by simp
    next
      case False
      from h xs False have mo: "map_option (λy. if y = src then dst else y) (cdt s x) = Some q" by simp
      from mo_Some[OF mo] obtain p where p: "cdt s x = Some p" and q: "q = (if p = src then dst else p)" by auto
      from p have pd: "p ≠ dst" using par_nn by blast
      show ?thesis
      proof (cases "p = src")
        case True
        with q have "q = dst" by simp
        then show ?thesis using False d[OF p] True by simp
      next
        case False' : False
        with q have "q = p" by simp
        then show ?thesis using False d[OF p] pd by simp
      qed
    qed
  qed
  have c2': "∀c p. ?t' c = Some p ⟶ ?c' c ≠ NullCap ∧ ?c' p ≠ NullCap"
  proof (intro allI impI)
    fix x q assume h: "?t' x = Some q"
    then have xs: "x ≠ src" by (auto split: if_splits)
    show "?c' x ≠ NullCap ∧ ?c' q ≠ NullCap"
    proof (cases "x = dst")
      case True
      from h xs True have mo: "map_option (λy. if y = src then dst else y) (cdt s src) = Some q" by simp
      from mo_Some[OF mo] obtain p where p: "cdt s src = Some p" and q: "q = (if p = src then dst else p)" by auto
      from p have "p ≠ src" using src_nn_par by blast
      moreover from p have "p ≠ dst" using par_nn by blast
      ultimately have qp: "q = p" using q by simp
      show ?thesis using True qp xs ne g(3) c2[OF p] `p ≠ src` `p ≠ dst` by (simp add: fun_upd_def)
    next
      case False
      from h xs False have mo: "map_option (λy. if y = src then dst else y) (cdt s x) = Some q" by simp
      from mo_Some[OF mo] obtain p where p: "cdt s x = Some p" and q: "q = (if p = src then dst else p)" by auto
      from p have pd: "p ≠ dst" using par_nn by blast
      show ?thesis
      proof (cases "p = src")
        case True
        with q have "q = dst" by simp
        then show ?thesis using False xs c2[OF p] g(3) ne[symmetric] by (simp add: fun_upd_def)
      next
        case F2: False
        with q have "q = p" by simp
        then show ?thesis using False xs F2 pd c2[OF p] by (simp add: fun_upd_def)
      qed
    qed
  qed
  have "inv_caps_gen s ?c' ?t'"
    unfolding inv_caps_gen_def
  proof (intro conjI)
    show "∃d'::slot ⇒ nat. ∀c p. ?t' c = Some p ⟶ d' p < d' c" by (rule rank)
    show "∀c p. ?t' c = Some p ⟶ ?c' c ≠ NullCap ∧ ?c' p ≠ NullCap" by (rule c2')
    show "∀sl. ?c' sl ≠ NullCap ⟶ valid_slot s sl"
      using inv_capsD(3)[OF inv] dst_valid by (auto simp: fun_upd_def)
    show "∀sl. cap_valid s (?c' sl)"
      using inv_capsD(4)[OF inv] by (auto simp: fun_upd_def)
    show "∀sl b sz fr a. ?c' sl = UntypedCap b sz fr ⟶ a ∈ free_range b sz fr ⟶ ¬ obj_exists s a"
      using cu inv_capsD(5)[OF inv] by blast
    show "∀sl1 sl2 b1 sz1 f1 b2 sz2 f2. sl1 ≠ sl2 ⟶ ?c' sl1 = UntypedCap b1 sz1 f1
        ⟶ ?c' sl2 = UntypedCap b2 sz2 f2 ⟶ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
    proof (intro allI impI)
      fix sl1 sl2 b1 sz1 f1 b2 sz2 f2
      assume n12: "sl1 ≠ sl2" and h1: "?c' sl1 = UntypedCap b1 sz1 f1" and h2: "?c' sl2 = UntypedCap b2 sz2 f2"
      from cu[OF h1] cu[OF h2] show "free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
      proof (elim disjE conjE)
        assume "sl1 = dst" "caps s src = UntypedCap b1 sz1 f1" "sl2 = dst" "caps s src = UntypedCap b2 sz2 f2"
        with n12 show ?thesis by simp
      next
        assume "sl1 = dst" "caps s src = UntypedCap b1 sz1 f1" "sl2 ≠ dst" "sl2 ≠ src" "caps s sl2 = UntypedCap b2 sz2 f2"
        then show ?thesis using ut_disjD[OF inv, of src sl2] by simp
      next
        assume "sl1 ≠ dst" "sl1 ≠ src" "caps s sl1 = UntypedCap b1 sz1 f1" "sl2 = dst" "caps s src = UntypedCap b2 sz2 f2"
        then show ?thesis using ut_disjD[OF inv, of sl1 src] by simp
      next
        assume "sl1 ≠ dst" "sl1 ≠ src" "caps s sl1 = UntypedCap b1 sz1 f1"
          "sl2 ≠ dst" "sl2 ≠ src" "caps s sl2 = UntypedCap b2 sz2 f2"
        then show ?thesis using ut_disjD[OF inv n12] by simp
      qed
    qed
  qed
  then show ?thesis using s' inv_caps_upd_eq by simp
qed

section ‹Delete›

lemma cap_delete_op_inv:
  assumes inv: "inv_caps s" and op: "cap_delete_op s sl = Some s'"
  shows "inv_caps s'"
proof -
  from op have g: "valid_slot s sl" "caps s sl ≠ NullCap"
    and s': "s' = s⦇ caps := (caps s)(sl := NullCap),
                cdt := (λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p)) ⦈"
    unfolding cap_delete_op_def by (auto split: if_splits)
  obtain d :: "slot ⇒ nat" where d: "⋀c p. cdt s c = Some p ⟹ d p < d c"
    using inv_capsD(1)[OF inv] by blast
  have c2: "⋀c p. cdt s c = Some p ⟹ caps s c ≠ NullCap ∧ caps s p ≠ NullCap"
    using inv_capsD(2)[OF inv] .
  let ?c' = "(caps s)(sl := NullCap)"
  let ?t' = "(λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p))"
  have nself: "cdt s sl ≠ Some sl" using d by blast
  have edge: "⋀x q. ?t' x = Some q ⟹ x ≠ sl ∧ q ≠ sl ∧ ((cdt s x = Some q) ∨ (cdt s x = Some sl ∧ cdt s sl = Some q))"
    using nself by (auto split: if_splits option.splits)
  have "inv_caps_gen s ?c' ?t'"
    unfolding inv_caps_gen_def
  proof (intro conjI)
    show "∃d'::slot ⇒ nat. ∀c p. ?t' c = Some p ⟶ d' p < d' c"
    proof (rule exI[where x=d], intro allI impI)
      fix x q assume "?t' x = Some q"
      from edge[OF this] show "d q < d x" using d less_trans by blast
    qed
    show "∀c p. ?t' c = Some p ⟶ ?c' c ≠ NullCap ∧ ?c' p ≠ NullCap"
    proof (intro allI impI)
      fix x q assume "?t' x = Some q"
      from edge[OF this] have e: "x ≠ sl" "q ≠ sl"
        and e2: "cdt s x = Some q ∨ (cdt s x = Some sl ∧ cdt s sl = Some q)" by blast+
      from e2 have "caps s x ≠ NullCap ∧ caps s q ≠ NullCap"
      proof
        assume "cdt s x = Some q" then show ?thesis by (rule c2)
      next
        assume "cdt s x = Some sl ∧ cdt s sl = Some q"
        then show ?thesis using c2[of x sl] c2[of sl q] by blast
      qed
      then show "?c' x ≠ NullCap ∧ ?c' q ≠ NullCap" using e by simp
    qed
    show "∀sl'. ?c' sl' ≠ NullCap ⟶ valid_slot s sl'" using inv_capsD(3)[OF inv] by (auto simp: fun_upd_def)
    show "∀sl'. cap_valid s (?c' sl')" using inv_capsD(4)[OF inv] by (auto simp: fun_upd_def)
    show "∀sl' b sz fr a. ?c' sl' = UntypedCap b sz fr ⟶ a ∈ free_range b sz fr ⟶ ¬ obj_exists s a"
      using inv_capsD(5)[OF inv] by (auto simp: fun_upd_def split: if_splits)
    show "∀sl1 sl2 b1 sz1 f1 b2 sz2 f2. sl1 ≠ sl2 ⟶ ?c' sl1 = UntypedCap b1 sz1 f1
        ⟶ ?c' sl2 = UntypedCap b2 sz2 f2 ⟶ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
    proof (intro allI impI)
      fix sl1 sl2 :: slot and b1 sz1 f1 b2 sz2 f2 :: nat
      assume n12: "sl1 ≠ sl2" and h1: "?c' sl1 = UntypedCap b1 sz1 f1" and h2: "?c' sl2 = UntypedCap b2 sz2 f2"
      from h1 have a1: "caps s sl1 = UntypedCap b1 sz1 f1" by (cases "sl1 = sl") simp_all
      from h2 have a2: "caps s sl2 = UntypedCap b2 sz2 f2" by (cases "sl2 = sl") simp_all
      show "free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}" by (rule ut_disjD[OF inv n12 a1 a2])
    qed
  qed
  then show ?thesis using s' inv_caps_upd_eq by simp
qed

section ‹Revoke›

lemma cap_revoke_op_inv:
  assumes inv: "inv_caps s" and op: "cap_revoke_op s sl = Some s'"
  shows "inv_caps s'"
proof -
  from op have s': "s' = s⦇ caps := (λx. if x ∈ descendants s sl then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl then None else cdt s x) ⦈"
    unfolding cap_revoke_op_def by (auto split: if_splits)
  obtain d :: "slot ⇒ nat" where d: "⋀c p. cdt s c = Some p ⟹ d p < d c"
    using inv_capsD(1)[OF inv] by blast
  have c2: "⋀c p. cdt s c = Some p ⟹ caps s c ≠ NullCap ∧ caps s p ≠ NullCap"
    using inv_capsD(2)[OF inv] .
  let ?D = "descendants s sl"
  let ?c' = "(λx. if x ∈ ?D then NullCap else caps s x)"
  let ?t' = "(λx. if x ∈ ?D then None else cdt s x)"
  have closed: "⋀x p. cdt s x = Some p ⟹ p ∈ ?D ⟹ x ∈ ?D"
  proof -
    fix x p assume a: "cdt s x = Some p" and b: "p ∈ descendants s sl"
    from a have "(x, p) ∈ cdt_rel s" by (simp add: cdt_rel_def)
    moreover from b have "(p, sl) ∈ (cdt_rel s)^+" by (simp add: descendants_def)
    ultimately have "(x, sl) ∈ (cdt_rel s)^+" by (rule trancl_into_trancl2)
    then show "x ∈ descendants s sl" by (simp add: descendants_def)
  qed
  have "inv_caps_gen s ?c' ?t'"
    unfolding inv_caps_gen_def
  proof (intro conjI)
    show "∃d'::slot ⇒ nat. ∀c p. ?t' c = Some p ⟶ d' p < d' c"
      by (rule exI[where x=d]) (auto split: if_splits intro: d)
    show "∀c p. ?t' c = Some p ⟶ ?c' c ≠ NullCap ∧ ?c' p ≠ NullCap"
      using c2 closed by (auto split: if_splits)
    show "∀sl'. ?c' sl' ≠ NullCap ⟶ valid_slot s sl'" using inv_capsD(3)[OF inv] by (auto split: if_splits)
    show "∀sl'. cap_valid s (?c' sl')" using inv_capsD(4)[OF inv] by (auto split: if_splits)
    show "∀sl' b sz fr a. ?c' sl' = UntypedCap b sz fr ⟶ a ∈ free_range b sz fr ⟶ ¬ obj_exists s a"
      using inv_capsD(5)[OF inv] by (auto split: if_splits)
    show "∀sl1 sl2 b1 sz1 f1 b2 sz2 f2. sl1 ≠ sl2 ⟶ ?c' sl1 = UntypedCap b1 sz1 f1
        ⟶ ?c' sl2 = UntypedCap b2 sz2 f2 ⟶ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
    proof (intro allI impI)
      fix sl1 sl2 :: slot and b1 sz1 f1 b2 sz2 f2 :: nat
      assume n12: "sl1 ≠ sl2" and h1: "?c' sl1 = UntypedCap b1 sz1 f1" and h2: "?c' sl2 = UntypedCap b2 sz2 f2"
      from h1 have a1: "caps s sl1 = UntypedCap b1 sz1 f1" by (cases "sl1 ∈ ?D") simp_all
      from h2 have a2: "caps s sl2 = UntypedCap b2 sz2 f2" by (cases "sl2 ∈ ?D") simp_all
      show "free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}" by (rule ut_disjD[OF inv n12 a1 a2])
    qed
  qed
  then show ?thesis using s' inv_caps_upd_eq by simp
qed

end

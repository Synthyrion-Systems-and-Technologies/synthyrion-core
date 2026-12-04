(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, PROOF-CSPACE unit 3: what MOVE does to the derivation tree.

   move_exact: the capability lands in the destination, the source is emptied, no other slot changes.
   move_ancestry: moving renames one slot and nothing else: for all slots other than the (previously
   empty) destination, c is below a in the old tree exactly when pi c is below pi a in the new tree,
   where pi renames the source to the destination.  move_descendants: the destination's descendants
   after the move are exactly the renamed old descendants of the source, so a revoke of the moved
   capability removes the same subtree a revoke before the move would have.

   Strength: UNBOUNDED (all states with inv_caps), SPEC-LEVEL. *)
theory Synthyrion_CapMove
  imports Synthyrion_CapPost
begin

definition mv_pi :: "slot ⇒ slot ⇒ slot ⇒ slot" where
  "mv_pi src dst x ≡ (if x = src then dst else x)"

lemma move_state:
  assumes op: "cap_move_op s src dst = Some s'"
  shows "caps s' = (caps s)(dst := caps s src, src := NullCap)"
    and "cdt s' = (λx. if x = src then None
                          else map_option (mv_pi src dst) (if x = dst then cdt s src else cdt s x))"
    and "empty_slot s dst" and "caps s src ≠ NullCap"
  using op unfolding cap_move_op_def mv_pi_def by (auto split: if_splits)

text ‹The capability lands in the destination, the source is emptied, nothing else changes.›
theorem move_exact:
  assumes op: "cap_move_op s src dst = Some s'"
  shows "src ≠ dst ∧ caps s' dst = caps s src ∧ caps s' src = NullCap
         ∧ (∀x. x ≠ src ⟶ x ≠ dst ⟶ caps s' x = caps s x)"
proof -
  note m = move_state[OF op]
  have dn: "caps s dst = NullCap" using m(3) by (simp add: empty_slot_def)
  have ne: "src ≠ dst" using dn m(4) by auto
  show ?thesis using m(1) ne by simp
qed

lemma move_edge_facts:
  assumes I: "inv_caps s" and op: "cap_move_op s src dst = Some s'"
  shows F1: "⋀x0 y0. cdt s x0 = Some y0 ⟹ x0 ≠ dst ∧ y0 ≠ dst"
    and F2: "⋀x0 y0. cdt s x0 = Some y0 ⟹ cdt s' (mv_pi src dst x0) = Some (mv_pi src dst y0)"
    and F3: "⋀x y. cdt s' x = Some y ⟹ ∃x0 y0. cdt s x0 = Some y0 ∧ x = mv_pi src dst x0 ∧ y = mv_pi src dst y0"
proof -
  note m = move_state[OF op]
  have dn: "caps s dst = NullCap" using m(3) by (simp add: empty_slot_def)
  have ne: "src ≠ dst" using dn m(4) by auto
  show F1: "⋀x0 y0. cdt s x0 = Some y0 ⟹ x0 ≠ dst ∧ y0 ≠ dst"
    using slot_ne_of_cdt[OF I] dn by blast
  show "⋀x0 y0. cdt s x0 = Some y0 ⟹ cdt s' (mv_pi src dst x0) = Some (mv_pi src dst y0)"
  proof -
    fix x0 y0 assume h: "cdt s x0 = Some y0"
    from F1[OF h] have x0d: "x0 ≠ dst" by blast
    show "cdt s' (mv_pi src dst x0) = Some (mv_pi src dst y0)"
    proof (cases "x0 = src")
      case True then show ?thesis using m(2) h ne by (simp add: mv_pi_def)
    next
      case False then show ?thesis using m(2) h x0d by (simp add: mv_pi_def)
    qed
  qed
  show "⋀x y. cdt s' x = Some y ⟹ ∃x0 y0. cdt s x0 = Some y0 ∧ x = mv_pi src dst x0 ∧ y = mv_pi src dst y0"
  proof -
    fix x y assume h: "cdt s' x = Some y"
    with m(2) have xs: "x ≠ src" by (auto split: if_splits)
    show "∃x0 y0. cdt s x0 = Some y0 ∧ x = mv_pi src dst x0 ∧ y = mv_pi src dst y0"
    proof (cases "x = dst")
      case True
      with h xs m(2) obtain q where q: "cdt s src = Some q" and y: "y = mv_pi src dst q"
        by (cases "cdt s src") (auto simp: mv_pi_def)
      show ?thesis using q y True ne by (intro exI[of _ src] exI[of _ q]) (simp add: mv_pi_def)
    next
      case False
      with h xs m(2) obtain q where q: "cdt s x = Some q" and y: "y = mv_pi src dst q"
        by (cases "cdt s x") (auto simp: mv_pi_def)
      show ?thesis using q y False xs by (intro exI[of _ x] exI[of _ q]) (simp add: mv_pi_def)
    qed
  qed
qed

lemma mv_pi_inj: "x ≠ dst ⟹ y ≠ dst ⟹ mv_pi src dst x = mv_pi src dst y ⟹ x = y"
  by (auto simp: mv_pi_def split: if_splits)

lemma trancl_ends_not_dst:
  assumes I: "inv_caps s" and "(c, a) ∈ (cdt_rel s)^+" and dn: "caps s dst = NullCap"
  shows "c ≠ dst ∧ a ≠ dst"
proof -
  from assms(2) obtain z where e1: "cdt s c = Some z" by (auto dest: tranclD simp: cdt_rel_def)
  from assms(2) obtain z' where e2: "cdt s z' = Some a" by (auto dest: tranclD2 simp: cdt_rel_def)
  have "caps s c ≠ NullCap" by (rule slot_ne_of_cdt(1)[OF I e1])
  moreover have "caps s a ≠ NullCap" by (rule slot_ne_of_cdt(2)[OF I e2])
  ultimately show ?thesis using dn by auto
qed

text ‹Moving renames the source to the destination in the ancestor relation and changes
  nothing else.›
theorem move_ancestry:
  assumes I: "inv_caps s" and op: "cap_move_op s src dst = Some s'"
  shows "⋀c a. c ≠ dst ⟹ a ≠ dst ⟹
           ((c, a) ∈ (cdt_rel s)^+) = ((mv_pi src dst c, mv_pi src dst a) ∈ (cdt_rel s')^+)"
proof -
  note F = move_edge_facts[OF I op]
  have dn: "caps s dst = NullCap" using move_state(3)[OF op] by (simp add: empty_slot_def)
  have fwd: "⋀c a. (c, a) ∈ (cdt_rel s)^+ ⟹ (mv_pi src dst c, mv_pi src dst a) ∈ (cdt_rel s')^+"
  proof -
    fix c a assume "(c, a) ∈ (cdt_rel s)^+"
    then show "(mv_pi src dst c, mv_pi src dst a) ∈ (cdt_rel s')^+"
    proof (induction rule: trancl_induct)
      case (base y)
      from base have h: "cdt s c = Some y" by (simp add: cdt_rel_def)
      from F(2)[OF h] have "(mv_pi src dst c, mv_pi src dst y) ∈ cdt_rel s'" by (simp add: cdt_rel_def)
      then show ?case by (rule r_into_trancl)
    next
      case (step y z)
      from step.hyps(2) have "cdt s y = Some z" by (simp add: cdt_rel_def)
      from F(2)[OF this] have "(mv_pi src dst y, mv_pi src dst z) ∈ cdt_rel s'" by (simp add: cdt_rel_def)
      with step.IH show ?case by (rule trancl_into_trancl)
    qed
  qed
  have bwd: "⋀x y. (x, y) ∈ (cdt_rel s')^+ ⟹
        ∃c a. (c, a) ∈ (cdt_rel s)^+ ∧ x = mv_pi src dst c ∧ y = mv_pi src dst a"
  proof -
    fix x y assume "(x, y) ∈ (cdt_rel s')^+"
    then show "∃c a. (c, a) ∈ (cdt_rel s)^+ ∧ x = mv_pi src dst c ∧ y = mv_pi src dst a"
    proof (induction rule: trancl_induct)
      case (base y)
      then have "cdt s' x = Some y" by (simp add: cdt_rel_def)
      from F(3)[OF this] obtain x0 y0 where "cdt s x0 = Some y0" "x = mv_pi src dst x0" "y = mv_pi src dst y0" by blast
      then show ?case by (intro exI[of _ x0] exI[of _ y0]) (auto simp: cdt_rel_def)
    next
      case (step y z)
      from step.IH obtain c a0 where ca: "(c, a0) ∈ (cdt_rel s)^+" and xc: "x = mv_pi src dst c"
        and ya: "y = mv_pi src dst a0" by blast
      from step.hyps(2) have "cdt s' y = Some z" by (simp add: cdt_rel_def)
      from F(3)[OF this] obtain y0 z0 where e: "cdt s y0 = Some z0" and yy: "y = mv_pi src dst y0"
        and zz: "z = mv_pi src dst z0" by blast
      from trancl_ends_not_dst[OF I ca dn] have a0d: "a0 ≠ dst" by blast
      from F(1)[OF e] have y0d: "y0 ≠ dst" by blast
      from ya yy have "mv_pi src dst a0 = mv_pi src dst y0" by simp
      then have "a0 = y0" by (rule mv_pi_inj[OF a0d y0d])
      with ca e have "(c, z0) ∈ (cdt_rel s)^+" by (auto simp: cdt_rel_def intro: trancl_into_trancl)
      then show ?case using xc zz by blast
    qed
  qed
  fix c a assume cd: "c ≠ dst" and ad: "a ≠ dst"
  show "((c, a) ∈ (cdt_rel s)^+) = ((mv_pi src dst c, mv_pi src dst a) ∈ (cdt_rel s')^+)"
  proof
    assume "(c, a) ∈ (cdt_rel s)^+" then show "(mv_pi src dst c, mv_pi src dst a) ∈ (cdt_rel s')^+" by (rule fwd)
  next
    assume h: "(mv_pi src dst c, mv_pi src dst a) ∈ (cdt_rel s')^+"
    from bwd[OF h] obtain c0 a0 where t: "(c0, a0) ∈ (cdt_rel s)^+" and e1: "mv_pi src dst c = mv_pi src dst c0"
      and e2: "mv_pi src dst a = mv_pi src dst a0" by blast
    from trancl_ends_not_dst[OF I t dn] have "c0 ≠ dst" "a0 ≠ dst" by blast+
    with cd ad e1 e2 have "c = c0" "a = a0" by (blast dest: mv_pi_inj)+
    with t show "(c, a) ∈ (cdt_rel s)^+" by simp
  qed
qed

text ‹The moved capability keeps exactly its subtree: the destination's descendants after the
  move are the renamed old descendants of the source.›
theorem move_descendants:
  assumes I: "inv_caps s" and op: "cap_move_op s src dst = Some s'"
  shows "descendants s' dst = mv_pi src dst ` descendants s src"
proof -
  have dn: "caps s dst = NullCap" using move_state(3)[OF op] by (simp add: empty_slot_def)
  have pd: "mv_pi src dst src = dst" by (simp add: mv_pi_def)
  show ?thesis
  proof (rule set_eqI)
    fix x
    show "(x ∈ descendants s' dst) = (x ∈ mv_pi src dst ` descendants s src)"
    proof
      assume "x ∈ descendants s' dst"
      then have h: "(x, dst) ∈ (cdt_rel s')^+" by (simp add: descendants_def)
      (* run move_ancestry backwards: every edge of the new tree comes from an old edge *)
      have key: "⋀y z. (y, z) ∈ (cdt_rel s')^+ ⟹ ∃c a. (c, a) ∈ (cdt_rel s)^+ ∧ y = mv_pi src dst c ∧ z = mv_pi src dst a"
      proof -
        fix y z assume "(y, z) ∈ (cdt_rel s')^+"
        then show "∃c a. (c, a) ∈ (cdt_rel s)^+ ∧ y = mv_pi src dst c ∧ z = mv_pi src dst a"
        proof (induction rule: trancl_induct)
          case (base z)
          then have "cdt s' y = Some z" by (simp add: cdt_rel_def)
          from move_edge_facts(3)[OF I op this] obtain x0 y0 where "cdt s x0 = Some y0" "y = mv_pi src dst x0" "z = mv_pi src dst y0" by blast
          then show ?case by (intro exI[of _ x0] exI[of _ y0]) (auto simp: cdt_rel_def)
        next
          case (step w z)
          from step.IH obtain c a0 where ca: "(c, a0) ∈ (cdt_rel s)^+" and xc: "y = mv_pi src dst c"
            and ya: "w = mv_pi src dst a0" by blast
          from step.hyps(2) have "cdt s' w = Some z" by (simp add: cdt_rel_def)
          from move_edge_facts(3)[OF I op this] obtain y0 z0 where e: "cdt s y0 = Some z0" and yy: "w = mv_pi src dst y0"
            and zz: "z = mv_pi src dst z0" by blast
          from trancl_ends_not_dst[OF I ca dn] have a0d: "a0 ≠ dst" by blast
          from move_edge_facts(1)[OF I op e] have y0d: "y0 ≠ dst" by blast
          from ya yy have "mv_pi src dst a0 = mv_pi src dst y0" by simp
      then have "a0 = y0" by (rule mv_pi_inj[OF a0d y0d])
          with ca e have "(c, z0) ∈ (cdt_rel s)^+" by (auto simp: cdt_rel_def intro: trancl_into_trancl)
          then show ?case using xc zz by blast
        qed
      qed
      from key[OF h] obtain c a where t: "(c, a) ∈ (cdt_rel s)^+" and xc: "x = mv_pi src dst c"
        and da: "dst = mv_pi src dst a" by blast
      from trancl_ends_not_dst[OF I t dn] have ad: "a ≠ dst" by blast
      with da have "a = src" by (auto simp: mv_pi_def split: if_splits)
      with t xc show "x ∈ mv_pi src dst ` descendants s src" by (auto simp: descendants_def)
    next
      assume "x ∈ mv_pi src dst ` descendants s src"
      then obtain c where t: "(c, src) ∈ (cdt_rel s)^+" and xc: "x = mv_pi src dst c"
        by (auto simp: descendants_def)
      from trancl_ends_not_dst[OF I t dn] have "c ≠ dst" by blast
      with move_ancestry[OF I op, of c src] t have "(mv_pi src dst c, mv_pi src dst src) ∈ (cdt_rel s')^+"
        using move_exact[OF op] by auto
      then show "x ∈ descendants s' dst" using xc pd by (simp add: descendants_def)
    qed
  qed
qed

end

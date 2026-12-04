(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, PROOF-CSPACE unit 2: what delete and revoke GUARANTEE about the derivation
   tree (the postconditions, not only that the structural invariant survives).

   revoke_complete / revoke_exact / revoke_idempotent: after a revoke, nothing is derived from
   the revoked slot, exactly its descendants are gone, and a second revoke changes nothing.
   delete_ancestry: deleting a slot re-parents its children and PRESERVES the ancestor relation
   between all the other slots (so a later revoke of an ancestor still reaches them: deleting a
   middle capability cannot launder a derived capability out of its ancestor's revoke).

   Strength: UNBOUNDED (all states; the hypotheses are inv_caps and the operation succeeding),
   SPEC-LEVEL (abstract specification, no link to the Rust code). *)
theory Synthyrion_CapPost
  imports Synthyrion_CapMono
begin

section ‹Revoke›

lemma revoke_state:
  assumes op: "cap_revoke_op s sl = Some s'"
  shows "s' = s⦇ caps := (λx. if x ∈ descendants s sl then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl then None else cdt s x) ⦈"
  using op unfolding cap_revoke_op_def by (auto split: if_splits)

text ‹Exactly the descendants are removed; every other slot and tree edge is untouched.›
theorem revoke_exact:
  assumes op: "cap_revoke_op s sl = Some s'"
  shows "(∀x ∈ descendants s sl. caps s' x = NullCap ∧ cdt s' x = None)
       ∧ (∀x. x ∉ descendants s sl ⟶ caps s' x = caps s x ∧ cdt s' x = cdt s x)"
  using revoke_state[OF op] by auto

text ‹After a revoke nothing is derived from the slot any more.›
theorem revoke_complete:
  assumes I: "inv_caps s" and op: "cap_revoke_op s sl = Some s'"
  shows "descendants s' sl = {}"
proof (rule equals0I)
  fix c assume "c ∈ descendants s' sl"
  then have t': "(c, sl) ∈ (cdt_rel s')^+" by (simp add: descendants_def)
  have s': "cdt s' = (λx. if x ∈ descendants s sl then None else cdt s x)"
    using revoke_state[OF op] by simp
  have sub: "cdt_rel s' ⊆ cdt_rel s" by (auto simp: cdt_rel_def s' split: if_splits)
  from t' have t: "(c, sl) ∈ (cdt_rel s)^+" using trancl_mono[OF _ sub] by blast
  from tranclD[OF t'] obtain z where z: "(c, z) ∈ cdt_rel s'" by blast
  then have "c ∉ descendants s sl" by (auto simp: cdt_rel_def s' split: if_splits)
  with t show False by (simp add: descendants_def)
qed

text ‹Revoking twice is the same as revoking once.›
theorem revoke_idempotent:
  assumes I: "inv_caps s" and op: "cap_revoke_op s sl = Some s'" and op2: "cap_revoke_op s' sl = Some s''"
  shows "s'' = s'"
proof -
  have d: "descendants s' sl = {}" by (rule revoke_complete[OF I op])
  from revoke_state[OF op2] d show ?thesis by simp
qed

text ‹The revoked slot itself keeps its capability and its place in the tree.›
theorem revoke_keeps_target:
  assumes I: "inv_caps s" and op: "cap_revoke_op s sl = Some s'"
  shows "caps s' sl = caps s sl ∧ cdt s' sl = cdt s sl"
proof -
  have "(sl, sl) ∉ (cdt_rel s)^+" using cdt_acyclic[OF I] unfolding acyclic_def by blast
  then have "sl ∉ descendants s sl" by (simp add: descendants_def)
  then show ?thesis using revoke_exact[OF op] by blast
qed

section ‹Delete›

lemma delete_state:
  assumes op: "cap_delete_op s sl = Some s'"
  shows "caps s' = (caps s)(sl := NullCap)"
    and "cdt s' = (λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p))"
  using op unfolding cap_delete_op_def by (auto split: if_splits)

text ‹Delete empties exactly the one slot, touches no other capability, and leaves nothing
  that points at the deleted slot.›
theorem delete_exact:
  assumes I: "inv_caps s" and op: "cap_delete_op s sl = Some s'"
  shows "caps s' sl = NullCap ∧ cdt s' sl = None
       ∧ (∀x. x ≠ sl ⟶ caps s' x = caps s x)
       ∧ (∀x. cdt s' x ≠ Some sl)"
proof -
  note d = delete_state[OF op]
  have ok: "∀x. cdt s' x ≠ Some sl"
  proof
    fix x show "cdt s' x ≠ Some sl"
    proof
      assume h: "cdt s' x = Some sl"
      with d(2) have xs: "x ≠ sl" by (auto split: if_splits)
      from h xs d(2) obtain p where hp: "cdt s x = Some p"
        by (auto split: if_splits option.splits)
      show False
      proof (cases "p = sl")
        case True
        with h xs d(2) hp have "cdt s sl = Some sl" by simp
        with cdt_irrefl[OF I] show False by blast
      next
        case False
        with h xs d(2) hp show False by simp
      qed
    qed
  qed
  show ?thesis using d ok by simp
qed

lemma delete_edges:
  assumes I: "inv_caps s" and op: "cap_delete_op s sl = Some s'"
  shows E1: "⋀c y. c ≠ sl ⟹ cdt s c = Some y ⟹ y ≠ sl ⟹ cdt s' c = Some y"
    and E2: "⋀c w. c ≠ sl ⟹ cdt s c = Some sl ⟹ cdt s sl = Some w ⟹ cdt s' c = Some w"
    and E3: "⋀x y. cdt s' x = Some y ⟹ x ≠ sl ∧ ((cdt s x = Some y ∧ y ≠ sl)
                                              ∨ (cdt s x = Some sl ∧ cdt s sl = Some y))"
proof -
  note d = delete_state[OF op]
  show "⋀c y. c ≠ sl ⟹ cdt s c = Some y ⟹ y ≠ sl ⟹ cdt s' c = Some y" using d(2) by simp
  show "⋀c w. c ≠ sl ⟹ cdt s c = Some sl ⟹ cdt s sl = Some w ⟹ cdt s' c = Some w" using d(2) by simp
  show "⋀x y. cdt s' x = Some y ⟹ x ≠ sl ∧ ((cdt s x = Some y ∧ y ≠ sl)
                                              ∨ (cdt s x = Some sl ∧ cdt s sl = Some y))"
  proof -
    fix x y assume h: "cdt s' x = Some y"
    with d(2) have xs: "x ≠ sl" by (auto split: if_splits)
    from h xs d(2) obtain p where hp: "cdt s x = Some p"
      by (auto split: if_splits option.splits)
    show "x ≠ sl ∧ ((cdt s x = Some y ∧ y ≠ sl) ∨ (cdt s x = Some sl ∧ cdt s sl = Some y))"
    proof (cases "p = sl")
      case True
      with h xs d(2) hp have "cdt s sl = Some y" by simp
      with True hp xs show ?thesis by simp
    next
      case False
      with h xs d(2) hp have yp: "y = p" by simp
      with False hp xs show ?thesis by simp
    qed
  qed
qed

text ‹The ancestor relation among the remaining slots is exactly the old one: deleting a middle
  capability re-parents its children, so no derived capability escapes an ancestor's revoke.›
theorem delete_ancestry:
  assumes I: "inv_caps s" and op: "cap_delete_op s sl = Some s'"
  shows "⋀c a. c ≠ sl ⟹ a ≠ sl ⟹ ((c, a) ∈ (cdt_rel s')^+) = ((c, a) ∈ (cdt_rel s)^+)"
proof -
  note E = delete_edges[OF I op]
  have rhs: "⋀c a. (c, a) ∈ (cdt_rel s')^+ ⟹ (c, a) ∈ (cdt_rel s)^+"
  proof -
    fix c a assume "(c, a) ∈ (cdt_rel s')^+"
    then show "(c, a) ∈ (cdt_rel s)^+"
    proof (induction rule: trancl_induct)
      case (base y)
      from base have "cdt s' c = Some y" by (simp add: cdt_rel_def)
      from E(3)[OF this] show ?case
        by (auto simp: cdt_rel_def intro: trancl_into_trancl[OF r_into_trancl])
    next
      case (step y z)
      from step.hyps(2) have "cdt s' y = Some z" by (simp add: cdt_rel_def)
      from E(3)[OF this] have d: "(cdt s y = Some z ∧ z ≠ sl) ∨ (cdt s y = Some sl ∧ cdt s sl = Some z)"
        by blast
      show ?case
      proof (cases "cdt s y = Some z ∧ z ≠ sl")
        case True
        then have e0: "(y, z) ∈ cdt_rel s" by (simp add: cdt_rel_def)
        from step.IH e0 show ?thesis by (rule trancl_into_trancl)
      next
        case False
        with d have B1: "cdt s y = Some sl" and B2: "cdt s sl = Some z" by blast+
        then have e1: "(y, sl) ∈ cdt_rel s" and e2: "(sl, z) ∈ cdt_rel s" by (simp_all add: cdt_rel_def)
        from step.IH e1 have t1: "(c, sl) ∈ (cdt_rel s)^+" by (rule trancl_into_trancl)
        from t1 e2 show "(c, z) ∈ (cdt_rel s)^+" by (rule trancl_into_trancl)
      qed
    qed
  qed
  have lhs: "⋀c a. (c, a) ∈ (cdt_rel s)^+ ⟹ c ≠ sl ⟶
        (a ≠ sl ⟶ (c, a) ∈ (cdt_rel s')^+) ∧ (a = sl ⟶ (∀w. cdt s sl = Some w ⟶ (c, w) ∈ (cdt_rel s')^+))"
  proof -
    fix c a assume "(c, a) ∈ (cdt_rel s)^+"
    then show "c ≠ sl ⟶ (a ≠ sl ⟶ (c, a) ∈ (cdt_rel s')^+)
                      ∧ (a = sl ⟶ (∀w. cdt s sl = Some w ⟶ (c, w) ∈ (cdt_rel s')^+))"
    proof (induction rule: trancl_induct)
      case (base y)
      then have h: "cdt s c = Some y" by (simp add: cdt_rel_def)
      show ?case
      proof (intro impI conjI allI)
        assume cs: "c ≠ sl" and ys: "y ≠ sl"
        from E(1)[OF cs h ys] have "(c, y) ∈ cdt_rel s'" by (simp add: cdt_rel_def)
        then show "(c, y) ∈ (cdt_rel s')^+" by (rule r_into_trancl)
      next
        fix w assume cs: "c ≠ sl" and ys: "y = sl" and w: "cdt s sl = Some w"
        from E(2)[OF cs h[unfolded ys] w] have "(c, w) ∈ cdt_rel s'" by (simp add: cdt_rel_def)
        then show "(c, w) ∈ (cdt_rel s')^+" by (rule r_into_trancl)
      qed
    next
      case (step y z)
      from step.hyps(2) have hz: "cdt s y = Some z" by (simp add: cdt_rel_def)
      show ?case
      proof (intro impI conjI allI)
        assume cs: "c ≠ sl" and zs: "z ≠ sl"
        show "(c, z) ∈ (cdt_rel s')^+"
        proof (cases "y = sl")
          case True
          with hz have "cdt s sl = Some z" by simp
          from step.IH cs True this show ?thesis by blast
        next
          case False
          from step.IH cs False have "(c, y) ∈ (cdt_rel s')^+" by blast
          moreover from E(1)[OF False hz zs] have "(y, z) ∈ cdt_rel s'" by (simp add: cdt_rel_def)
          ultimately show ?thesis by (rule trancl_into_trancl)
        qed
      next
        fix w assume cs: "c ≠ sl" and zs: "z = sl" and w: "cdt s sl = Some w"
        have ys: "y ≠ sl" using hz zs cdt_irrefl[OF I] by blast
        from step.IH cs ys have "(c, y) ∈ (cdt_rel s')^+" by blast
        moreover from E(2)[OF ys hz[unfolded zs] w] have "(y, w) ∈ cdt_rel s'" by (simp add: cdt_rel_def)
        ultimately show "(c, w) ∈ (cdt_rel s')^+" by (rule trancl_into_trancl)
      qed
    qed
  qed
  fix c a assume cs: "c ≠ sl" and as: "a ≠ sl"
  show "((c, a) ∈ (cdt_rel s')^+) = ((c, a) ∈ (cdt_rel s)^+)"
  proof
    assume "(c, a) ∈ (cdt_rel s')^+" then show "(c, a) ∈ (cdt_rel s)^+" by (rule rhs)
  next
    assume "(c, a) ∈ (cdt_rel s)^+" then show "(c, a) ∈ (cdt_rel s')^+" using lhs cs as by blast
  qed
qed

corollary delete_descendants:
  assumes I: "inv_caps s" and op: "cap_delete_op s sl = Some s'" and as: "a ≠ sl"
  shows "descendants s' a = descendants s a - {sl}"
proof -
  have "⋀c. (c ∈ descendants s' a) = (c ∈ descendants s a ∧ c ≠ sl)"
  proof -
    fix c
    show "(c ∈ descendants s' a) = (c ∈ descendants s a ∧ c ≠ sl)"
    proof (cases "c = sl")
      case True
      have "sl ∉ descendants s' a"
      proof
        assume "sl ∈ descendants s' a"
        then have "(sl, a) ∈ (cdt_rel s')^+" by (simp add: descendants_def)
        from tranclD[OF this] obtain z where "(sl, z) ∈ cdt_rel s'" by blast
        then show False using delete_exact[OF I op] by (simp add: cdt_rel_def)
      qed
      then show ?thesis using True by simp
    next
      case False
      then show ?thesis using delete_ancestry[OF I op False as] by (simp add: descendants_def)
    qed
  qed
  then show ?thesis by auto
qed

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, PROOF-CSPACE unit 6: object finalisation and untyped reset.

   The spec of Synthyrion_Retype only creates objects.  This theory adds the other half at spec level:

   finalise_obj s a : the object at address a is removed from every object heap.  Its guard is the
     one seL4 enforces by reference counting: NO capability in any slot names the object, and, for a
     CNode, every slot of it is empty (so no capability is stranded outside an existing CNode).
   reset_untyped s us : an untyped capability whose allocated part holds no existing object and
     whose region is shared with no other untyped capability gets its watermark back to 0, so the
     memory can be handed out again.

   Both preserve inv_caps (and the derivation tree is untouched, so inv_mono holds too).  What is
   NOT proved: that the kernel's actual reference counting establishes the guards (that is the code
   refinement), that finalising also detaches the object from scheduler/IPC queues (those
   invariants, inv_ipc and the policy refinement, are not re-proved here), and that a revoke of an
   untyped capability finalises every child (the guard is a hypothesis, not derived).

   Strength: UNBOUNDED, SPEC-LEVEL. *)
theory Synthyrion_CapFinal
  imports Synthyrion_CapXfer
begin

definition names_obj :: "cap ⇒ oid ⇒ bool" where
  "names_obj c a ≡ (case c of EndpointCap p _ _ ⇒ p = a | NotificationCap p _ _ ⇒ p = a
                     | CNodeCap p ⇒ p = a | ThreadCap p ⇒ p = a | VcpuCap p ⇒ p = a | _ ⇒ False)"

definition finalise_ok :: "kstate ⇒ oid ⇒ bool" where
  "finalise_ok s a ≡ (∀sl. ¬ names_obj (caps s sl) a) ∧ (∀i. caps s (a, i) = NullCap)"

definition finalise_obj :: "kstate ⇒ oid ⇒ kstate option" where
  "finalise_obj s a ≡
     if finalise_ok s a ∧ obj_exists s a then
       Some (s⦇ cnodes := (cnodes s)(a := None), tcbs := (tcbs s)(a := None),
                eps := (eps s)(a := None), ntfns := (ntfns s)(a := None),
                vcpus := (vcpus s)(a := None) ⦈)
     else None"

theorem finalise_obj_inv_caps:
  assumes I: "inv_caps s" and op: "finalise_obj s a = Some s'"
  shows "inv_caps s'"
proof -
  from op have ok: "finalise_ok s a" and s': "s' = s⦇ cnodes := (cnodes s)(a := None), tcbs := (tcbs s)(a := None),
                eps := (eps s)(a := None), ntfns := (ntfns s)(a := None), vcpus := (vcpus s)(a := None) ⦈"
    unfolding finalise_obj_def by (auto split: if_splits)
  from ok have nn: "⋀sl. ¬ names_obj (caps s sl) a" and em: "⋀i. caps s (a, i) = NullCap"
    unfolding finalise_ok_def by blast+
  have cap': "caps s' = caps s" and cdt': "cdt s' = cdt s" by (simp_all add: s')
  have ex: "⋀x. obj_exists s' x ⟹ obj_exists s x" by (auto simp: s' obj_exists_def split: if_splits)
  have vs: "⋀sl. caps s sl ≠ NullCap ⟹ valid_slot s' sl"
  proof -
    fix sl assume nz: "caps s sl ≠ NullCap"
    from inv_capsD(3)[OF I nz] obtain n where n: "cnodes s (fst sl) = Some n" "snd sl < n"
      unfolding valid_slot_def by blast
    have "fst sl ≠ a"
    proof
      assume "fst sl = a"
      then have "sl = (a, snd sl)" by (cases sl) simp
      with em[of "snd sl"] nz show False by simp
    qed
    with n show "valid_slot s' sl" by (auto simp: s' valid_slot_def)
  qed
  have cv: "⋀sl. cap_valid s' (caps s sl)"
  proof -
    fix sl
    have "cap_valid s (caps s sl)" by (rule inv_capsD(4)[OF I])
    moreover have "¬ names_obj (caps s sl) a" by (rule nn)
    ultimately show "cap_valid s' (caps s sl)"
      by (cases "caps s sl") (auto simp: s' names_obj_def)
  qed
  show ?thesis
    unfolding inv_caps_def cap' cdt'
    using inv_capsD(1,2)[OF I] vs cv inv_capsD(5,6)[OF I] ex
    by (intro conjI) (blast+)
qed

theorem finalise_obj_inv_mono:
  assumes "inv_mono s" and "finalise_obj s a = Some s'"
  shows "inv_mono s'"
  using assms unfolding finalise_obj_def inv_mono_def by (auto split: if_splits)

text ‹The finalised object is gone, and nothing else changed.›
theorem finalise_obj_exact:
  assumes "finalise_obj s a = Some s'"
  shows "¬ obj_exists s' a ∧ caps s' = caps s ∧ cdt s' = cdt s
         ∧ (∀x. x ≠ a ⟶ obj_exists s' x = obj_exists s x)"
  using assms unfolding finalise_obj_def obj_exists_def by (auto split: if_splits)

section ‹Untyped reset›

definition reset_ok :: "kstate ⇒ slot ⇒ bool" where
  "reset_ok s us ≡ (case caps s us of
      UntypedCap b sz fr ⇒ (∀a. b ≤ a ∧ a < b + sz ⟶ ¬ obj_exists s a)
        ∧ (∀sl'. sl' ≠ us ⟶ (∀b' sz' fr'. caps s sl' = UntypedCap b' sz' fr' ⟶
              free_range b' sz' fr' ∩ {b ..< b + sz} = {}))
    | _ ⇒ False)"

definition reset_untyped :: "kstate ⇒ slot ⇒ kstate option" where
  "reset_untyped s us ≡
     (case caps s us of
        UntypedCap b sz fr ⇒ if reset_ok s us then Some (s⦇ caps := (caps s)(us := UntypedCap b sz 0) ⦈) else None
      | _ ⇒ None)"

theorem reset_untyped_inv_caps:
  assumes I: "inv_caps s" and op: "reset_untyped s us = Some s'"
  shows "inv_caps s'"
proof -
  from op obtain b sz fr where usc: "caps s us = UntypedCap b sz fr" and ok: "reset_ok s us"
    and s': "s' = s⦇ caps := (caps s)(us := UntypedCap b sz 0) ⦈"
    unfolding reset_untyped_def by (auto split: cap.splits if_splits)
  from ok usc have c: "(∀a. b ≤ a ∧ a < b + sz ⟶ ¬ obj_exists s a)
        ∧ (∀sl'. sl' ≠ us ⟶ (∀b' sz' fr'. caps s sl' = UntypedCap b' sz' fr' ⟶
              free_range b' sz' fr' ∩ {b ..< b + sz} = {}))"
    by (simp add: reset_ok_def)
  have noobj: "⋀a. b ≤ a ⟹ a < b + sz ⟹ ¬ obj_exists s a" using c by blast
  have other: "⋀sl' b' sz' fr'. sl' ≠ us ⟹ caps s sl' = UntypedCap b' sz' fr' ⟹
                  free_range b' sz' fr' ∩ {b ..< b + sz} = {}" using c by blast
  have fle: "fr ≤ sz" using inv_capsD(4)[OF I, of us] usc by simp
  have fr0: "free_range b sz 0 = {b ..< b + sz}" by (simp add: free_range_def)
  have "inv_caps_gen s ((caps s)(us := UntypedCap b sz 0)) (cdt s)"
    unfolding inv_caps_gen_def
  proof (intro conjI)
    show "∃d::slot ⇒ nat. ∀c p. cdt s c = Some p ⟶ d p < d c" by (rule inv_capsD(1)[OF I])
    show "∀c p. cdt s c = Some p ⟶ ((caps s)(us := UntypedCap b sz 0)) c ≠ NullCap
                                 ∧ ((caps s)(us := UntypedCap b sz 0)) p ≠ NullCap"
      using inv_capsD(2)[OF I] by auto
    show "∀sl. ((caps s)(us := UntypedCap b sz 0)) sl ≠ NullCap ⟶ valid_slot s sl"
      using inv_capsD(3)[OF I] usc by auto
    show "∀sl. cap_valid s (((caps s)(us := UntypedCap b sz 0)) sl)"
      using inv_capsD(4)[OF I] by auto
    show "∀sl b' sz' fr' a. ((caps s)(us := UntypedCap b sz 0)) sl = UntypedCap b' sz' fr'
            ⟶ a ∈ free_range b' sz' fr' ⟶ ¬ obj_exists s a"
    proof (intro allI impI)
      fix sl b' sz' fr' a
      assume h: "((caps s)(us := UntypedCap b sz 0)) sl = UntypedCap b' sz' fr'" and a: "a ∈ free_range b' sz' fr'"
      show "¬ obj_exists s a"
      proof (cases "sl = us")
        case True
        with h have "b' = b" "sz' = sz" "fr' = 0" by simp_all
        with a fr0 have "b ≤ a" "a < b + sz" by simp_all
        with noobj show ?thesis by blast
      next
        case False
        with h have "caps s sl = UntypedCap b' sz' fr'" by simp
        with inv_capsD(5)[OF I] a show ?thesis by blast
      qed
    qed
    show "∀sl1 sl2 b1 sz1 f1 b2 sz2 f2. sl1 ≠ sl2 ⟶ ((caps s)(us := UntypedCap b sz 0)) sl1 = UntypedCap b1 sz1 f1
        ⟶ ((caps s)(us := UntypedCap b sz 0)) sl2 = UntypedCap b2 sz2 f2
        ⟶ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
    proof (intro allI impI)
      fix sl1 sl2 b1 sz1 f1 b2 sz2 f2
      assume ne: "sl1 ≠ sl2" and h1: "((caps s)(us := UntypedCap b sz 0)) sl1 = UntypedCap b1 sz1 f1"
        and h2: "((caps s)(us := UntypedCap b sz 0)) sl2 = UntypedCap b2 sz2 f2"
      show "free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
      proof (cases "sl1 = us")
        case True
        with ne have s2: "sl2 ≠ us" by simp
        from h1 True have e1: "b1 = b" "sz1 = sz" "f1 = 0" by simp_all
        from h2 s2 have "caps s sl2 = UntypedCap b2 sz2 f2" by simp
        from other[OF s2 this] e1 fr0 show ?thesis by (simp add: Int_commute)
      next
        case False
        show ?thesis
        proof (cases "sl2 = us")
          case True
          from h2 True have e2: "b2 = b" "sz2 = sz" "f2 = 0" by simp_all
          from h1 False have "caps s sl1 = UntypedCap b1 sz1 f1" by simp
          from other[OF False this] e2 fr0 show ?thesis by (auto simp: Int_commute)
        next
          case sl2n: False
          from h1 False have c1: "caps s sl1 = UntypedCap b1 sz1 f1" by simp
          from h2 sl2n have c2: "caps s sl2 = UntypedCap b2 sz2 f2" by simp
          from ut_disjD[OF I ne c1 c2] show ?thesis .
        qed
      qed
    qed
  qed
  then have g: "inv_caps (s⦇ caps := (caps s)(us := UntypedCap b sz 0), cdt := cdt s ⦈)"
    by (rule iffD2[OF inv_caps_upd_eq])
  have e: "s' = s⦇ caps := (caps s)(us := UntypedCap b sz 0), cdt := cdt s ⦈" by (simp add: s')
  show ?thesis by (subst e) (rule g)
qed

end

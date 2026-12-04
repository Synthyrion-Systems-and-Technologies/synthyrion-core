(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core abstract specification, part 4: untyped memory and retype.
   Objects take one address each (a child untyped of size k takes k addresses); the
   address-space bookkeeping, not object layout, is what the invariant is about.
   NOT YET MODELLED (disclosed): object destruction / finalisation and untyped reset. *)
theory Synthyrion_Retype
  imports Synthyrion_CapOps
begin

datatype otype = TcbObj | EpObj | NtfnObj | CNodeObj nat | VcpuObj | UntypedObj nat

fun otype_size :: "otype ⇒ nat" where
  "otype_size (UntypedObj k) = k"
| "otype_size _ = 1"

fun otype_wf :: "otype ⇒ bool" where
  "otype_wf (UntypedObj k) = (0 < k)"
| "otype_wf (CNodeObj n) = (0 < n)"
| "otype_wf _ = True"

fun is_untyped_ty :: "otype ⇒ bool" where
  "is_untyped_ty (UntypedObj _) = True"
| "is_untyped_ty _ = False"

definition default_tcb :: tcb where
  "default_tcb ≡ ⦇ tcb_state = Inactive, tcb_class = StrideClass, tcb_prio = 0, tcb_mcp = 0,
                   tcb_pass = 0, tcb_dom = 0, tcb_croot = None, tcb_fault = None,
                   tcb_msg = 0, tcb_badge = 0 ⦈"

definition new_obj :: "kstate ⇒ oid ⇒ otype ⇒ kstate" where
  "new_obj s a ty ≡ (case ty of
      TcbObj ⇒ s⦇ tcbs := (tcbs s)(a ↦ default_tcb⦇ tcb_dom := cur_dom s ⦈) ⦈
    | EpObj ⇒ s⦇ eps := (eps s)(a ↦ IdleEP) ⦈
    | NtfnObj ⇒ s⦇ ntfns := (ntfns s)(a ↦ IdleNtfn) ⦈
    | CNodeObj n ⇒ s⦇ cnodes := (cnodes s)(a ↦ n) ⦈
    | VcpuObj ⇒ s⦇ vcpus := (vcpus s)(a ↦ ⦇ vcpu_tcb = None ⦈) ⦈
    | UntypedObj _ ⇒ s)"

definition new_cap :: "oid ⇒ otype ⇒ cap" where
  "new_cap a ty ≡ (case ty of
      TcbObj ⇒ ThreadCap a
    | EpObj ⇒ EndpointCap a 0 {Read, Write, Grant}
    | NtfnObj ⇒ NotificationCap a 0 {Read, Write}
    | CNodeObj _ ⇒ CNodeCap a
    | VcpuObj ⇒ VcpuCap a
    | UntypedObj k ⇒ UntypedCap a k 0)"

definition retype_op :: "kstate ⇒ slot ⇒ slot ⇒ otype ⇒ kstate option" where
  "retype_op s us dst ty ≡
     (case caps s us of
        UntypedCap b sz fr ⇒
          if otype_wf ty ∧ empty_slot s dst ∧ fr + otype_size ty ≤ sz then
            Some ((new_obj s (b + fr) ty)⦇
                    caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈)
          else None
      | _ ⇒ None)"

section ‹Facts about object creation›

lemma new_obj_caps [simp]: "caps (new_obj s a ty) = caps s"
  by (cases ty) (simp_all add: new_obj_def)
lemma new_obj_cdt [simp]: "cdt (new_obj s a ty) = cdt s"
  by (cases ty) (simp_all add: new_obj_def)

lemma new_obj_valid_slot: "valid_slot s sl ⟹ cnodes s a = None ⟹ valid_slot (new_obj s a ty) sl"
  by (cases ty) (auto simp: new_obj_def valid_slot_def split: if_splits)

lemma new_obj_cap_valid: "cap_valid s c ⟹ cap_valid (new_obj s a ty) c"
  by (cases ty; cases c) (auto simp: new_obj_def)

lemma new_obj_exists:
  "obj_exists (new_obj s a ty) x ⟹ obj_exists s x ∨ (x = a ∧ ¬ is_untyped_ty ty)"
  by (cases ty) (auto simp: new_obj_def obj_exists_def split: if_splits)

lemma new_obj_exists_untyped: "is_untyped_ty ty ⟹ new_obj s a ty = s"
  by (cases ty) (simp_all add: new_obj_def)

lemma new_cap_valid:
  "¬ is_untyped_ty ty ⟹ cap_valid (new_obj s a ty) (new_cap a ty)"
  by (cases ty) (simp_all add: new_obj_def new_cap_def)

lemma new_cap_not_null: "new_cap a ty ≠ NullCap"
  by (cases ty) (simp_all add: new_cap_def)

lemma free_range_sub:
  "fr + n ≤ sz ⟹ free_range b sz (fr + n) ⊆ free_range b sz fr"
  by (auto simp: free_range_def)
lemma free_range_child:
  "fr + n ≤ sz ⟹ free_range (b + fr) n 0 ⊆ free_range b sz fr"
  by (auto simp: free_range_def)
lemma free_range_split:
  "free_range b sz (fr + n) ∩ free_range (b + fr) n 0 = {}"
  by (auto simp: free_range_def)

section ‹Retype preserves the capability invariant›

lemma retype_op_inv:
  assumes inv: "inv_caps s" and op: "retype_op s us dst ty = Some s'"
  shows "inv_caps s'"
proof -
  from op obtain b sz fr where
    usc: "caps s us = UntypedCap b sz fr" and wf: "otype_wf ty" and emp: "empty_slot s dst"
    and fit: "fr + otype_size ty ≤ sz"
    and s': "s' = (new_obj s (b + fr) ty)⦇
                    caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈"
    unfolding retype_op_def by (auto split: cap.splits if_splits)
  define a where "a = b + fr"
  define n where "n = otype_size ty"
  define s0 where "s0 = new_obj s a ty"
  define nc where "nc = new_cap a ty"
  have s'_def: "s' = s0⦇ caps := (caps s)(us := UntypedCap b sz (fr + n), dst := nc), cdt := (cdt s)(dst ↦ us) ⦈"
    using s' by (simp add: a_def n_def s0_def nc_def)
  have npos: "0 < n" using wf by (cases ty) (simp_all add: n_def)
  have fit': "fr + n ≤ sz" using fit by (simp add: n_def)
  have dst_null: "caps s dst = NullCap" and dst_valid: "valid_slot s dst"
    using emp by (simp_all add: empty_slot_def)
  have ne: "us ≠ dst" using usc dst_null by auto
  have a_free: "a ∈ free_range b sz fr" using npos fit' by (simp add: a_def free_range_def)
  have a_fresh: "¬ obj_exists s a" using inv_capsD(5)[OF inv usc a_free] .
  have s0caps: "caps s0 = caps s" and s0cdt: "cdt s0 = cdt s" by (simp_all add: s0_def)
  have s0_ex: "⋀x. obj_exists s0 x ⟹ obj_exists s x ∨ (x = a ∧ ¬ is_untyped_ty ty)"
    unfolding s0_def by (rule new_obj_exists)
  have s0_unt: "is_untyped_ty ty ⟹ s0 = s" unfolding s0_def by (rule new_obj_exists_untyped)
  obtain d :: "slot ⇒ nat" where d: "⋀c p. cdt s c = Some p ⟹ d p < d c"
    using inv_capsD(1)[OF inv] by blast
  have c2: "⋀c p. cdt s c = Some p ⟹ caps s c ≠ NullCap ∧ caps s p ≠ NullCap"
    using inv_capsD(2)[OF inv] .
  let ?c' = "(caps s)(us := UntypedCap b sz (fr + n), dst := nc)"
  let ?t' = "(cdt s)(dst ↦ us)"
  have cu: "⋀sl b' sz' fr'. ?c' sl = UntypedCap b' sz' fr' ⟹
      (sl = us ∧ b' = b ∧ sz' = sz ∧ fr' = fr + n)
    ∨ (sl = dst ∧ nc = UntypedCap b' sz' fr')
    ∨ (sl ≠ us ∧ sl ≠ dst ∧ caps s sl = UntypedCap b' sz' fr')"
    using ne by (auto simp: fun_upd_def split: if_splits)
  have nc_valid: "cap_valid s0 nc"
  proof (cases "is_untyped_ty ty")
    case True then show ?thesis by (cases ty) (simp_all add: nc_def new_cap_def)
  next
    case False then show ?thesis unfolding nc_def s0_def by (rule new_cap_valid)
  qed
  have nc_unt: "⋀b' sz' fr'. nc = UntypedCap b' sz' fr' ⟹ is_untyped_ty ty ∧ b' = a ∧ sz' = n ∧ fr' = 0"
    by (cases ty) (simp_all add: nc_def new_cap_def n_def)
  have "inv_caps_gen s0 ?c' ?t'"
    unfolding inv_caps_gen_def
  proof (intro conjI)
    show "∃d'::slot ⇒ nat. ∀c p. ?t' c = Some p ⟶ d' p < d' c"
    proof (rule exI[where x="d(dst := d us + 1)"], intro allI impI)
      fix x q assume h: "?t' x = Some q"
      show "(d(dst := d us + 1)) q < (d(dst := d us + 1)) x"
      proof (cases "x = dst")
        case True with h ne show ?thesis by simp
      next
        case False
        with h have hx: "cdt s x = Some q" by simp
        from c2[OF hx] dst_null have "q ≠ dst" by blast
        with False d[OF hx] show ?thesis by simp
      qed
    qed
    show "∀c p. ?t' c = Some p ⟶ ?c' c ≠ NullCap ∧ ?c' p ≠ NullCap"
    proof (intro allI impI)
      fix x q assume h: "?t' x = Some q"
      show "?c' x ≠ NullCap ∧ ?c' q ≠ NullCap"
      proof (cases "x = dst")
        case True
        with h have "q = us" by simp
        with True ne new_cap_not_null show ?thesis by (simp add: nc_def)
      next
        case False
        with h have hx: "cdt s x = Some q" by simp
        from c2[OF hx] dst_null have qd: "q ≠ dst" by blast
        show ?thesis using False qd c2[OF hx] by (cases "x = us"; cases "q = us") simp_all
      qed
    qed
    show "∀sl. ?c' sl ≠ NullCap ⟶ valid_slot s0 sl"
    proof (intro allI impI)
      fix sl assume h: "?c' sl ≠ NullCap"
      have "valid_slot s sl"
      proof (cases "sl = dst")
        case True then show ?thesis using dst_valid by simp
      next
        case False
        then show ?thesis
        proof (cases "sl = us")
          case True
          then show ?thesis using inv_capsD(3)[OF inv, of us] usc by simp
        next
          case False' : False
          with False h show ?thesis using inv_capsD(3)[OF inv, of sl] by simp
        qed
      qed
      then show "valid_slot s0 sl" unfolding s0_def by (rule new_obj_valid_slot) (use a_fresh in ‹simp add: obj_exists_def›)
    qed
    show "∀sl. cap_valid s0 (?c' sl)"
    proof
      fix sl
      show "cap_valid s0 (?c' sl)"
      proof (cases "sl = dst")
        case True then show ?thesis using nc_valid by simp
      next
        case False
        show ?thesis
        proof (cases "sl = us")
          case True then show ?thesis using fit' ne by simp
        next
          case F2: False
          have "cap_valid s (caps s sl)" using inv_capsD(4)[OF inv] .
          then have "cap_valid s0 (caps s sl)" unfolding s0_def by (rule new_obj_cap_valid)
          then show ?thesis using False F2 by simp
        qed
      qed
    qed
    show "∀sl b' sz' fr' x. ?c' sl = UntypedCap b' sz' fr' ⟶ x ∈ free_range b' sz' fr' ⟶ ¬ obj_exists s0 x"
    proof (intro allI impI)
      fix sl b' sz' fr' x
      assume h: "?c' sl = UntypedCap b' sz' fr'" and xin: "x ∈ free_range b' sz' fr'"
      show "¬ obj_exists s0 x"
      proof
        assume ex: "obj_exists s0 x"
        from cu[OF h] show False
        proof (elim disjE conjE)
          assume "sl = us" "b' = b" "sz' = sz" "fr' = fr + n"
          then have xr: "x ∈ free_range b sz (fr + n)" using xin by simp
          from s0_ex[OF ex] show False
          proof
            assume "obj_exists s x"
            moreover from xr free_range_sub[OF fit'] have "x ∈ free_range b sz fr" by blast
            ultimately show False using inv_capsD(5)[OF inv usc] by blast
          next
            assume "x = a ∧ ¬ is_untyped_ty ty"
            with xr npos show False by (auto simp: free_range_def a_def)
          qed
        next
          assume "sl = dst" "nc = UntypedCap b' sz' fr'"
          from nc_unt[OF this(2)] have u: "is_untyped_ty ty" "b' = a" "sz' = n" "fr' = 0" by simp_all
          with xin have xr: "x ∈ free_range (b + fr) n 0" by (simp add: a_def)
          have "x ∈ free_range b sz fr" using xr free_range_child[OF fit'] by blast
          moreover from ex s0_unt[OF u(1)] have "obj_exists s x" by simp
          ultimately show False using inv_capsD(5)[OF inv usc] by blast
        next
          assume "sl ≠ us" "sl ≠ dst" "caps s sl = UntypedCap b' sz' fr'"
          then have dj: "free_range b' sz' fr' ∩ free_range b sz fr = {}"
            using ut_disjD[OF inv _ _ usc] by blast
          from s0_ex[OF ex] show False
          proof
            assume "obj_exists s x"
            then show False using inv_capsD(5)[OF inv ‹caps s sl = UntypedCap b' sz' fr'› xin] by blast
          next
            assume "x = a ∧ ¬ is_untyped_ty ty"
            with xin a_free dj show False by blast
          qed
        qed
      qed
    qed
    show "∀sl1 sl2 b1 sz1 f1 b2 sz2 f2. sl1 ≠ sl2 ⟶ ?c' sl1 = UntypedCap b1 sz1 f1
        ⟶ ?c' sl2 = UntypedCap b2 sz2 f2 ⟶ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
    proof (intro allI impI)
      fix sl1 sl2 :: slot and b1 sz1 f1 b2 sz2 f2 :: nat
      assume n12: "sl1 ≠ sl2" and h1: "?c' sl1 = UntypedCap b1 sz1 f1" and h2: "?c' sl2 = UntypedCap b2 sz2 f2"
      have Fus: "free_range b sz (fr + n) ⊆ free_range b sz fr" by (rule free_range_sub[OF fit'])
      have Fdst: "free_range (b + fr) n 0 ⊆ free_range b sz fr" by (rule free_range_child[OF fit'])
      have Fsplit: "free_range b sz (fr + n) ∩ free_range (b + fr) n 0 = {}" by (rule free_range_split)
      (* each of the three kinds of slot, compared to the old range of us *)
      have other: "⋀sl b' sz' fr'. sl ≠ us ⟹ sl ≠ dst ⟹ caps s sl = UntypedCap b' sz' fr'
                    ⟹ free_range b' sz' fr' ∩ free_range b sz fr = {}"
        using ut_disjD[OF inv _ _ usc] by blast
      from cu[OF h1] cu[OF h2] show "free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
      proof (elim disjE conjE)
        assume "sl1 = us" "sl2 = us" then show ?thesis using n12 by simp
      next
        assume A: "sl1 = us" "b1 = b" "sz1 = sz" "f1 = fr + n" and B: "sl2 = dst" "nc = UntypedCap b2 sz2 f2"
        from nc_unt[OF B(2)] have "b2 = a" "sz2 = n" "f2 = 0" by simp_all
        then show ?thesis using A Fsplit by (simp add: a_def)
      next
        assume A: "sl1 = us" "b1 = b" "sz1 = sz" "f1 = fr + n" and B: "sl2 ≠ us" "sl2 ≠ dst" "caps s sl2 = UntypedCap b2 sz2 f2"
        from other[OF B] A Fus show ?thesis by blast
      next
        assume A: "sl1 = dst" "nc = UntypedCap b1 sz1 f1" and B: "sl2 = us" "b2 = b" "sz2 = sz" "f2 = fr + n"
        from nc_unt[OF A(2)] have "b1 = a" "sz1 = n" "f1 = 0" by simp_all
        then show ?thesis using B Fsplit by (auto simp: a_def)
      next
        assume A: "sl1 = dst" "nc = UntypedCap b1 sz1 f1" and B: "sl2 = dst" "nc = UntypedCap b2 sz2 f2"
        with n12 show ?thesis by simp
      next
        assume A: "sl1 = dst" "nc = UntypedCap b1 sz1 f1" and B: "sl2 ≠ us" "sl2 ≠ dst" "caps s sl2 = UntypedCap b2 sz2 f2"
        from nc_unt[OF A(2)] have "b1 = a" "sz1 = n" "f1 = 0" by simp_all
        with other[OF B] Fdst show ?thesis by (auto simp: a_def)
      next
        assume A: "sl1 ≠ us" "sl1 ≠ dst" "caps s sl1 = UntypedCap b1 sz1 f1" and B: "sl2 = us" "b2 = b" "sz2 = sz" "f2 = fr + n"
        from other[OF A] B Fus show ?thesis by blast
      next
        assume A: "sl1 ≠ us" "sl1 ≠ dst" "caps s sl1 = UntypedCap b1 sz1 f1" and B: "sl2 = dst" "nc = UntypedCap b2 sz2 f2"
        from nc_unt[OF B(2)] have "b2 = a" "sz2 = n" "f2 = 0" by simp_all
        with other[OF A] Fdst show ?thesis by (auto simp: a_def)
      next
        assume A: "sl1 ≠ us" "sl1 ≠ dst" "caps s sl1 = UntypedCap b1 sz1 f1"
           and B: "sl2 ≠ us" "sl2 ≠ dst" "caps s sl2 = UntypedCap b2 sz2 f2"
        from ut_disjD[OF inv n12 A(3) B(3)] show ?thesis .
      qed
    qed
  qed
  then show ?thesis using s'_def inv_caps_upd_eq by simp
qed

end

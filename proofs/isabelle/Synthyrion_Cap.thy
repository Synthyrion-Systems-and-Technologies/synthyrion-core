(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core abstract specification, part 2: CNode slots, the capability
   derivation tree (CAPS-SEL4-MODEL-1), and the capability operations.
   Operations are partial functions: None = the invocation is rejected, no state change. *)
theory Synthyrion_Cap
  imports Synthyrion_State
begin

section ‹Capability validity and the structural invariant›

fun cap_valid :: "kstate ⇒ cap ⇒ bool" where
  "cap_valid s (EndpointCap p _ _) = (eps s p ≠ None)"
| "cap_valid s (NotificationCap p _ _) = (ntfns s p ≠ None)"
| "cap_valid s (CNodeCap p) = (cnodes s p ≠ None)"
| "cap_valid s (ThreadCap p) = (tcbs s p ≠ None)"
| "cap_valid s (VcpuCap p) = (vcpus s p ≠ None)"
| "cap_valid s (UntypedCap b sz fr) = (fr ≤ sz)"
| "cap_valid s NullCap = True"
| "cap_valid s (IrqHandlerCap _) = True"
| "cap_valid s IrqControlCap = True"
| "cap_valid s DomainCap = True"

definition free_range :: "oid ⇒ nat ⇒ nat ⇒ nat set" where
  "free_range b sz fr ≡ {b + fr ..< b + sz}"

text ‹The capability invariant, one conjunct per property:
  (1) the derivation tree is acyclic (witnessed by a rank function);
  (2) tree edges join non-empty slots;
  (3) non-empty slots lie inside existing CNodes;
  (4) every capability names an existing object (untyped: watermark within size);
  (5) the free range of an untyped capability contains no existing object;
  (6) free ranges of distinct untyped capabilities are disjoint.›
definition inv_caps :: "kstate ⇒ bool" where
  "inv_caps s ≡
     (∃d::slot ⇒ nat. ∀c p. cdt s c = Some p ⟶ d p < d c)
   ∧ (∀c p. cdt s c = Some p ⟶ caps s c ≠ NullCap ∧ caps s p ≠ NullCap)
   ∧ (∀sl. caps s sl ≠ NullCap ⟶ valid_slot s sl)
   ∧ (∀sl. cap_valid s (caps s sl))
   ∧ (∀sl b sz fr a. caps s sl = UntypedCap b sz fr ⟶ a ∈ free_range b sz fr ⟶ ¬ obj_exists s a)
   ∧ (∀sl1 sl2 b1 sz1 f1 b2 sz2 f2. sl1 ≠ sl2 ⟶ caps s sl1 = UntypedCap b1 sz1 f1
        ⟶ caps s sl2 = UntypedCap b2 sz2 f2
        ⟶ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {})"

lemma inv_capsD:
  assumes "inv_caps s"
  shows "∃d::slot ⇒ nat. ∀c p. cdt s c = Some p ⟶ d p < d c"
    and "⋀c p. cdt s c = Some p ⟹ caps s c ≠ NullCap ∧ caps s p ≠ NullCap"
    and "⋀sl. caps s sl ≠ NullCap ⟹ valid_slot s sl"
    and "⋀sl. cap_valid s (caps s sl)"
    and "⋀sl b sz fr a. caps s sl = UntypedCap b sz fr ⟹ a ∈ free_range b sz fr ⟹ ¬ obj_exists s a"
    and "⋀sl1 sl2 b1 sz1 f1 b2 sz2 f2. sl1 ≠ sl2 ⟹ caps s sl1 = UntypedCap b1 sz1 f1
        ⟹ caps s sl2 = UntypedCap b2 sz2 f2 ⟹ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
  using assms unfolding inv_caps_def by blast+

lemma ut_disjD:
  "⟦inv_caps s; sl1 ≠ sl2; caps s sl1 = UntypedCap b1 sz1 f1; caps s sl2 = UntypedCap b2 sz2 f2⟧
   ⟹ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
  unfolding inv_caps_def by blast

lemma cdt_acyclic:
  assumes "inv_caps s"
  shows "acyclic (cdt_rel s)"
proof -
  from inv_capsD(1)[OF assms] obtain d :: "slot ⇒ nat" where d: "∀c p. cdt s c = Some p ⟶ d p < d c" by blast
  have dd: "⋀c p. cdt s c = Some p ⟹ d p < d c" using d by blast
  have "⋀x y. (x, y) ∈ (cdt_rel s)^+ ⟹ d y < d x"
  proof -
    fix x y assume "(x, y) ∈ (cdt_rel s)^+"
    then show "d y < d x"
    proof (induct rule: trancl_induct)
      case (base y)
      then show ?case using dd by (simp add: cdt_rel_def)
    next
      case (step y z)
      then show ?case using dd[of y z] less_trans by (auto simp: cdt_rel_def)
    qed
  qed
  then show ?thesis unfolding acyclic_def by blast
qed

section ‹Deriving capabilities (copy and mint)›

text ‹A derived capability never carries more authority than its source: rights only
  shrink; a badge can only be set on an unbadged capability; untyped capabilities are
  never derived (so the free range of an untyped capability is held in exactly one place).›
definition derive_cap :: "cap ⇒ right set ⇒ badge option ⇒ cap option" where
  "derive_cap c rs b ≡ (case c of
      EndpointCap p bd r ⇒
        if rs ⊆ r ∧ (b = None ∨ bd = 0) then Some (EndpointCap p (case b of None ⇒ bd | Some x ⇒ x) rs) else None
    | NotificationCap p bd r ⇒
        if rs ⊆ r ∧ (b = None ∨ bd = 0) then Some (NotificationCap p (case b of None ⇒ bd | Some x ⇒ x) rs) else None
    | UntypedCap _ _ _ ⇒ None
    | NullCap ⇒ None
    | _ ⇒ if b = None then Some c else None)"

lemma derive_cap_valid:
  "derive_cap c rs b = Some c' ⟹ cap_valid s c ⟹ cap_valid s c'"
  unfolding derive_cap_def
  by (cases c) (auto split: if_splits)

lemma derive_cap_not_null:
  "derive_cap c rs b = Some c' ⟹ c' ≠ NullCap"
  unfolding derive_cap_def by (cases c) (auto split: if_splits)

lemma derive_cap_not_untyped:
  "derive_cap c rs b = Some c' ⟹ ∀x y z. c' ≠ UntypedCap x y z"
  unfolding derive_cap_def by (cases c) (auto split: if_splits)

lemma derive_cap_src_not_null:
  "derive_cap c rs b = Some c' ⟹ c ≠ NullCap"
  unfolding derive_cap_def by auto

section ‹Operations›

definition cap_derive_op :: "kstate ⇒ slot ⇒ slot ⇒ right set ⇒ badge option ⇒ kstate option" where
  "cap_derive_op s src dst rs b ≡
     if valid_slot s src ∧ empty_slot s dst then
       (case derive_cap (caps s src) rs b of
          None ⇒ None
        | Some c ⇒ Some (s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst := Some src) ⦈))
     else None"

definition cap_move_op :: "kstate ⇒ slot ⇒ slot ⇒ kstate option" where
  "cap_move_op s src dst ≡
     if valid_slot s src ∧ empty_slot s dst ∧ caps s src ≠ NullCap then
       Some (s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x)) ⦈)
     else None"

definition cap_delete_op :: "kstate ⇒ slot ⇒ kstate option" where
  "cap_delete_op s sl ≡
     if valid_slot s sl ∧ caps s sl ≠ NullCap then
       Some (s⦇ caps := (caps s)(sl := NullCap),
                cdt := (λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p)) ⦈)
     else None"

definition cap_revoke_op :: "kstate ⇒ slot ⇒ kstate option" where
  "cap_revoke_op s sl ≡
     if valid_slot s sl then
       Some (s⦇ caps := (λx. if x ∈ descendants s sl then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl then None else cdt s x) ⦈)
     else None"

section ‹Invariant preservation›

lemma obj_exists_caps_upd [simp]: "obj_exists (s⦇ caps := f ⦈) = obj_exists s"
  by (rule ext) (simp add: obj_exists_def)
lemma obj_exists_cdt_upd [simp]: "obj_exists (s⦇ cdt := f ⦈) = obj_exists s"
  by (rule ext) (simp add: obj_exists_def)
lemma valid_slot_caps_upd [simp]: "valid_slot (s⦇ caps := f ⦈) = valid_slot s"
  by (rule ext) (simp add: valid_slot_def)
lemma valid_slot_cdt_upd [simp]: "valid_slot (s⦇ cdt := f ⦈) = valid_slot s"
  by (rule ext) (simp add: valid_slot_def)
lemma cap_valid_caps_upd [simp]: "cap_valid (s⦇ caps := f ⦈) c = cap_valid s c"
  by (cases c) simp_all
lemma cap_valid_cdt_upd [simp]: "cap_valid (s⦇ cdt := f ⦈) c = cap_valid s c"
  by (cases c) simp_all

lemma cap_derive_op_inv:
  assumes inv: "inv_caps s" and op: "cap_derive_op s src dst rs b = Some s'"
  shows "inv_caps s'"
proof -
  from op obtain c where
    guard: "valid_slot s src" "empty_slot s dst" and dc: "derive_cap (caps s src) rs b = Some c"
    and s': "s' = s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst := Some src) ⦈"
    unfolding cap_derive_op_def by (auto split: if_splits option.splits)
  have dst_null: "caps s dst = NullCap" and dst_valid: "valid_slot s dst"
    using guard(2) by (simp_all add: empty_slot_def)
  have src_nn: "caps s src ≠ NullCap" using derive_cap_src_not_null[OF dc] .
  have ne: "src ≠ dst" using src_nn dst_null by auto
  have cn: "c ≠ NullCap" using derive_cap_not_null[OF dc] .
  have cv: "cap_valid s c" using derive_cap_valid[OF dc inv_capsD(4)[OF inv, of src]] .
  have cnu: "⋀x y z. c ≠ UntypedCap x y z" using derive_cap_not_untyped[OF dc] by blast
  obtain d :: "slot ⇒ nat" where d: "∀c p. cdt s c = Some p ⟶ d p < d c" using inv_capsD(1)[OF inv] by blast
  show ?thesis
    unfolding inv_caps_def s'
    apply (intro conjI)
    subgoal
      apply (rule exI[where x="d(dst := d src + 1)"])
      using d ne inv_capsD(2)[OF inv] dst_null by (auto simp: fun_upd_def)
    subgoal using inv_capsD(2)[OF inv] src_nn cn dst_null by (auto simp: fun_upd_def)
    subgoal using inv_capsD(3)[OF inv] dst_valid by (auto simp: fun_upd_def)
    subgoal using inv_capsD(4)[OF inv] cv by (auto simp: fun_upd_def)
    subgoal using inv_capsD(5)[OF inv] cnu by (auto simp: fun_upd_def)
    subgoal
    proof (intro allI impI)
      fix sl1 sl2 :: slot and b1 sz1 f1 b2 sz2 f2 :: nat
      assume ne12: "sl1 ≠ sl2"
        and h1': "caps (s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst ↦ src) ⦈) sl1 = UntypedCap b1 sz1 f1"
        and h2': "caps (s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst ↦ src) ⦈) sl2 = UntypedCap b2 sz2 f2"
      from h1' have h1: "((caps s)(dst := c)) sl1 = UntypedCap b1 sz1 f1" by simp
      from h2' have h2: "((caps s)(dst := c)) sl2 = UntypedCap b2 sz2 f2" by simp
      from h1 cnu have n1: "sl1 ≠ dst" by (cases "sl1 = dst") auto
      from h2 cnu have n2: "sl2 ≠ dst" by (cases "sl2 = dst") auto
      from h1 n1 have a1: "caps s sl1 = UntypedCap b1 sz1 f1" by simp
      from h2 n2 have a2: "caps s sl2 = UntypedCap b2 sz2 f2" by simp
      show "free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
        by (rule ut_disjD[OF inv ne12 a1 a2])
    qed
    done
qed

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, PROOF-CSPACE unit 7: the finalise guard DERIVED from the spec's reference count.

   Synthyrion_CapFinal assumed the guard of `finalise_obj` (no capability names the object; for a CNode,
   all its slots empty).  The spec has a reference count for capabilities: the set of slots whose
   capability names the object (`cap_refs`).  This theory shows:

   * the first half of the guard IS "cap_refs s a = {}" (definition-level equivalence);
   * for a non-CNode object, deleting the LAST capability that names it makes the guard hold
     (`delete_last_ref_ready`): finalisation is enabled exactly when the count reaches 0;
   * for a CNode, `clear_cnode` (delete every slot, as the kernel does before finalising a CNode) leaves
     all its slots empty, preserves inv_caps, and removes capabilities only, so the count of every
     object never grows (`clear_cnode_refs_mono`); with no capability naming the CNode, finalise then
     succeeds (`clear_then_finalise`).

   What the spec CANNOT derive (state exactly): references that are not capabilities (a thread
   queued on an endpoint, an IRQ bound to a notification, a VCPU bound to a thread, a thread's root
   CNode, the current thread) are not counted by `cap_refs`; the kernel fact finalise needs is that
   those are unbound before the object is destroyed.  And the untyped-reset guard (no live object in
   the region, no other untyped capability sharing it) needs the provenance fact "every object and
   every untyped capability inside an untyped capability's region came from it by retype, so its
   capability is a derivation-tree descendant"; the spec records no object-to-untyped provenance, so
   that guard stays a hypothesis of `reset_untyped`.

   Strength: UNBOUNDED, SPEC-LEVEL. *)
theory Synthyrion_CapFinal2
  imports Synthyrion_CapFinal
begin

definition cap_refs :: "kstate ⇒ oid ⇒ slot set" where
  "cap_refs s a ≡ {sl. names_obj (caps s sl) a}"

lemma finalise_ok_refs: "finalise_ok s a = (cap_refs s a = {} ∧ (∀i. caps s (a, i) = NullCap))"
  unfolding finalise_ok_def cap_refs_def by blast

lemma names_obj_null [simp]: "¬ names_obj NullCap a"
  by (simp add: names_obj_def)

section ‹Deleting the last reference enables finalisation (non-CNode objects)›

theorem delete_last_ref_ready:
  assumes I: "inv_caps s" and nc: "cnodes s a = None"
    and last: "cap_refs s a = {sl}" and op: "cap_delete_op s sl = Some s'"
  shows "finalise_ok s' a"
proof -
  note d = delete_state[OF op]
  have refs: "cap_refs s' a = {}"
  proof (rule equals0I)
    fix x assume x: "x ∈ cap_refs s' a"
    then have n: "names_obj (caps s' x) a" by (simp add: cap_refs_def)
    show False
    proof (cases "x = sl")
      case True then show ?thesis using n d(1) by simp
    next
      case False
      with n d(1) have "x ∈ cap_refs s a" by (simp add: cap_refs_def)
      with last False show ?thesis by simp
    qed
  qed
  have emp: "⋀i. caps s' (a, i) = NullCap"
  proof -
    fix i
    show "caps s' (a, i) = NullCap"
    proof (cases "(a, i) = sl")
      case True then show ?thesis using d(1) by simp
    next
      case False
      have "caps s (a, i) = NullCap"
      proof (rule ccontr)
        assume "caps s (a, i) ≠ NullCap"
        from inv_capsD(3)[OF I this] nc show False by (simp add: valid_slot_def)
      qed
      with False d(1) show ?thesis by simp
    qed
  qed
  show ?thesis using refs emp by (simp add: finalise_ok_refs)
qed

section ‹CNodes: clearing every slot›

lemma delete_cnodes: "cap_delete_op s sl = Some s' ⟹ cnodes s' = cnodes s"
  unfolding cap_delete_op_def by (auto split: if_splits)

definition delete_total :: "kstate ⇒ slot ⇒ kstate" where
  "delete_total s sl ≡ (case cap_delete_op s sl of Some s' ⇒ s' | None ⇒ s)"

lemma delete_total_inv: "inv_caps s ⟹ inv_caps (delete_total s sl)"
  unfolding delete_total_def by (cases "cap_delete_op s sl") (auto intro: cap_delete_op_inv)

lemma delete_total_caps:
  assumes I: "inv_caps s"
  shows "caps (delete_total s sl) = (λx. if x = sl then NullCap else caps s x)"
proof (cases "cap_delete_op s sl")
  case None
  have nsl: "caps s sl = NullCap"
  proof (rule ccontr)
    assume nz: "caps s sl ≠ NullCap"
    from inv_capsD(3)[OF I nz] nz have "cap_delete_op s sl ≠ None" by (simp add: cap_delete_op_def)
    with None show False by simp
  qed
  with None show ?thesis by (auto simp: delete_total_def fun_eq_iff)
next
  case (Some s')
  then show ?thesis using delete_state[OF Some] by (auto simp: delete_total_def)
qed

definition clear_slots :: "kstate ⇒ slot list ⇒ kstate" where
  "clear_slots s sls ≡ foldl delete_total s sls"

lemma clear_slots_inv: "inv_caps s ⟹ inv_caps (clear_slots s sls)"
proof (induction sls arbitrary: s)
  case Nil then show ?case by (simp add: clear_slots_def)
next
  case (Cons x xs)
  have "inv_caps (delete_total s x)" by (rule delete_total_inv[OF Cons.prems])
  from Cons.IH[OF this] show ?case by (simp add: clear_slots_def)
qed

lemma clear_slots_caps:
  "inv_caps s ⟹ caps (clear_slots s sls) = (λx. if x ∈ set sls then NullCap else caps s x)"
proof (induction sls arbitrary: s)
  case Nil then show ?case by (simp add: clear_slots_def)
next
  case (Cons y ys)
  have I1: "inv_caps (delete_total s y)" by (rule delete_total_inv[OF Cons.prems])
  have "caps (clear_slots s (y # ys)) = caps (clear_slots (delete_total s y) ys)"
    by (simp add: clear_slots_def)
  also have "… = (λx. if x ∈ set ys then NullCap else caps (delete_total s y) x)"
    by (rule Cons.IH[OF I1])
  also have "… = (λx. if x ∈ set (y # ys) then NullCap else caps s x)"
    using delete_total_caps[OF Cons.prems] by (auto simp: fun_eq_iff)
  finally show ?case .
qed

definition clear_cnode :: "kstate ⇒ oid ⇒ nat ⇒ kstate" where
  "clear_cnode s a n ≡ clear_slots s (map (λi. (a, i)) [0 ..< n])"

theorem clear_cnode_ready:
  assumes I: "inv_caps s" and n: "cnodes s a = Some n"
  shows "inv_caps (clear_cnode s a n) ∧ (∀i. caps (clear_cnode s a n) (a, i) = NullCap)
         ∧ cnodes (clear_cnode s a n) = cnodes s"
proof -
  have inv: "inv_caps (clear_cnode s a n)" unfolding clear_cnode_def by (rule clear_slots_inv[OF I])
  have cp: "caps (clear_cnode s a n) = (λx. if x ∈ set (map (λi. (a, i)) [0 ..< n]) then NullCap else caps s x)"
    unfolding clear_cnode_def by (rule clear_slots_caps[OF I])
  have emp: "⋀i. caps (clear_cnode s a n) (a, i) = NullCap"
  proof -
    fix i
    show "caps (clear_cnode s a n) (a, i) = NullCap"
    proof (cases "i < n")
      case True then show ?thesis using cp by auto
    next
      case False
      have "caps s (a, i) = NullCap"
      proof (rule ccontr)
        assume "caps s (a, i) ≠ NullCap"
        from inv_capsD(3)[OF I this] n False show False by (simp add: valid_slot_def)
      qed
      then show ?thesis using cp False by auto
    qed
  qed
  have cn: "cnodes (clear_cnode s a n) = cnodes s"
  proof -
    have "⋀s sls. cnodes (clear_slots s sls) = cnodes s"
    proof -
      fix s0 :: kstate and sls0 :: "slot list"
      show "cnodes (clear_slots s0 sls0) = cnodes s0"
      proof (induction sls0 arbitrary: s0)
        case Nil then show ?case by (simp add: clear_slots_def)
      next
        case (Cons y ys)
        have "cnodes (delete_total s0 y) = cnodes s0"
          by (cases "cap_delete_op s0 y") (auto simp: delete_total_def delete_cnodes)
        with Cons.IH[of "delete_total s0 y"] show ?case by (simp add: clear_slots_def)
      qed
    qed
    then show ?thesis unfolding clear_cnode_def by blast
  qed
  show ?thesis using inv emp cn by blast
qed

text ‹Clearing only removes capabilities: no object's reference count grows.›
theorem clear_cnode_refs_mono:
  assumes I: "inv_caps s"
  shows "cap_refs (clear_cnode s a n) b ⊆ cap_refs s b"
proof
  fix x assume "x ∈ cap_refs (clear_cnode s a n) b"
  then have h: "names_obj (caps (clear_cnode s a n) x) b" by (simp add: cap_refs_def)
  have cp: "caps (clear_cnode s a n) = (λx. if x ∈ set (map (λi. (a, i)) [0 ..< n]) then NullCap else caps s x)"
    unfolding clear_cnode_def by (rule clear_slots_caps[OF I])
  from h cp show "x ∈ cap_refs s b" by (auto simp: cap_refs_def split: if_splits)
qed

text ‹A CNode nothing names, whose slots the kernel clears, can be finalised.›
theorem clear_then_finalise:
  assumes I: "inv_caps s" and n: "cnodes s a = Some n" and unnamed: "cap_refs s a = {}"
  shows "∃s2. finalise_obj (clear_cnode s a n) a = Some s2 ∧ inv_caps s2 ∧ ¬ obj_exists s2 a"
proof -
  note cr = clear_cnode_ready[OF I n]
  have refs: "cap_refs (clear_cnode s a n) a = {}"
    using clear_cnode_refs_mono[OF I, of a n a] unnamed by blast
  have ok: "finalise_ok (clear_cnode s a n) a" using refs cr by (simp add: finalise_ok_refs)
  have ex: "obj_exists (clear_cnode s a n) a" using cr n by (simp add: obj_exists_def)
  from ok ex obtain s2 where s2: "finalise_obj (clear_cnode s a n) a = Some s2"
    by (simp add: finalise_obj_def)
  show ?thesis using s2 finalise_obj_inv_caps[OF conjunct1[OF cr] s2] finalise_obj_exact[OF s2] by blast
qed

end

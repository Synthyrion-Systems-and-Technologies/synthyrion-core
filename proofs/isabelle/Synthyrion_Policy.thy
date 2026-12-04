(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A5 groundwork: the authority policy, the policy-refinement
   invariant pas_refined, and the integrity relation.
   The vocabulary is seL4-style (an abstract authority graph over labelled objects) but the
   definitions are our own.  Labels are natural numbers; every object, and every IRQ,
   carries a label.  'Control' between labels means "same trust domain": a subject that
   controls another can write capabilities into it, so the policy must give the controlled
   subject at least the controller's authority (pol_wf below). *)
theory Synthyrion_Policy
  imports Synthyrion_Step
begin

datatype auth = Control | SyncSend | Receive | Signal | Wait

record aag =
  pol  :: "nat ⇒ nat ⇒ auth set"
  lab  :: "oid ⇒ nat"
  ilab :: "irq ⇒ nat"

definition pol_wf :: "aag ⇒ bool" where
  "pol_wf G ≡
      (∀a. Control ∈ pol G a a)
    ∧ (∀a b c. Control ∈ pol G a b ⟶ Control ∈ pol G b c ⟶ Control ∈ pol G a c)
    ∧ (∀a b x. Control ∈ pol G a b ⟶ x ∈ pol G a b)
    ∧ (∀a b c x. Control ∈ pol G a b ⟶ x ∈ pol G b c ⟶ x ∈ pol G a c)"

lemma pol_wfD:
  assumes "pol_wf G"
  shows "Control ∈ pol G a a"
    and "Control ∈ pol G a b ⟹ Control ∈ pol G b c ⟹ Control ∈ pol G a c"
    and "Control ∈ pol G a b ⟹ x ∈ pol G a b"
    and "Control ∈ pol G a b ⟹ x ∈ pol G b c ⟹ x ∈ pol G a c"
  using assms unfolding pol_wf_def by blast+

text ‹A controller has everything the controlled label has (but NOT the converse: a subject may only
  write capabilities into CNodes that carry its own label -- see `authorised`).›
lemma down_incl:
  assumes wf: "pol_wf G" and cn: "Control ∈ pol G l n" and "X ⊆ pol G n y"
  shows "X ⊆ pol G l y"
proof
  fix x assume "x ∈ X"
  with assms(3) have "x ∈ pol G n y" by blast
  then show "x ∈ pol G l y" by (rule pol_wfD(4)[OF wf cn])
qed

fun cap_auth :: "cap ⇒ auth set" where
  "cap_auth (EndpointCap _ _ r) = (if Write ∈ r then {SyncSend} else {}) ∪ (if Read ∈ r then {Receive} else {})"
| "cap_auth (NotificationCap _ _ r) = (if Write ∈ r then {Signal} else {}) ∪ (if Read ∈ r then {Wait} else {})"
| "cap_auth (CNodeCap _) = {Control}"
| "cap_auth (ThreadCap _) = {Control}"
| "cap_auth (VcpuCap _) = {Control}"
| "cap_auth NullCap = {}"
| "cap_auth (UntypedCap _ _ _) = {}"
| "cap_auth (IrqHandlerCap _) = {}"
| "cap_auth IrqControlCap = {}"
| "cap_auth DomainCap = {}"

lemma derive_cap_auth:
  "derive_cap c rs b = Some c' ⟹ cap_auth c' ⊆ cap_auth c ∧ cap_obj c' = cap_obj c"
  unfolding derive_cap_def by (cases c) (auto split: if_splits)

lemma derive_cap_irq:
  "derive_cap c rs b = Some c' ⟹ c' = IrqHandlerCap j ⟹ c = IrqHandlerCap j"
  unfolding derive_cap_def by (cases c) (auto split: if_splits)

section ‹Policy refinement›

definition pas_cap_ok :: "aag ⇒ nat ⇒ cap ⇒ bool" where
  "pas_cap_ok G n c ≡
      (∀o'. cap_obj c = Some o' ⟶ cap_auth c ⊆ pol G n (lab G o'))
    ∧ (∀j. c = IrqHandlerCap j ⟶ Control ∈ pol G n (ilab G j))
    ∧ (∀b sz fr x. c = UntypedCap b sz fr ⟶ b ≤ x ⟶ x < b + sz ⟶ Control ∈ pol G n (lab G x))"

definition pas_caps :: "aag ⇒ (slot ⇒ cap) ⇒ bool" where
  "pas_caps G c' ≡ ∀sl. pas_cap_ok G (lab G (fst sl)) (c' sl)"

lemma pas_caps_upd:
  "pas_caps G c0 ⟹ pas_cap_ok G (lab G (fst sl)) x ⟹ pas_caps G (c0(sl := x))"
  unfolding pas_caps_def by (auto split: if_splits)

lemma pas_caps_upd2:
  "pas_caps G c0 ⟹ pas_cap_ok G (lab G (fst sl)) x ⟹ pas_cap_ok G (lab G (fst sl2)) y
     ⟹ pas_caps G (c0(sl := x, sl2 := y))"
  unfolding pas_caps_def by (auto split: if_splits)

lemma pas_cap_ok_null [simp]: "pas_cap_ok G n NullCap"
  by (simp add: pas_cap_ok_def)

lemma pas_cap_ok_down:
  assumes wf: "pol_wf G" and cn: "Control ∈ pol G l n" and ok: "pas_cap_ok G n c"
  shows "pas_cap_ok G l c"
  unfolding pas_cap_ok_def
proof (intro conjI allI impI)
  fix o' assume "cap_obj c = Some o'"
  with ok have "cap_auth c ⊆ pol G n (lab G o')" unfolding pas_cap_ok_def by blast
  then show "cap_auth c ⊆ pol G l (lab G o')" by (rule down_incl[OF wf cn])
next
  fix j assume "c = IrqHandlerCap j"
  with ok have "Control ∈ pol G n (ilab G j)" unfolding pas_cap_ok_def by simp
  then show "Control ∈ pol G l (ilab G j)" by (rule pol_wfD(2)[OF wf cn])
next
  fix b sz fr x assume h: "c = UntypedCap b sz fr" "b ≤ x" "x < b + sz"
  with ok have "Control ∈ pol G n (lab G x)" unfolding pas_cap_ok_def by simp
  then show "Control ∈ pol G l (lab G x)" by (rule pol_wfD(2)[OF wf cn])
qed

lemma pas_cap_ok_derive:
  assumes ok: "pas_cap_ok G n c" and dc: "derive_cap c rs b = Some c'"
  shows "pas_cap_ok G n c'"
proof -
  from derive_cap_auth[OF dc] have au: "cap_auth c' ⊆ cap_auth c" and ob: "cap_obj c' = cap_obj c" by simp_all
  have nu: "∀x y z. c' ≠ UntypedCap x y z" by (rule derive_cap_not_untyped[OF dc])
  show ?thesis
    unfolding pas_cap_ok_def
  proof (intro conjI allI impI)
    fix o' assume "cap_obj c' = Some o'"
    with ob have "cap_obj c = Some o'" by simp
    with ok have "cap_auth c ⊆ pol G n (lab G o')" unfolding pas_cap_ok_def by blast
    with au show "cap_auth c' ⊆ pol G n (lab G o')" by blast
  next
    fix j assume "c' = IrqHandlerCap j"
    with derive_cap_irq[OF dc] have "c = IrqHandlerCap j" by blast
    with ok show "Control ∈ pol G n (ilab G j)" unfolding pas_cap_ok_def by blast
  next
    fix b sz fr x assume "c' = UntypedCap b sz fr"
    with nu show "Control ∈ pol G n (lab G x)" by blast
  qed
qed

definition pas_heap :: "aag ⇒ kstate ⇒ bool" where
  "pas_heap G s ≡
      (∀t tc r. tcbs s t = Some tc ⟶ tcb_croot tc = Some r ⟶ lab G r = lab G t)
    ∧ (∀x e. x ∈ set (sendq s e) ⟶ SyncSend ∈ pol G (lab G x) (lab G e))
    ∧ (∀x e. x ∈ set (recvq s e) ⟶ Receive ∈ pol G (lab G x) (lab G e))
    ∧ (∀x n. x ∈ set (ntfq s n) ⟶ Wait ∈ pol G (lab G x) (lab G n))
    ∧ (∀i n. irq_ntfn s i = Some n ⟶ Signal ∈ pol G (ilab G i) (lab G n))"

definition pas_refined :: "aag ⇒ kstate ⇒ bool" where
  "pas_refined G s ≡ pol_wf G ∧ pas_caps G (caps s) ∧ pas_heap G s"

lemma pas_refinedD:
  assumes "pas_refined G s"
  shows "pol_wf G" "pas_caps G (caps s)" "pas_heap G s"
  using assms unfolding pas_refined_def by blast+

section ‹Reachability in a CSpace carries Control›

lemma cspace_reach_control:
  assumes wf: "pol_wf G" and pc: "pas_caps G (caps s)" and r: "cspace_reach s r m"
  shows "Control ∈ pol G (lab G r) (lab G m)"
  using r
proof induction
  case (cr_base) show ?case by (rule pol_wfD(1)[OF wf])
next
  case (cr_step r' m i n)
  have ok: "pas_cap_ok G (lab G m) (caps s (m, i))"
    using pc[unfolded pas_caps_def, THEN spec, of "(m, i)"] by simp
  from ok cr_step(2) have "cap_auth (CNodeCap n) ⊆ pol G (lab G m) (lab G n)"
    unfolding pas_cap_ok_def by simp
  then have "Control ∈ pol G (lab G m) (lab G n)" by simp
  with cr_step(3) show ?case by (rule pol_wfD(2)[OF wf])
qed

lemma in_cspace_control:
  assumes wf: "pol_wf G" and pc: "pas_caps G (caps s)" and ph: "pas_heap G s" and ic: "in_cspace s t sl"
  shows "Control ∈ pol G (lab G t) (lab G (fst sl))"
proof -
  from ic obtain tc r where tc: "tcbs s t = Some tc" and rr: "tcb_croot tc = Some r"
    and re: "cspace_reach s r (fst sl)" unfolding in_cspace_def by blast
  from ph tc rr have "lab G r = lab G t" unfolding pas_heap_def by blast
  with cspace_reach_control[OF wf pc re] show ?thesis by simp
qed

section ‹Integrity›

definition ipc_only :: "kstate ⇒ kstate ⇒ oid ⇒ bool" where
  "ipc_only s s' x ≡ tcbs s x = tcbs s' x ∨ (∃tc tc'. tcbs s x = Some tc ∧ tcbs s' x = Some tc' ∧
        tc' = tc⦇ tcb_state := tcb_state tc', tcb_msg := tcb_msg tc', tcb_badge := tcb_badge tc' ⦈)"

lemma ipc_only_trans: "ipc_only s s1 x ⟹ ipc_only s1 s2 x ⟹ ipc_only s s2 x"
  unfolding ipc_only_def
proof (elim disjE exE conjE)
  fix tc tc'
  assume a: "tcbs s x = tcbs s1 x" and b: "tcbs s1 x = tcbs s2 x"
  from a b show "tcbs s x = tcbs s2 x ∨ (∃tc tc'. tcbs s x = Some tc ∧ tcbs s2 x = Some tc' ∧
        tc' = tc⦇ tcb_state := tcb_state tc', tcb_msg := tcb_msg tc', tcb_badge := tcb_badge tc' ⦈)" by simp
next
  fix tc tc'
  assume a: "tcbs s x = tcbs s1 x" and "tcbs s1 x = Some tc" "tcbs s2 x = Some tc'"
    "tc' = tc⦇ tcb_state := tcb_state tc', tcb_msg := tcb_msg tc', tcb_badge := tcb_badge tc' ⦈"
  then show "tcbs s x = tcbs s2 x ∨ (∃tc tc'. tcbs s x = Some tc ∧ tcbs s2 x = Some tc' ∧
        tc' = tc⦇ tcb_state := tcb_state tc', tcb_msg := tcb_msg tc', tcb_badge := tcb_badge tc' ⦈)" by auto
next
  fix tc tc'
  assume "tcbs s x = Some tc" "tcbs s1 x = Some tc'"
    "tc' = tc⦇ tcb_state := tcb_state tc', tcb_msg := tcb_msg tc', tcb_badge := tcb_badge tc' ⦈"
    and b: "tcbs s1 x = tcbs s2 x"
  then show "tcbs s x = tcbs s2 x ∨ (∃tc tc'. tcbs s x = Some tc ∧ tcbs s2 x = Some tc' ∧
        tc' = tc⦇ tcb_state := tcb_state tc', tcb_msg := tcb_msg tc', tcb_badge := tcb_badge tc' ⦈)" by auto
next
  fix tc tc' tc1 tc2
  assume h1: "tcbs s x = Some tc" "tcbs s1 x = Some tc'"
    "tc' = tc⦇ tcb_state := tcb_state tc', tcb_msg := tcb_msg tc', tcb_badge := tcb_badge tc' ⦈"
    and h2: "tcbs s1 x = Some tc1" "tcbs s2 x = Some tc2"
    "tc2 = tc1⦇ tcb_state := tcb_state tc2, tcb_msg := tcb_msg tc2, tcb_badge := tcb_badge tc2 ⦈"
  from h1(2) h2(1) have e: "tc1 = tc'" by simp
  have "tc2 = tc⦇ tcb_state := tcb_state tc2, tcb_msg := tcb_msg tc2, tcb_badge := tcb_badge tc2 ⦈"
    using h2(3) e h1(3) by (cases tc; cases tc'; cases tc2) auto
  with h1(1) h2(2) show "tcbs s x = tcbs s2 x ∨ (∃tc tc'. tcbs s x = Some tc ∧ tcbs s2 x = Some tc' ∧
        tc' = tc⦇ tcb_state := tcb_state tc', tcb_msg := tcb_msg tc', tcb_badge := tcb_badge tc' ⦈)" by blast
qed

definition tcb_integrity :: "aag ⇒ nat ⇒ kstate ⇒ kstate ⇒ oid ⇒ bool" where
  "tcb_integrity G l s s' x ≡ Control ∈ pol G l (lab G x)
      ∨ (ipc_only s s' x ∧ (∃e.
            (SyncSend ∈ pol G l (lab G e) ∧ Receive ∈ pol G (lab G x) (lab G e))
          ∨ (Receive ∈ pol G l (lab G e) ∧ SyncSend ∈ pol G (lab G x) (lab G e))
          ∨ (Signal ∈ pol G l (lab G e) ∧ Wait ∈ pol G (lab G x) (lab G e))))"

definition cdt_anc_ok :: "aag ⇒ nat ⇒ kstate ⇒ slot ⇒ bool" where
  "cdt_anc_ok G l s sl ≡ Control ∈ pol G l (lab G (fst sl))
      ∨ (∃a. (sl, a) ∈ (cdt_rel s)^+ ∧ Control ∈ pol G l (lab G (fst a)))"

definition integrity :: "aag ⇒ nat ⇒ kstate ⇒ kstate ⇒ bool" where
  "integrity G l s s' ≡
      (∀sl. caps s sl ≠ caps s' sl ⟶ cdt_anc_ok G l s sl)
    ∧ (∀sl. cdt s sl ≠ cdt s' sl ⟶ cdt_anc_ok G l s sl
              ∨ (∃p. cdt s sl = Some p ∧ Control ∈ pol G l (lab G (fst p))))
    ∧ (∀x. cnodes s x ≠ cnodes s' x ⟶ Control ∈ pol G l (lab G x))
    ∧ (∀x. tcbs s x ≠ tcbs s' x ⟶ tcb_integrity G l s s' x)
    ∧ (∀x. eps s x ≠ eps s' x ⟶ Control ∈ pol G l (lab G x) ∨ SyncSend ∈ pol G l (lab G x)
                                  ∨ Receive ∈ pol G l (lab G x))
    ∧ (∀x. ntfns s x ≠ ntfns s' x ⟶ Control ∈ pol G l (lab G x) ∨ Signal ∈ pol G l (lab G x)
                                  ∨ Wait ∈ pol G l (lab G x))
    ∧ (∀x. vcpus s x ≠ vcpus s' x ⟶ Control ∈ pol G l (lab G x))
    ∧ (∀i. (irq_ntfn s i ≠ irq_ntfn s' i ∨ irq_state s i ≠ irq_state s' i) ⟶ Control ∈ pol G l (ilab G i))
    ∧ cur s' = cur s ∧ cur_dom s' = cur_dom s ∧ dom_sched s' = dom_sched s
    ∧ dom_idx s' = dom_idx s ∧ dom_left s' = dom_left s"

lemma integrity_refl: "pol_wf G ⟹ integrity G l s s"
  unfolding integrity_def by simp

section ‹Authorised operations (seL4's stricter rule)›

text ‹A capability is only ever written into a CNode that carries the actor's own label, and an
  IRQ handler is only bound to a notification its IRQ may already signal.  The kernel does not
  check labels (they exist only in the proof); `authorised` is the condition on an invocation
  under which the policy refinement is preserved.  `strict_policy_authorised` shows it holds
  automatically when the policy has no cross-label Control.›
definition authorised :: "aag ⇒ kstate ⇒ oid ⇒ kop ⇒ bool" where
  "authorised G s t op ≡ (case op of
       OpCopy src dst rs b ⇒ lab G (fst dst) = lab G t
     | OpMove src dst ⇒ lab G (fst dst) = lab G t
     | OpRetype us dst ty ⇒ lab G (fst dst) = lab G t
     | OpIrqHandler hs i ns ⇒ (∀n bd r. caps s ns = NotificationCap n bd r ⟶ Signal ∈ pol G (ilab G i) (lab G n))
     | _ ⇒ True)"

end

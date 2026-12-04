(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A7: capDL-style system initialisation.
   A boot description (capDL style: the objects and the capabilities in every CNode slot) is
   turned into the initial kernel state.  Theorem: if the description is well formed and
   conforms to the policy, the initial state satisfies the kernel invariant and the policy
   refinement, and so (A5) every execution from it keeps satisfying them.
   NOT YET MODELLED (disclosed): untyped capabilities in the boot description and the
   verified initialiser that builds the state with retype calls. *)
theory Synthyrion_Init
  imports Synthyrion_IntegrityTop
begin

record capdl =
  cd_cnodes :: "(oid × nat) list"          \<comment> ‹CNode id, number of slots›
  cd_caps   :: "(slot × cap) list"
  cd_tcbs   :: "(oid × tcb) list"
  cd_eps    :: "oid list"
  cd_ntfns  :: "oid list"
  cd_idle   :: oid
  cd_sched  :: "(dom_id × nat) list"

definition init_state :: "capdl ⇒ kstate" where
  "init_state d ≡ ⦇
     caps = (λsl. case map_of (cd_caps d) sl of Some c ⇒ c | None ⇒ NullCap),
     cdt = (λ_. None),
     cnodes = map_of (cd_cnodes d),
     tcbs = map_of (cd_tcbs d),
     eps = (λe. if e ∈ set (cd_eps d) then Some IdleEP else None),
     ntfns = (λn. if n ∈ set (cd_ntfns d) then Some IdleNtfn else None),
     vcpus = (λ_. None),
     irq_ntfn = (λ_. None),
     irq_state = (λ_. IRQInactive),
     cur = cd_idle d,
     cur_dom = (case cd_sched d of [] ⇒ 0 | (x, _) # _ ⇒ x),
     dom_sched = cd_sched d,
     dom_idx = 0,
     dom_left = (case cd_sched d of [] ⇒ 0 | (_, n) # _ ⇒ n) ⦈"

text ‹Well-formedness of a boot description: every capability sits in a slot of a described
  CNode, names a described object, and is not an untyped capability; every CNode and object id
  is described once.›
definition cd_wf :: "capdl ⇒ bool" where
  "cd_wf d ≡
      distinct (map fst (cd_cnodes d)) ∧ distinct (map fst (cd_tcbs d))
    ∧ distinct (map fst (cd_caps d))
    ∧ (∀sl c. (sl, c) ∈ set (cd_caps d) ⟶ c ≠ NullCap
          ∧ (∃n. (fst sl, n) ∈ set (cd_cnodes d) ∧ snd sl < n)
          ∧ cap_valid (init_state d) c
          ∧ (∀b sz fr. c ≠ UntypedCap b sz fr))"

lemma init_caps_lookup:
  "caps (init_state d) sl = (case map_of (cd_caps d) sl of Some c ⇒ c | None ⇒ NullCap)"
  by (simp add: init_state_def)

theorem init_inv_caps:
  assumes wf: "cd_wf d"
  shows "inv_caps (init_state d)"
proof -
  let ?s = "init_state d"
  have caps_in: "⋀sl c. caps ?s sl = c ⟹ c ≠ NullCap ⟹ (sl, c) ∈ set (cd_caps d)"
    by (auto simp: init_state_def dest: map_of_SomeD split: option.splits)
  have cdt_none: "⋀x. cdt ?s x = None" by (simp add: init_state_def)
  show ?thesis
    unfolding inv_caps_def
  proof (intro conjI)
    show "∃r::slot ⇒ nat. ∀c p. cdt ?s c = Some p ⟶ r p < r c" by (simp add: cdt_none)
    show "∀c p. cdt ?s c = Some p ⟶ caps ?s c ≠ NullCap ∧ caps ?s p ≠ NullCap" by (simp add: cdt_none)
    show "∀sl. caps ?s sl ≠ NullCap ⟶ valid_slot ?s sl"
    proof (intro allI impI)
      fix sl assume h: "caps ?s sl ≠ NullCap"
      from caps_in[OF refl h] wf have "∃n. (fst sl, n) ∈ set (cd_cnodes d) ∧ snd sl < n"
        unfolding cd_wf_def by blast
      then obtain n where "(fst sl, n) ∈ set (cd_cnodes d)" "snd sl < n" by blast
      moreover from wf have "distinct (map fst (cd_cnodes d))" unfolding cd_wf_def by blast
      ultimately have "cnodes ?s (fst sl) = Some n"
        by (simp add: init_state_def map_of_eq_Some_iff)
      with ‹snd sl < n› show "valid_slot ?s sl" by (simp add: valid_slot_def)
    qed
    show "∀sl. cap_valid ?s (caps ?s sl)"
    proof
      fix sl
      show "cap_valid ?s (caps ?s sl)"
      proof (cases "caps ?s sl = NullCap")
        case True then show ?thesis by simp
      next
        case False
        from caps_in[OF refl False] wf show ?thesis unfolding cd_wf_def by blast
      qed
    qed
    show "∀sl b sz fr a. caps ?s sl = UntypedCap b sz fr ⟶ a ∈ free_range b sz fr ⟶ ¬ obj_exists ?s a"
    proof (intro allI impI)
      fix sl b sz fr a assume h: "caps ?s sl = UntypedCap b sz fr"
      from caps_in[OF h] wf show "a ∈ free_range b sz fr ⟹ ¬ obj_exists ?s a" unfolding cd_wf_def by blast
    qed
    show "∀sl1 sl2 b1 sz1 f1 b2 sz2 f2. sl1 ≠ sl2 ⟶ caps ?s sl1 = UntypedCap b1 sz1 f1
        ⟶ caps ?s sl2 = UntypedCap b2 sz2 f2 ⟶ free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}"
    proof (intro allI impI)
      fix sl1 sl2 b1 sz1 f1 b2 sz2 f2 assume h: "caps ?s sl1 = UntypedCap b1 sz1 f1"
      from caps_in[OF h] wf show "free_range b1 sz1 f1 ∩ free_range b2 sz2 f2 = {}" unfolding cd_wf_def by blast
    qed
  qed
qed

text ‹Policy conformance of a boot description.›
definition cd_ok :: "aag ⇒ capdl ⇒ bool" where
  "cd_ok G d ≡ pol_wf G
    ∧ (∀sl c. (sl, c) ∈ set (cd_caps d) ⟶ pas_cap_ok G (lab G (fst sl)) c)
    ∧ (∀t tc r. (t, tc) ∈ set (cd_tcbs d) ⟶ tcb_croot tc = Some r ⟶ lab G r = lab G t)"

theorem init_pas_refined:
  assumes ok: "cd_ok G d"
  shows "pas_refined G (init_state d)"
proof -
  let ?s = "init_state d"
  have caps_in: "⋀sl c. caps ?s sl = c ⟹ c ≠ NullCap ⟹ (sl, c) ∈ set (cd_caps d)"
    by (auto simp: init_state_def dest: map_of_SomeD split: option.splits)
  show ?thesis
    unfolding pas_refined_def
  proof (intro conjI)
    show "pol_wf G" using ok unfolding cd_ok_def by blast
    show "pas_caps G (caps ?s)"
      unfolding pas_caps_def
    proof
      fix sl
      show "pas_cap_ok G (lab G (fst sl)) (caps ?s sl)"
      proof (cases "caps ?s sl = NullCap")
        case True then show ?thesis by simp
      next
        case False from caps_in[OF refl False] ok show ?thesis unfolding cd_ok_def by blast
      qed
    qed
    show "pas_heap G ?s"
      unfolding pas_heap_def
    proof (intro conjI allI impI)
      fix t tc r assume "tcbs ?s t = Some tc" "tcb_croot tc = Some r"
      then show "lab G r = lab G t"
        using ok unfolding cd_ok_def by (auto simp: init_state_def dest: map_of_SomeD)
    next
      fix x e assume "x ∈ set (sendq ?s e)" then show "SyncSend ∈ pol G (lab G x) (lab G e)"
        by (auto simp: sendq_def init_state_def split: if_splits)
    next
      fix x e assume "x ∈ set (recvq ?s e)" then show "Receive ∈ pol G (lab G x) (lab G e)"
        by (auto simp: recvq_def init_state_def split: if_splits)
    next
      fix x n assume "x ∈ set (ntfq ?s n)" then show "Wait ∈ pol G (lab G x) (lab G n)"
        by (auto simp: ntfq_def init_state_def split: if_splits)
    next
      fix i n assume "irq_ntfn ?s i = Some n" then show "Signal ∈ pol G (ilab G i) (lab G n)"
        by (simp add: init_state_def)
    qed
  qed
qed

section ‹Executions from the boot state›

text ‹Executions in which every operation is authorised under the policy G (see `authorised`).›
inductive reachable :: "aag ⇒ kstate ⇒ kstate ⇒ bool" for G :: aag and s0 :: kstate where
  r_init: "reachable G s0 s0"
| r_step: "⟦reachable G s0 s; authorised G s t oper; step s t oper = Some s'⟧ ⟹ reachable G s0 s'"

text ‹The capability invariant is preserved by the cap operations; to keep this theorem about
  policy only, executions are restricted to the policy-relevant invariant plus inv_caps through
  the operation classes proven in Synthyrion_CapOps / Synthyrion_Retype (see ISABELLE_PROGRESS.md).›

end

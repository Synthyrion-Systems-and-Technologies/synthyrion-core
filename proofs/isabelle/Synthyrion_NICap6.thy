(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 for capability operations, part 7: the capability operations as actions of
   the non-interference system.  An action is gated: the actor's label must be the running domain,
   the policy rule `authorised` of the A5 theorem must hold (the destination CNode of a copy, move
   or retype carries the actor's label), and a retype of a TCB must create the thread in the actor's
   own label and not at the idle thread's address.  Local respect, step consistency and invariant
   preservation of the gated action follow from the per-operation lemmas of Synthyrion_NICap2..5. *)
theory Synthyrion_NICap6
  imports Synthyrion_NICap5
begin

definition ni2_inv :: "aag ⇒ oid ⇒ kstate ⇒ bool" where
  "ni2_inv G idl s ≡ ni_inv G idl s ∧ pas_cdt G s"

definition capstep :: "aag ⇒ (kstate ⇒ bool) ⇒ kstate ⇒ oid ⇒ kop ⇒ kstate" where
  "capstep G gate s t op ≡
     (if lab G t = cur_dom s ∧ authorised G s t op ∧ gate s
      then (case step s t op of Some s1 ⇒ s1 | None ⇒ s) else s)"

text ‹Creating a TCB: the new thread takes the running domain (seL4 does the same), so the invariant
  "every thread's domain is its label" needs the object to carry the actor's label; and the idle
  thread's address is reserved.›
definition retype_gate :: "aag ⇒ oid ⇒ oid ⇒ slot ⇒ otype ⇒ kstate ⇒ bool" where
  "retype_gate G idl t us ty s ≡ (ty = TcbObj ⟶
      (∀b sz fr. caps s us = UntypedCap b sz fr ⟶ b + fr ≠ idl ∧ lab G (b + fr) = lab G t))"

section ‹Gated step: unfolding›

lemma capstep_off:
  assumes "¬ (lab G t = cur_dom s ∧ authorised G s t op ∧ gate s)" shows "capstep G gate s t op = s"
  using assms unfolding capstep_def by (rule if_not_P)
lemma capstep_none:
  assumes "lab G t = cur_dom s ∧ authorised G s t op ∧ gate s" "step s t op = None" shows "capstep G gate s t op = s"
  using assms by (simp add: capstep_def)
lemma capstep_some:
  assumes "lab G t = cur_dom s ∧ authorised G s t op ∧ gate s" "step s t op = Some z" shows "capstep G gate s t op = z"
  using assms by (simp add: capstep_def)

section ‹Gated step: local respect›

lemma capstep_lr:
  assumes sp: "⋀s1. step s t op = Some s1 ⟹ sched_pos s s1"
    and lr: "⋀s1 l. ¬ lflow G (lab G t) l ⟹ step s t op = Some s1 ⟹ ni_eq G idl l s s1"
    and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G gate s t op)"
proof (cases "lab G t = cur_dom s ∧ authorised G s t op ∧ gate s")
  case False then show ?thesis by (simp only: capstep_off[of G t _ op gate, OF False] ni_equiv_refl)
next
  case True
  show ?thesis
  proof (cases "step s t op")
    case None then show ?thesis by (simp only: capstep_none[of G t _ op gate, OF True None] ni_equiv_refl)
  next
    case (Some s1)
    have c: "capstep G gate s t op = s1" by (rule capstep_some[of G t _ op gate, OF True Some])
    show ?thesis
    proof (cases u)
      case None then show ?thesis using c sp[OF Some] by (simp add: ni_equiv_def)
    next
      case (Some l)
      with nf have "¬ lflow G (lab G t) l" by (simp add: dflow_def)
      then show ?thesis using c lr[of l s1] Some `step s t op = Some s1` by (simp add: ni_equiv_def)
    qed
  qed
qed

section ‹Gated step: step consistency›

lemma capstep_sc:
  assumes ev: "ni_eq G idl (lab G t) s s'" and eu: "ni_equiv G idl u s s'"
    and au: "authorised G s t op = authorised G s' t op"
    and GT: "⋀a b. step s t op = Some a ⟹ step s' t op = Some b ⟹ gate s = gate s'"
    and TR: "⋀l z. ni_eq G idl l s s' ⟹ step s t op = Some z ⟹ ∃z'. step s' t op = Some z' ∧ ni_eq G idl l z z'"
    and TR': "⋀l z. ni_eq G idl l s' s ⟹ step s' t op = Some z ⟹ ∃z'. step s t op = Some z' ∧ ni_eq G idl l z z'"
    and SP: "⋀z. step s t op = Some z ⟹ sched_pos s z"
    and SP': "⋀z. step s' t op = Some z ⟹ sched_pos s' z"
  shows "ni_equiv G idl u (capstep G gate s t op) (capstep G gate s' t op)"
proof -
  have sps: "sched_pos s s'" using ev unfolding ni_eq_def by blast
  have cd: "cur_dom s = cur_dom s'" using sps by (simp add: sched_pos_def)
  have ev': "ni_eq G idl (lab G t) s' s" by (rule ni_eq_sym[OF ev])
  have both: "⋀z z'. step s t op = Some z ⟹ step s' t op = Some z' ⟹ ni_equiv G idl u z z'"
  proof -
    fix z z' assume a: "step s t op = Some z" and b: "step s' t op = Some z'"
    show "ni_equiv G idl u z z'"
    proof (cases u)
      case None
      have "sched_pos s z" by (rule SP[OF a])
      moreover have "sched_pos s' z'" by (rule SP'[OF b])
      ultimately show ?thesis using sps None by (simp add: ni_equiv_def sched_pos_def)
    next
      case (Some l)
      have "ni_eq G idl l s s'" using eu Some by (simp add: ni_equiv_def)
      from TR[OF this a] b show ?thesis using Some by (auto simp: ni_equiv_def)
    qed
  qed
  show ?thesis
  proof (cases "lab G t = cur_dom s ∧ authorised G s t op ∧ gate s")
    case g: True
    show ?thesis
    proof (cases "step s t op")
      case (Some z)
      from TR[OF ev Some] obtain z' where b: "step s' t op = Some z'" by blast
      have "gate s = gate s'" by (rule GT[OF Some b])
      with g cd au have g': "lab G t = cur_dom s' ∧ authorised G s' t op ∧ gate s'" by simp
      have "capstep G gate s t op = z" by (rule capstep_some[of G t _ op gate, OF g Some])
      moreover have "capstep G gate s' t op = z'" by (rule capstep_some[of G t _ op gate, OF g' b])
      ultimately show ?thesis using both[OF Some b] by simp
    next
      case n1: None
      have c1: "capstep G gate s t op = s" by (rule capstep_none[of G t _ op gate, OF g n1])
      show ?thesis
      proof (cases "lab G t = cur_dom s' ∧ authorised G s' t op ∧ gate s'")
        case g': True
        show ?thesis
        proof (cases "step s' t op")
          case (Some z')
          from TR'[OF ev' Some] obtain z where "step s t op = Some z" by blast
          with n1 show ?thesis by simp
        next
          case n2: None
          have "capstep G gate s' t op = s'" by (rule capstep_none[of G t _ op gate, OF g' n2])
          then show ?thesis using c1 eu by simp
        qed
      next
        case g': False
        have "capstep G gate s' t op = s'" by (rule capstep_off[of G t _ op gate, OF g'])
        then show ?thesis using c1 eu by simp
      qed
    qed
  next
    case g: False
    have c1: "capstep G gate s t op = s" by (rule capstep_off[of G t _ op gate, OF g])
    show ?thesis
    proof (cases "lab G t = cur_dom s' ∧ authorised G s' t op ∧ gate s'")
      case g': True
      show ?thesis
      proof (cases "step s' t op")
        case (Some z')
        from TR'[OF ev' Some] obtain z where a: "step s t op = Some z" by blast
        have "gate s = gate s'" by (rule GT[OF a Some])
        with g' cd au have "lab G t = cur_dom s ∧ authorised G s t op ∧ gate s" by simp
        with g show ?thesis by simp
      next
        case n2: None
        have "capstep G gate s' t op = s'" by (rule capstep_none[of G t _ op gate, OF g' n2])
        then show ?thesis using c1 eu by simp
      qed
    next
      case g': False
      have "capstep G gate s' t op = s'" by (rule capstep_off[of G t _ op gate, OF g'])
      then show ?thesis using c1 eu by simp
    qed
  qed
qed

section ‹Invariant preservation›

lemma ni_inv_cap_plain:
  assumes inv: "ni_inv G idl s" and au: "authorised G s t op" and st: "step s t op = Some s1" and fr: "cap_frame s s1"
  shows "ni_inv G idl s1"
proof -
  have ic: "inv_caps s" and R: "pas_refined G s"
    and dm: "⋀x tc. tcbs s x = Some tc ⟹ tcb_dom tc = lab G x" and co: "cur s = idl ∨ lab G (cur s) = cur_dom s"
    and idn: "tcbs s idl = None" using inv unfolding ni_inv_def by blast+
  have ic1: "inv_caps s1" by (rule step_inv_caps[OF ic st])
  have R1: "pas_refined G s1" using step_integrity[OF ic R au st] by blast
  show ?thesis using ic1 R1 dm co idn fr unfolding ni_inv_def cap_frame_def by simp
qed

lemma ni_inv_retype:
  assumes inv: "ni_inv G idl s" and au: "authorised G s t (OpRetype us dst ty)"
    and st: "step s t (OpRetype us dst ty) = Some s1" and cd: "lab G t = cur_dom s"
    and gt: "retype_gate G idl t us ty s"
  shows "ni_inv G idl s1"
proof -
  have ic: "inv_caps s" and R: "pas_refined G s"
    and dm: "⋀x tc. tcbs s x = Some tc ⟹ tcb_dom tc = lab G x" and co: "cur s = idl ∨ lab G (cur s) = cur_dom s"
    and idn: "tcbs s idl = None" using inv unfolding ni_inv_def by blast+
  have ic1: "inv_caps s1" by (rule step_inv_caps[OF ic st])
  have R1: "pas_refined G s1" using step_integrity[OF ic R au st] by blast
  from step_forms(13)[OF st] have op: "retype_op s us dst ty = Some s1" by blast
  from retype_form[OF op] obtain b sz fr where usc: "caps s us = UntypedCap b sz fr"
    and s1: "s1 = (new_obj s (b + fr) ty)⦇ caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈" by blast
  have dm1: "⋀x tc. tcbs s1 x = Some tc ⟹ tcb_dom tc = lab G x"
  proof -
    fix x tc assume h: "tcbs s1 x = Some tc"
    show "tcb_dom tc = lab G x"
    proof (cases "x = b + fr ∧ ty = TcbObj")
      case True
      with gt usc have "b + fr ≠ idl" "lab G (b + fr) = lab G t" by (auto simp: retype_gate_def)
      moreover have "tcb_dom tc = cur_dom s" using h True by (auto simp: s1 new_obj_tcbs)
      ultimately show ?thesis using True cd by simp
    next
      case False
      then have "tcbs s1 x = tcbs s x" by (auto simp: s1 new_obj_tcbs)
      then show ?thesis using h dm by simp
    qed
  qed
  have id1: "tcbs s1 idl = None"
  proof (cases "ty = TcbObj")
    case True
    with gt usc have "b + fr ≠ idl" by (auto simp: retype_gate_def)
    then show ?thesis using idn by (simp add: s1 new_obj_tcbs)
  next
    case False then show ?thesis using idn by (simp add: s1 new_obj_tcbs)
  qed
  show ?thesis using ic1 R1 dm1 id1 co by (simp add: ni_inv_def s1)
qed

end

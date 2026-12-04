(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 for capability operations, part 2: copy/mint, move, delete and revoke.
   Local respect uses the CDT-edge invariant (the children and descendants an operation
   touches flow from the actor); step consistency for revoke uses it to show that the two
   states agree on the descendant set. *)
theory Synthyrion_NICap
  imports Synthyrion_NICdt
begin

definition cap_frame :: "kstate ⇒ kstate ⇒ bool" where
  "cap_frame s s1 ≡ tcbs s1 = tcbs s ∧ eps s1 = eps s ∧ ntfns s1 = ntfns s ∧ cnodes s1 = cnodes s ∧ vcpus s1 = vcpus s
     ∧ irq_ntfn s1 = irq_ntfn s ∧ irq_state s1 = irq_state s ∧ cur s1 = cur s ∧ cur_dom s1 = cur_dom s
     ∧ dom_sched s1 = dom_sched s ∧ dom_idx s1 = dom_idx s ∧ dom_left s1 = dom_left s"

lemma ni_eq_of_touch_cap:
  assumes nf: "¬ lflow G (lab G t) u" and fr: "cap_frame s s1"
    and tc: "⋀sl. caps s1 sl ≠ caps s sl ⟹ lflow G (lab G t) (lab G (fst sl))"
    and td: "⋀sl. cdt s1 sl ≠ cdt s sl ⟹ lflow G (lab G t) (lab G (fst sl))"
  shows "ni_eq G idl u s s1"
proof (rule ni_eq_intro)
  show "sched_pos s s1" using fr by (simp add: cap_frame_def sched_pos_def)
next
  have "cur_view G idl u s1 = cur_view G idl u s" using fr by (simp add: cap_frame_def cur_view_def)
  then show "cur_view G idl u s = cur_view G idl u s1" by simp
next
  fix x assume "lflow G (lab G x) u" then show "tcbs s x = tcbs s1 x" using fr by (simp add: cap_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "eps s x = eps s1 x" using fr by (simp add: cap_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "ntfns s x = ntfns s1 x" using fr by (simp add: cap_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "cnodes s x = cnodes s1 x" using fr by (simp add: cap_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "vcpus s x = vcpus s1 x" using fr by (simp add: cap_frame_def)
next
  fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u"
  show "caps s sl = caps s1 sl"
  proof (rule ccontr)
    assume "caps s sl ≠ caps s1 sl"
    then have "lflow G (lab G t) (lab G (fst sl))" by (rule tc[OF not_sym])
    from this vx have "lflow G (lab G t) u" by (rule lflow_trans)
    with nf show False by blast
  qed
next
  fix sl :: slot assume vx: "lflow G (lab G (fst sl)) u"
  show "cdt s sl = cdt s1 sl"
  proof (rule ccontr)
    assume "cdt s sl ≠ cdt s1 sl"
    then have "lflow G (lab G t) (lab G (fst sl))" by (rule td[OF not_sym])
    from this vx have "lflow G (lab G t) u" by (rule lflow_trans)
    with nf show False by blast
  qed
next
  fix i assume "lflow G (ilab G i) u" then show "irq_ntfn s i = irq_ntfn s1 i" using fr by (simp add: cap_frame_def)
next
  fix i assume "lflow G (ilab G i) u" then show "irq_state s i = irq_state s1 i" using fr by (simp add: cap_frame_def)
qed

lemma ni_eq_of_pair_cap:
  assumes eu: "ni_eq G idl u s s'" and fr: "cap_frame s s1" and fr': "cap_frame s' s1'"
    and pc: "⋀sl. lflow G (lab G (fst sl)) u ⟹ caps s1 sl = caps s1' sl"
    and pd: "⋀sl. lflow G (lab G (fst sl)) u ⟹ cdt s1 sl = cdt s1' sl"
  shows "ni_eq G idl u s1 s1'"
proof (rule ni_eq_intro)
  show "sched_pos s1 s1'" using eu fr fr' by (simp add: cap_frame_def sched_pos_def ni_eq_def)
next
  have a: "cur_view G idl u s1 = cur_view G idl u s" using fr by (simp add: cap_frame_def cur_view_def)
  have b: "cur_view G idl u s1' = cur_view G idl u s'" using fr' by (simp add: cap_frame_def cur_view_def)
  show "cur_view G idl u s1 = cur_view G idl u s1'" using ni_eqD(2)[OF eu] a b by simp
next
  fix x assume "lflow G (lab G x) u" then show "tcbs s1 x = tcbs s1' x" using ni_eqD(3)[OF eu] fr fr' by (simp add: cap_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "eps s1 x = eps s1' x" using ni_eqD(4)[OF eu] fr fr' by (simp add: cap_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "ntfns s1 x = ntfns s1' x" using ni_eqD(5)[OF eu] fr fr' by (simp add: cap_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "cnodes s1 x = cnodes s1' x" using ni_eqD(6)[OF eu] fr fr' by (simp add: cap_frame_def)
next
  fix x assume "lflow G (lab G x) u" then show "vcpus s1 x = vcpus s1' x" using ni_eqD(7)[OF eu] fr fr' by (simp add: cap_frame_def)
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "caps s1 sl = caps s1' sl" by (rule pc)
next
  fix sl :: slot assume "lflow G (lab G (fst sl)) u" then show "cdt s1 sl = cdt s1' sl" by (rule pd)
next
  fix i assume "lflow G (ilab G i) u" then show "irq_ntfn s1 i = irq_ntfn s1' i" using ni_eqD(10)[OF eu] fr fr' by (simp add: cap_frame_def)
next
  fix i assume "lflow G (ilab G i) u" then show "irq_state s1 i = irq_state s1' i" using ni_eqD(11)[OF eu] fr fr' by (simp add: cap_frame_def)
qed

section ‹Forms and frames of the four operations›

lemma derive_form:
  assumes op: "cap_derive_op s src dst rs b = Some s1"
  shows "∃c. valid_slot s src ∧ empty_slot s dst ∧ derive_cap (caps s src) rs b = Some c
         ∧ s1 = s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst ↦ src) ⦈"
  using op by (auto simp: cap_derive_op_def split: if_splits option.splits)

lemma move_form:
  assumes op: "cap_move_op s src dst = Some s1"
  shows "valid_slot s src ∧ empty_slot s dst ∧ caps s src ≠ NullCap
         ∧ s1 = s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x)) ⦈"
  using op by (auto simp: cap_move_op_def split: if_splits)

lemma delete_form:
  assumes op: "cap_delete_op s sl = Some s1"
  shows "valid_slot s sl ∧ caps s sl ≠ NullCap
         ∧ s1 = s⦇ caps := (caps s)(sl := NullCap),
                cdt := (λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p)) ⦈"
  using op by (auto simp: cap_delete_op_def split: if_splits)

lemma revoke_form:
  assumes op: "cap_revoke_op s sl = Some s1"
  shows "valid_slot s sl
         ∧ s1 = s⦇ caps := (λx. if x ∈ descendants s sl then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl then None else cdt s x) ⦈"
  using op by (auto simp: cap_revoke_op_def split: if_splits)

lemma derive_frame: "cap_derive_op s src dst rs b = Some s1 ⟹ cap_frame s s1"
  using derive_form[of s src dst rs b s1] by (auto simp: cap_frame_def)
lemma move_frame: "cap_move_op s src dst = Some s1 ⟹ cap_frame s s1"
  using move_form[of s src dst s1] by (auto simp: cap_frame_def)
lemma delete_frame: "cap_delete_op s sl = Some s1 ⟹ cap_frame s s1"
  using delete_form[of s sl s1] by (auto simp: cap_frame_def)
lemma revoke_frame: "cap_revoke_op s sl = Some s1 ⟹ cap_frame s s1"
  using revoke_form[of s sl s1] by (auto simp: cap_frame_def)

lemma cap_step_guard:
  "step s t oper = Some s1 ⟹ cur s = t ∧ tstate s t = Some Running"
  by (auto simp: step_def split: if_splits)

section ‹Slots of the actor's CSpace are visible to the actor›

lemma slot_vis_valid:
  assumes ev: "ni_eq G idl (lab G t) s s'" and fl: "lflow G (lab G (fst sl)) (lab G t)"
  shows "valid_slot s' sl = valid_slot s sl" "caps s' sl = caps s sl" "cdt s' sl = cdt s sl"
proof -
  show "valid_slot s' sl = valid_slot s sl"
    using ni_eqD(6)[OF ev fl] by (simp add: valid_slot_def)
  show "caps s' sl = caps s sl" using ni_eqD(8)[OF ev fl] by simp
  show "cdt s' sl = cdt s sl" using ni_eqD(9)[OF ev fl] by simp
qed

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: kernel non-interference extended to the capability operations.
   The system of Synthyrion_NI (domain tick, thread scheduler, signal, send, receive, wait) gains copy/mint,
   move, delete, revoke and retype.  Retype is the only operation that creates objects (memory is
   handed out from untyped regions); there is no other memory operation in the abstract specification
   (map/unmap of frames is not modelled: see ISABELLE_PROGRESS.md).  The invariant adds the CDT-edge
   invariant `pas_cdt` (a derivation edge joins CNodes whose labels flow into each other). *)
theory Synthyrion_NI2
  imports Synthyrion_NI Synthyrion_NICap6
begin

section ‹The old actions leave the CDT alone›

lemma cdt_set_state [simp]: "cdt (set_state s t st) = cdt s"
  by (cases "tcbs s t") (simp_all add: set_state_def)
lemma cdt_yield [simp]: "cdt (yield s) = cdt s" by (simp add: yield_def)
lemma cdt_charge [simp]: "cdt (charge s t) = cdt s" by (cases "tcbs s t") (auto simp: charge_def split: if_splits)
lemma cdt_dom_advance [simp]: "cdt (dom_advance s) = cdt s" by (simp add: dom_advance_def Let_def)

lemma ni_step_cdt: "cdt (ni_step G idl s a) = cdt s"
proof (cases a)
  case NTick then show ?thesis by (simp add: ni_step_def ni_tick_def Let_def)
next
  case (NSched t) then show ?thesis by (simp add: ni_step_def sched_apply_def)
next
  case (NSignal t sl)
  show ?thesis
  proof (cases "∃s1. lab G t = cur_dom s ∧ step s t (OpSignal sl) = Some s1")
    case True
    then obtain s1 where g: "lab G t = cur_dom s" and st: "step s t (OpSignal sl) = Some s1" by blast
    from signal_step_form[OF st] obtain n bd rt where "signal_op s n bd = Some s1" by blast
    then show ?thesis using g st NSignal signal_frame by (auto simp: ni_step_def)
  next
    case False then show ?thesis using NSignal by (auto simp: ni_step_def split: if_splits option.splits)
  qed
next
  case (NSend t sl m)
  show ?thesis
  proof (cases "∃s1. lab G t = cur_dom s ∧ step s t (OpSend sl m) = Some s1")
    case True
    then obtain s1 where g: "lab G t = cur_dom s" and st: "step s t (OpSend sl m) = Some s1" by blast
    from send_step_form[OF st] obtain e bd rt where "send_op s t e bd m = Some s1" by blast
    then show ?thesis using g st NSend send_frame(1) by (auto simp: ni_step_def ipc_frame_def)
  next
    case False then show ?thesis using NSend by (auto simp: ni_step_def split: if_splits option.splits)
  qed
next
  case (NRecv t sl)
  show ?thesis
  proof (cases "∃s1. lab G t = cur_dom s ∧ step s t (OpRecv sl) = Some s1")
    case True
    then obtain s1 where g: "lab G t = cur_dom s" and st: "step s t (OpRecv sl) = Some s1" by blast
    from recv_step_form[OF st] obtain e bd rt where "recv_op s t e = Some s1" by blast
    then show ?thesis using g st NRecv recv_frame(1) by (auto simp: ni_step_def ipc_frame_def)
  next
    case False then show ?thesis using NRecv by (auto simp: ni_step_def split: if_splits option.splits)
  qed
next
  case (NWait t sl)
  show ?thesis
  proof (cases "∃s1. lab G t = cur_dom s ∧ step s t (OpWait sl) = Some s1")
    case True
    then obtain s1 where g: "lab G t = cur_dom s" and st: "step s t (OpWait sl) = Some s1" by blast
    from wait_step_form[OF st] obtain n bd rt where "wait_op s t n = Some s1" by blast
    then show ?thesis using g st NWait wait_frame(1) by (auto simp: ni_step_def ipc_frame_def)
  next
    case False then show ?thesis using NWait by (auto simp: ni_step_def split: if_splits option.splits)
  qed
qed

section ‹Frames: no capability operation touches the scheduler position›

lemma sp_copy: "step s t (OpCopy src dst rs b) = Some z ⟹ sched_pos s z"
proof -
  assume st: "step s t (OpCopy src dst rs b) = Some z"
  from step_forms(9)[OF st] have "cap_derive_op s src dst rs b = Some z" by blast
  from derive_frame[OF this] show ?thesis by (simp add: cap_frame_def sched_pos_def)
qed
lemma sp_move: "step s t (OpMove src dst) = Some z ⟹ sched_pos s z"
proof -
  assume st: "step s t (OpMove src dst) = Some z"
  from step_forms(10)[OF st] have "cap_move_op s src dst = Some z" by blast
  from move_frame[OF this] show ?thesis by (simp add: cap_frame_def sched_pos_def)
qed
lemma sp_delete: "step s t (OpDelete sl) = Some z ⟹ sched_pos s z"
proof -
  assume st: "step s t (OpDelete sl) = Some z"
  from step_forms(11)[OF st] have "cap_delete_op s sl = Some z" by blast
  from delete_frame[OF this] show ?thesis by (simp add: cap_frame_def sched_pos_def)
qed
lemma sp_revoke: "step s t (OpRevoke sl) = Some z ⟹ sched_pos s z"
proof -
  assume st: "step s t (OpRevoke sl) = Some z"
  from step_forms(12)[OF st] have "cap_revoke_op s sl = Some z" by blast
  from revoke_frame[OF this] show ?thesis by (simp add: cap_frame_def sched_pos_def)
qed
lemma sp_retype: "step s t (OpRetype us dst ty) = Some z ⟹ sched_pos s z"
proof -
  assume st: "step s t (OpRetype us dst ty) = Some z"
  from step_forms(13)[OF st] have op: "retype_op s us dst ty = Some z" by blast
  from retype_form[OF op] show ?thesis by (auto simp: sched_pos_def)
qed

section ‹Invariant›

lemma ni2_inv_unfold: "ni2_inv G idl s ⟹ ni_inv G idl s ∧ pas_cdt G s" by (simp add: ni2_inv_def)

lemma pas_cdt_of_ni_ev: "ni2_inv G idl s ⟹ pas_cdt G s" by (simp add: ni2_inv_def)

lemma ni2_inv_copy:
  assumes i: "ni2_inv G idl s" and au: "authorised G s t (OpCopy src dst rs b)" and st: "step s t (OpCopy src dst rs b) = Some z"
  shows "ni2_inv G idl z"
proof -
  have i1: "ni_inv G idl s" and P: "pas_cdt G s" using i by (simp_all add: ni2_inv_def)
  have R: "pas_refined G s" using i1 by (simp add: ni_inv_def)
  from step_forms(9)[OF st] have ics: "in_cspace s t src" and icd: "in_cspace s t dst" and op: "cap_derive_op s src dst rs b = Some z" by blast+
  show ?thesis using ni_inv_cap_plain[OF i1 au st derive_frame[OF op]] pas_cdt_derive[OF R P ics icd op] by (simp add: ni2_inv_def)
qed

lemma ni2_inv_move:
  assumes i: "ni2_inv G idl s" and au: "authorised G s t (OpMove src dst)" and st: "step s t (OpMove src dst) = Some z"
  shows "ni2_inv G idl z"
proof -
  have i1: "ni_inv G idl s" and P: "pas_cdt G s" using i by (simp_all add: ni2_inv_def)
  have R: "pas_refined G s" and ic: "inv_caps s" using i1 by (simp_all add: ni_inv_def)
  from step_forms(10)[OF st] have ics: "in_cspace s t src" and icd: "in_cspace s t dst" and op: "cap_move_op s src dst = Some z" by blast+
  show ?thesis using ni_inv_cap_plain[OF i1 au st move_frame[OF op]] pas_cdt_move[OF ic R P ics icd op] by (simp add: ni2_inv_def)
qed

lemma ni2_inv_delete:
  assumes i: "ni2_inv G idl s" and au: "authorised G s t (OpDelete sl)" and st: "step s t (OpDelete sl) = Some z"
  shows "ni2_inv G idl z"
proof -
  have i1: "ni_inv G idl s" and P: "pas_cdt G s" using i by (simp_all add: ni2_inv_def)
  from step_forms(11)[OF st] have op: "cap_delete_op s sl = Some z" by blast
  show ?thesis using ni_inv_cap_plain[OF i1 au st delete_frame[OF op]] pas_cdt_delete[OF P op] by (simp add: ni2_inv_def)
qed

lemma ni2_inv_revoke:
  assumes i: "ni2_inv G idl s" and au: "authorised G s t (OpRevoke sl)" and st: "step s t (OpRevoke sl) = Some z"
  shows "ni2_inv G idl z"
proof -
  have i1: "ni_inv G idl s" and P: "pas_cdt G s" using i by (simp_all add: ni2_inv_def)
  from step_forms(12)[OF st] have op: "cap_revoke_op s sl = Some z" by blast
  show ?thesis using ni_inv_cap_plain[OF i1 au st revoke_frame[OF op]] pas_cdt_revoke[OF P op] by (simp add: ni2_inv_def)
qed

lemma ni2_inv_retype:
  assumes i: "ni2_inv G idl s" and au: "authorised G s t (OpRetype us dst ty)" and cd: "lab G t = cur_dom s"
    and gt: "retype_gate G idl t us ty s" and st: "step s t (OpRetype us dst ty) = Some z"
  shows "ni2_inv G idl z"
proof -
  have i1: "ni_inv G idl s" and P: "pas_cdt G s" using i by (simp_all add: ni2_inv_def)
  have R: "pas_refined G s" using i1 by (simp add: ni_inv_def)
  from step_forms(13)[OF st] have ics: "in_cspace s t us" and icd: "in_cspace s t dst" and op: "retype_op s us dst ty = Some z" by blast+
  show ?thesis using ni_inv_retype[OF i1 au st cd gt] pas_cdt_retype[OF R P ics icd op] by (simp add: ni2_inv_def)
qed

section ‹Local respect and step consistency of the five gated operations›

text ‹Each lemma instantiates `capstep_lr` / `capstep_sc` with the per-operation local respect (`lr_*`) and
  transfer (`tr_*`) lemmas of Synthyrion_NICap2..5.›

lemma ni_eq_of_equiv: "ni_equiv G idl (Some l) s s' ⟹ ni_eq G idl l s s'" by (simp add: ni_equiv_def)

lemma lr_cap_copy:
  assumes i: "ni2_inv G idl s" and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G (λ_. True) s t (OpCopy src dst rs b))"
proof (rule capstep_lr[OF sp_copy _ nf])
  fix s1 l assume "¬ lflow G (lab G t) l" "step s t (OpCopy src dst rs b) = Some s1"
  then show "ni_eq G idl l s s1" using lr_copy[of G idl s t l] i by (simp add: ni2_inv_def)
qed

lemma lr_cap_move:
  assumes i: "ni2_inv G idl s" and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G (λ_. True) s t (OpMove src dst))"
proof (rule capstep_lr[OF sp_move _ nf])
  fix s1 l assume "¬ lflow G (lab G t) l" "step s t (OpMove src dst) = Some s1"
  then show "ni_eq G idl l s s1" using lr_move[of G idl s t l] i by (simp add: ni2_inv_def)
qed

lemma lr_cap_delete:
  assumes i: "ni2_inv G idl s" and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G (λ_. True) s t (OpDelete sl))"
proof (rule capstep_lr[OF sp_delete _ nf])
  fix s1 l assume "¬ lflow G (lab G t) l" "step s t (OpDelete sl) = Some s1"
  then show "ni_eq G idl l s s1" using lr_delete[of G idl s t l] i by (simp add: ni2_inv_def)
qed

lemma lr_cap_revoke:
  assumes i: "ni2_inv G idl s" and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G (λ_. True) s t (OpRevoke sl))"
proof (rule capstep_lr[OF sp_revoke _ nf])
  fix s1 l assume "¬ lflow G (lab G t) l" "step s t (OpRevoke sl) = Some s1"
  then show "ni_eq G idl l s s1" using lr_revoke[of G idl s t l] i by (simp add: ni2_inv_def)
qed

lemma lr_cap_retype:
  assumes i: "ni2_inv G idl s" and nf: "¬ dflow G (Some (lab G t)) u"
  shows "ni_equiv G idl u s (capstep G (retype_gate G idl t us ty) s t (OpRetype us dst ty))"
proof (rule capstep_lr[OF sp_retype _ nf])
  fix s1 l assume "¬ lflow G (lab G t) l" "step s t (OpRetype us dst ty) = Some s1"
  then show "ni_eq G idl l s s1" using lr_retype[of G idl s t l] i by (simp add: ni2_inv_def)
qed

lemma sc_cap_copy:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_equiv G idl (Some (lab G t)) s s'"
    and eu: "ni_equiv G idl u s s'"
  shows "ni_equiv G idl u (capstep G (λ_. True) s t (OpCopy src dst rs b)) (capstep G (λ_. True) s' t (OpCopy src dst rs b))"
proof -
  have e: "ni_eq G idl (lab G t) s s'" using ev by (simp add: ni_equiv_def)
  have j1: "ni_inv G idl s" and j2: "ni_inv G idl s'" using i1 i2 by (simp_all add: ni2_inv_def)
  show ?thesis
  proof (rule capstep_sc[OF e eu])
    show "authorised G s t (OpCopy src dst rs b) = authorised G s' t (OpCopy src dst rs b)" by (simp add: authorised_def)
  next
    fix a b' show "(λ_. True) s = (λ_. True) s'" by simp
  next
    fix l z assume h: "ni_eq G idl l s s'" "step s t (OpCopy src dst rs b) = Some z"
    show "∃z'. step s' t (OpCopy src dst rs b) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_copy[OF j1 j2 e h])
  next
    fix l z assume h: "ni_eq G idl l s' s" "step s' t (OpCopy src dst rs b) = Some z"
    show "∃z'. step s t (OpCopy src dst rs b) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_copy[OF j2 j1 ni_eq_sym[OF e] h])
  next
    fix z show "step s t (OpCopy src dst rs b) = Some z ⟹ sched_pos s z" by (rule sp_copy)
  next
    fix z show "step s' t (OpCopy src dst rs b) = Some z ⟹ sched_pos s' z" by (rule sp_copy)
  qed
qed

lemma sc_cap_move:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_equiv G idl (Some (lab G t)) s s'"
    and eu: "ni_equiv G idl u s s'"
  shows "ni_equiv G idl u (capstep G (λ_. True) s t (OpMove src dst)) (capstep G (λ_. True) s' t (OpMove src dst))"
proof -
  have e: "ni_eq G idl (lab G t) s s'" using ev by (simp add: ni_equiv_def)
  have j1: "ni_inv G idl s" and j2: "ni_inv G idl s'" using i1 i2 by (simp_all add: ni2_inv_def)
  show ?thesis
  proof (rule capstep_sc[OF e eu])
    show "authorised G s t (OpMove src dst) = authorised G s' t (OpMove src dst)" by (simp add: authorised_def)
  next
    fix a b' show "(λ_. True) s = (λ_. True) s'" by simp
  next
    fix l z assume h: "ni_eq G idl l s s'" "step s t (OpMove src dst) = Some z"
    show "∃z'. step s' t (OpMove src dst) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_move[OF j1 j2 e h])
  next
    fix l z assume h: "ni_eq G idl l s' s" "step s' t (OpMove src dst) = Some z"
    show "∃z'. step s t (OpMove src dst) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_move[OF j2 j1 ni_eq_sym[OF e] h])
  next
    fix z show "step s t (OpMove src dst) = Some z ⟹ sched_pos s z" by (rule sp_move)
  next
    fix z show "step s' t (OpMove src dst) = Some z ⟹ sched_pos s' z" by (rule sp_move)
  qed
qed

lemma sc_cap_delete:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_equiv G idl (Some (lab G t)) s s'"
    and eu: "ni_equiv G idl u s s'"
  shows "ni_equiv G idl u (capstep G (λ_. True) s t (OpDelete sl)) (capstep G (λ_. True) s' t (OpDelete sl))"
proof -
  have e: "ni_eq G idl (lab G t) s s'" using ev by (simp add: ni_equiv_def)
  have j1: "ni_inv G idl s" and j2: "ni_inv G idl s'" using i1 i2 by (simp_all add: ni2_inv_def)
  show ?thesis
  proof (rule capstep_sc[OF e eu])
    show "authorised G s t (OpDelete sl) = authorised G s' t (OpDelete sl)" by (simp add: authorised_def)
  next
    fix a b' show "(λ_. True) s = (λ_. True) s'" by simp
  next
    fix l z assume h: "ni_eq G idl l s s'" "step s t (OpDelete sl) = Some z"
    show "∃z'. step s' t (OpDelete sl) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_delete[OF j1 j2 e h])
  next
    fix l z assume h: "ni_eq G idl l s' s" "step s' t (OpDelete sl) = Some z"
    show "∃z'. step s t (OpDelete sl) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_delete[OF j2 j1 ni_eq_sym[OF e] h])
  next
    fix z show "step s t (OpDelete sl) = Some z ⟹ sched_pos s z" by (rule sp_delete)
  next
    fix z show "step s' t (OpDelete sl) = Some z ⟹ sched_pos s' z" by (rule sp_delete)
  qed
qed

lemma sc_cap_revoke:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_equiv G idl (Some (lab G t)) s s'"
    and eu: "ni_equiv G idl u s s'"
  shows "ni_equiv G idl u (capstep G (λ_. True) s t (OpRevoke sl)) (capstep G (λ_. True) s' t (OpRevoke sl))"
proof -
  have e: "ni_eq G idl (lab G t) s s'" using ev by (simp add: ni_equiv_def)
  have j1: "ni_inv G idl s" and j2: "ni_inv G idl s'" and P: "pas_cdt G s" and P': "pas_cdt G s'" using i1 i2 by (simp_all add: ni2_inv_def)
  show ?thesis
  proof (rule capstep_sc[OF e eu])
    show "authorised G s t (OpRevoke sl) = authorised G s' t (OpRevoke sl)" by (simp add: authorised_def)
  next
    fix a b' show "(λ_. True) s = (λ_. True) s'" by simp
  next
    fix l z assume h: "ni_eq G idl l s s'" "step s t (OpRevoke sl) = Some z"
    show "∃z'. step s' t (OpRevoke sl) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_revoke[OF j1 j2 P P' e h])
  next
    fix l z assume h: "ni_eq G idl l s' s" "step s' t (OpRevoke sl) = Some z"
    show "∃z'. step s t (OpRevoke sl) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_revoke[OF j2 j1 P' P ni_eq_sym[OF e] h])
  next
    fix z show "step s t (OpRevoke sl) = Some z ⟹ sched_pos s z" by (rule sp_revoke)
  next
    fix z show "step s' t (OpRevoke sl) = Some z ⟹ sched_pos s' z" by (rule sp_revoke)
  qed
qed

lemma sc_cap_retype:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'" and ev: "ni_equiv G idl (Some (lab G t)) s s'"
    and eu: "ni_equiv G idl u s s'"
  shows "ni_equiv G idl u (capstep G (retype_gate G idl t us ty) s t (OpRetype us dst ty))
                          (capstep G (retype_gate G idl t us ty) s' t (OpRetype us dst ty))"
proof -
  have e: "ni_eq G idl (lab G t) s s'" using ev by (simp add: ni_equiv_def)
  have j1: "ni_inv G idl s" and j2: "ni_inv G idl s'" using i1 i2 by (simp_all add: ni2_inv_def)
  show ?thesis
  proof (rule capstep_sc[OF e eu])
    show "authorised G s t (OpRetype us dst ty) = authorised G s' t (OpRetype us dst ty)" by (simp add: authorised_def)
  next
    fix a b'
    assume a: "step s t (OpRetype us dst ty) = Some a"
    from cap_step_guard[OF a] have cs: "cur s = t" and ts: "tstate s t = Some Running" by blast+
    from step_forms(13)[OF a] have ics: "in_cspace s t us" by blast
    from guard_transfer[OF j1 j2 e cs ts ics] have "caps s' us = caps s us" by blast
    then show "retype_gate G idl t us ty s = retype_gate G idl t us ty s'" by (simp add: retype_gate_def)
  next
    fix l z assume h: "ni_eq G idl l s s'" "step s t (OpRetype us dst ty) = Some z"
    show "∃z'. step s' t (OpRetype us dst ty) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_retype[OF j1 j2 e h])
  next
    fix l z assume h: "ni_eq G idl l s' s" "step s' t (OpRetype us dst ty) = Some z"
    show "∃z'. step s t (OpRetype us dst ty) = Some z' ∧ ni_eq G idl l z z'" by (rule tr_retype[OF j2 j1 ni_eq_sym[OF e] h])
  next
    fix z show "step s t (OpRetype us dst ty) = Some z ⟹ sched_pos s z" by (rule sp_retype)
  next
    fix z show "step s' t (OpRetype us dst ty) = Some z ⟹ sched_pos s' z" by (rule sp_retype)
  qed
qed

section ‹The extended system›

datatype niact2 = NA niact
  | NCopy oid slot slot "right set" "badge option"
  | NMove oid slot slot
  | NDelete oid slot
  | NRevoke oid slot
  | NRetype oid slot slot otype

definition ni2_step :: "aag ⇒ oid ⇒ kstate ⇒ niact2 ⇒ kstate" where
  "ni2_step G idl s a ≡ (case a of
       NA b ⇒ ni_step G idl s b
     | NCopy t src dst rs b ⇒ capstep G (λ_. True) s t (OpCopy src dst rs b)
     | NMove t src dst ⇒ capstep G (λ_. True) s t (OpMove src dst)
     | NDelete t sl ⇒ capstep G (λ_. True) s t (OpDelete sl)
     | NRevoke t sl ⇒ capstep G (λ_. True) s t (OpRevoke sl)
     | NRetype t us dst ty ⇒ capstep G (retype_gate G idl t us ty) s t (OpRetype us dst ty))"

definition ni2_dom :: "aag ⇒ niact2 ⇒ nat option" where
  "ni2_dom G a ≡ (case a of
       NA b ⇒ ni_dom G b
     | NCopy t _ _ _ _ ⇒ Some (lab G t) | NMove t _ _ ⇒ Some (lab G t) | NDelete t _ ⇒ Some (lab G t)
     | NRevoke t _ ⇒ Some (lab G t) | NRetype t _ _ _ ⇒ Some (lab G t))"

lemma ni2_inv_capstep_gen:
  assumes i: "ni2_inv G idl s"
    and ok: "⋀z. lab G t = cur_dom s ⟹ authorised G s t op ⟹ gate s ⟹ step s t op = Some z ⟹ ni2_inv G idl z"
  shows "ni2_inv G idl (capstep G gate s t op)"
proof (cases "lab G t = cur_dom s ∧ authorised G s t op ∧ gate s")
  case False then show ?thesis using i by (simp only: capstep_off[of G t _ op gate, OF False])
next
  case True
  show ?thesis
  proof (cases "step s t op")
    case None then show ?thesis using i by (simp only: capstep_none[of G t _ op gate, OF True None])
  next
    case (Some z) then show ?thesis using ok[of z] True by (simp only: capstep_some[of G t _ op gate, OF True Some])
  qed
qed

lemma ni2_inv_step:
  assumes i: "ni2_inv G idl s" shows "ni2_inv G idl (ni2_step G idl s a)"
proof (cases a)
  case (NA b)
  have "ni_inv G idl (ni_step G idl s b)" using i ni_inv_step by (simp add: ni2_inv_def)
  moreover have "pas_cdt G (ni_step G idl s b)" using i ni_step_cdt[of G idl s b] by (simp add: ni2_inv_def pas_cdt_def)
  ultimately show ?thesis using NA by (simp add: ni2_step_def ni2_inv_def)
next
  case (NCopy t src dst rs b)
  show ?thesis unfolding NCopy ni2_step_def niact2.case
    by (rule ni2_inv_capstep_gen[OF i]) (use ni2_inv_copy[OF i] in blast)
next
  case (NMove t src dst)
  show ?thesis unfolding NMove ni2_step_def niact2.case
    by (rule ni2_inv_capstep_gen[OF i]) (use ni2_inv_move[OF i] in blast)
next
  case (NDelete t sl)
  show ?thesis unfolding NDelete ni2_step_def niact2.case
    by (rule ni2_inv_capstep_gen[OF i]) (use ni2_inv_delete[OF i] in blast)
next
  case (NRevoke t sl)
  show ?thesis unfolding NRevoke ni2_step_def niact2.case
    by (rule ni2_inv_capstep_gen[OF i]) (use ni2_inv_revoke[OF i] in blast)
next
  case (NRetype t us dst ty)
  show ?thesis unfolding NRetype ni2_step_def niact2.case
    by (rule ni2_inv_capstep_gen[OF i]) (use ni2_inv_retype[OF i] in blast)
qed
interpretation ni2: unwinding_inv "ni2_step G idl" "ni2_dom G" "dflow G" "ni_equiv G idl" "ni2_inv G idl"
proof
  fix d show "dflow G d d" by (rule dflow_refl)
next
  fix d1 d2 d3 show "dflow G d1 d2 ⟹ dflow G d2 d3 ⟹ dflow G d1 d3" by (rule dflow_trans)
next
  fix u s show "ni_equiv G idl u s s" by (rule ni_equiv_refl)
next
  fix u s t show "ni_equiv G idl u s t ⟹ ni_equiv G idl u t s" by (rule ni_equiv_sym)
next
  fix u s t r show "ni_equiv G idl u s t ⟹ ni_equiv G idl u t r ⟹ ni_equiv G idl u s r" by (rule ni_equiv_trans)
next
  fix s a show "ni2_inv G idl s ⟹ ni2_inv G idl (ni2_step G idl s a)" by (rule ni2_inv_step)
next
  fix s a u
  assume i: "ni2_inv G idl s" and nf: "¬ dflow G (ni2_dom G a) u"
  have i1: "ni_inv G idl s" using i by (simp add: ni2_inv_def)
  show "ni_equiv G idl u s (ni2_step G idl s a)"
  proof (cases a)
    case (NA b) then show ?thesis using ni.local_respect[OF i1, of b u] nf by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NCopy t src dst rs b) then show ?thesis using lr_cap_copy[OF i, of t u src dst rs b] nf by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NMove t src dst) then show ?thesis using lr_cap_move[OF i, of t u src dst] nf by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NDelete t sl) then show ?thesis using lr_cap_delete[OF i, of t u sl] nf by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NRevoke t sl) then show ?thesis using lr_cap_revoke[OF i, of t u sl] nf by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NRetype t us dst ty) then show ?thesis using lr_cap_retype[OF i, of t u us ty dst] nf by (simp add: ni2_step_def ni2_dom_def)
  qed
next
  fix s s' a u
  assume i1: "ni2_inv G idl s" and i2: "ni2_inv G idl s'"
    and ea: "ni_equiv G idl (ni2_dom G a) s s'" and eu: "ni_equiv G idl u s s'"
  have j1: "ni_inv G idl s" and j2: "ni_inv G idl s'" using i1 i2 by (simp_all add: ni2_inv_def)
  show "ni_equiv G idl u (ni2_step G idl s a) (ni2_step G idl s' a)"
  proof (cases a)
    case (NA b) then show ?thesis using ni.step_consistency[OF j1 j2, of b u] ea eu by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NCopy t src dst rs b) then show ?thesis using sc_cap_copy[OF i1 i2, of t u src dst rs b] ea eu by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NMove t src dst) then show ?thesis using sc_cap_move[OF i1 i2, of t u src dst] ea eu by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NDelete t sl) then show ?thesis using sc_cap_delete[OF i1 i2, of t u sl] ea eu by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NRevoke t sl) then show ?thesis using sc_cap_revoke[OF i1 i2, of t u sl] ea eu by (simp add: ni2_step_def ni2_dom_def)
  next
    case (NRetype t us dst ty) then show ?thesis using sc_cap_retype[OF i1 i2, of t u us ty dst] ea eu by (simp add: ni2_step_def ni2_dom_def)
  qed
qed

section ‹The theorem›

text ‹Run any sequence of kernel ticks, thread-scheduler decisions, signals, sends, receives, waits and
  the five capability operations (copy/mint, move, delete, revoke, retype); remove every action whose
  domain may not flow to u.  If the two start states satisfy the invariant (capability-valid,
  policy-refined, CDT-edge-refined, running thread in the running domain) and look the same to every
  domain that may flow to u, domain u cannot tell the two runs apart.  Not covered: fault, restart,
  IRQ binding, VCPU binding, set-priority (outside this system), timing channels (TIME-PROT-1),
  declassification (the flow policy is transitive).›
theorem kernel_noninterference2:
  assumes i1: "ni2_inv G idl s" and i2: "ni2_inv G idl t"
    and H: "∀v. dflow G v u ⟶ ni_equiv G idl v s t"
  shows "ni_equiv G idl u (ni2.run G idl s as) (ni2.run G idl t (ni2.purge G u as))"
  by (rule ni2.noninterference[OF i1 i2 H])

end

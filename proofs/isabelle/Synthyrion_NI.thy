(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: kernel non-interference for the domain scheduler, the thread
   scheduler, asynchronous signals and synchronous IPC (send, receive, wait).  The pieces
   (local respect, step consistency, invariant preservation) are in Synthyrion_NISched2,
   Synthyrion_NISignal2, Synthyrion_NIIpc2, Synthyrion_NIIpc3; here they are assembled into an instance of the
   unwinding theorem (Synthyrion_RushbyInv).  NOT yet in the system: fault, restart, IRQ, VCPU and
   every capability operation. *)
theory Synthyrion_NI
  imports Synthyrion_NIIpc3
begin

section ‹Scheduler position is never changed by user actions›

lemma ni_step_sched_fields:
  assumes nt: "a ≠ NTick"
  shows "cur_dom (ni_step G idl s a) = cur_dom s" "dom_sched (ni_step G idl s a) = dom_sched s"
        "dom_idx (ni_step G idl s a) = dom_idx s" "dom_left (ni_step G idl s a) = dom_left s"
proof -
  have "cur_dom (ni_step G idl s a) = cur_dom s ∧ dom_sched (ni_step G idl s a) = dom_sched s
        ∧ dom_idx (ni_step G idl s a) = dom_idx s ∧ dom_left (ni_step G idl s a) = dom_left s"
  proof (cases a)
    case NTick with nt show ?thesis by simp
  next
    case (NSched t) then show ?thesis by (auto simp: ni_step_def)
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
  then show "cur_dom (ni_step G idl s a) = cur_dom s" "dom_sched (ni_step G idl s a) = dom_sched s"
    "dom_idx (ni_step G idl s a) = dom_idx s" "dom_left (ni_step G idl s a) = dom_left s" by blast+
qed

lemma sched_pos_self:
  assumes nt: "a ≠ NTick" shows "sched_pos s (ni_step G idl s a)"
  using ni_step_sched_fields[OF nt] by (simp add: sched_pos_def)

lemma sched_pos_ni_step:
  assumes sp: "sched_pos s s'" and nt: "a ≠ NTick"
  shows "sched_pos (ni_step G idl s a) (ni_step G idl s' a)"
  using sp ni_step_sched_fields[OF nt, of G idl s] ni_step_sched_fields[OF nt, of G idl s'] by (simp add: sched_pos_def)

lemma sched_pos_ni_tick:
  assumes sp: "sched_pos s s'" shows "sched_pos (ni_tick idl s) (ni_tick idl s')"
proof -
  have a: "sched_pos (dom_advance s) (dom_advance s')" by (rule dom_advance_sched_pos[OF sp])
  have ag: "(cur_dom (dom_advance s) ≠ cur_dom s) = (cur_dom (dom_advance s') ≠ cur_dom s')" by (rule dom_advance_pos_agree[OF sp])
  show ?thesis
    using a ag by (auto simp: ni_tick_def Let_def sched_pos_def)
qed

section ‹Invariant preservation›

lemma ni_inv_step_gen:
  assumes inv: "ni_inv G idl s" and ok: "⋀s1. st = Some s1 ⟹ ni_inv G idl s1"
  shows "ni_inv G idl (case st of Some s' ⇒ s' | None ⇒ s)"
  using inv ok by (cases st) auto

lemma ni_inv_step:
  assumes inv: "ni_inv G idl s" shows "ni_inv G idl (ni_step G idl s a)"
proof (cases a)
  case NTick then show ?thesis using ni_inv_tick[OF inv] by (simp add: ni_step_def)
next
  case (NSched t)
  show ?thesis
  proof (cases "lab G t = cur_dom s ∧ sched_choice s t")
    case True then show ?thesis using ni_inv_sched[OF inv] NSched by (simp add: ni_step_def)
  next
    case False
    then have "ni_step G idl s a = s" using NSched by (auto simp: ni_step_def split: if_splits)
    then show ?thesis using inv by simp
  qed
next
  case (NSignal t sl)
  show ?thesis
  proof (cases "lab G t = cur_dom s")
    case True
    then show ?thesis using NSignal ni_inv_step_gen[OF inv, of "step s t (OpSignal sl)"] ni_inv_signal[OF inv]
      by (simp add: ni_step_def)
  next
    case False then show ?thesis using NSignal inv by (simp add: ni_step_def)
  qed
next
  case (NSend t sl m)
  show ?thesis
  proof (cases "lab G t = cur_dom s")
    case True
    then show ?thesis using NSend ni_inv_step_gen[OF inv, of "step s t (OpSend sl m)"] ni_inv_send[OF inv]
      by (simp add: ni_step_def)
  next
    case False then show ?thesis using NSend inv by (simp add: ni_step_def)
  qed
next
  case (NRecv t sl)
  show ?thesis
  proof (cases "lab G t = cur_dom s")
    case True
    then show ?thesis using NRecv ni_inv_step_gen[OF inv, of "step s t (OpRecv sl)"] ni_inv_recv[OF inv]
      by (simp add: ni_step_def)
  next
    case False then show ?thesis using NRecv inv by (simp add: ni_step_def)
  qed
next
  case (NWait t sl)
  show ?thesis
  proof (cases "lab G t = cur_dom s")
    case True
    then show ?thesis using NWait ni_inv_step_gen[OF inv, of "step s t (OpWait sl)"] ni_inv_wait[OF inv]
      by (simp add: ni_step_def)
  next
    case False then show ?thesis using NWait inv by (simp add: ni_step_def)
  qed
qed

section ‹The instance›

lemma nf_label:
  "¬ dflow G (ni_dom G a) (Some l) ⟹ ∃t. ni_dom G a = Some (lab G t) ∧ ¬ lflow G (lab G t) l"
  by (cases a) (auto simp: ni_dom_def dflow_def)

interpretation ni: unwinding_inv "ni_step G idl" "ni_dom G" "dflow G" "ni_equiv G idl" "ni_inv G idl"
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
  fix s a show "ni_inv G idl s ⟹ ni_inv G idl (ni_step G idl s a)" by (rule ni_inv_step)
next
  fix s a u
  assume inv: "ni_inv G idl s" and nf: "¬ dflow G (ni_dom G a) u"
  show "ni_equiv G idl u s (ni_step G idl s a)"
  proof (cases a)
    case NTick then show ?thesis using nf by (simp add: ni_dom_def dflow_def)
  next
    case (NSched t)
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_self[of a s G idl] NSched by (simp add: ni_equiv_def)
    next
      case (Some l)
      from nf NSched Some have "¬ lflow G (lab G t) l" by (simp add: ni_dom_def dflow_def)
      then show ?thesis using local_respect_sched[OF inv] NSched Some by (simp add: ni_equiv_def)
    qed
  next
    case (NSignal t sl)
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_self[of a s G idl] NSignal by (simp add: ni_equiv_def)
    next
      case (Some l)
      from nf NSignal Some have "¬ lflow G (lab G t) l" by (simp add: ni_dom_def dflow_def)
      then show ?thesis using local_respect_signal[OF inv] NSignal Some by (simp add: ni_equiv_def)
    qed
  next
    case (NSend t sl m)
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_self[of a s G idl] NSend by (simp add: ni_equiv_def)
    next
      case (Some l)
      from nf NSend Some have "¬ lflow G (lab G t) l" by (simp add: ni_dom_def dflow_def)
      then show ?thesis using local_respect_send[OF inv] NSend Some by (simp add: ni_equiv_def)
    qed
  next
    case (NRecv t sl)
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_self[of a s G idl] NRecv by (simp add: ni_equiv_def)
    next
      case (Some l)
      from nf NRecv Some have "¬ lflow G (lab G t) l" by (simp add: ni_dom_def dflow_def)
      then show ?thesis using local_respect_recv[OF inv] NRecv Some by (simp add: ni_equiv_def)
    qed
  next
    case (NWait t sl)
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_self[of a s G idl] NWait by (simp add: ni_equiv_def)
    next
      case (Some l)
      from nf NWait Some have "¬ lflow G (lab G t) l" by (simp add: ni_dom_def dflow_def)
      then show ?thesis using local_respect_wait[OF inv] NWait Some by (simp add: ni_equiv_def)
    qed
  qed
next
  fix s s' a u
  assume i1: "ni_inv G idl s" and i2: "ni_inv G idl s'"
    and ea: "ni_equiv G idl (ni_dom G a) s s'" and eu: "ni_equiv G idl u s s'"
  show "ni_equiv G idl u (ni_step G idl s a) (ni_step G idl s' a)"
  proof (cases a)
    case NTick
    have sp: "sched_pos s s'" using ea NTick by (simp add: ni_dom_def ni_equiv_def)
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_ni_tick[OF sp] NTick by (simp add: ni_equiv_def ni_step_def)
    next
      case (Some l)
      have "ni_eq G idl l s s'" using eu Some by (simp add: ni_equiv_def)
      then show ?thesis using step_consistency_tick[OF i1 i2 sp] NTick Some by (simp add: ni_equiv_def ni_step_def)
    qed
  next
    case (NSched t)
    have ev: "ni_eq G idl (lab G t) s s'" using ea NSched by (simp add: ni_dom_def ni_equiv_def)
    have sp: "sched_pos s s'" using ev unfolding ni_eq_def by blast
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_ni_step[OF sp, of a G idl] NSched by (simp add: ni_equiv_def)
    next
      case (Some l)
      have "ni_eq G idl l s s'" using eu Some by (simp add: ni_equiv_def)
      then show ?thesis using step_consistency_sched[OF i1 i2 ev] NSched Some by (simp add: ni_equiv_def)
    qed
  next
    case (NSignal t sl)
    have ev: "ni_eq G idl (lab G t) s s'" using ea NSignal by (simp add: ni_dom_def ni_equiv_def)
    have sp: "sched_pos s s'" using ev unfolding ni_eq_def by blast
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_ni_step[OF sp, of a G idl] NSignal by (simp add: ni_equiv_def)
    next
      case (Some l)
      have "ni_eq G idl l s s'" using eu Some by (simp add: ni_equiv_def)
      then show ?thesis using step_consistency_signal[OF i1 i2 ev] NSignal Some by (simp add: ni_equiv_def)
    qed
  next
    case (NSend t sl m)
    have ev: "ni_eq G idl (lab G t) s s'" using ea NSend by (simp add: ni_dom_def ni_equiv_def)
    have sp: "sched_pos s s'" using ev unfolding ni_eq_def by blast
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_ni_step[OF sp, of a G idl] NSend by (simp add: ni_equiv_def)
    next
      case (Some l)
      have "ni_eq G idl l s s'" using eu Some by (simp add: ni_equiv_def)
      then show ?thesis using step_consistency_send[OF i1 i2 ev] NSend Some by (simp add: ni_equiv_def)
    qed
  next
    case (NRecv t sl)
    have ev: "ni_eq G idl (lab G t) s s'" using ea NRecv by (simp add: ni_dom_def ni_equiv_def)
    have sp: "sched_pos s s'" using ev unfolding ni_eq_def by blast
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_ni_step[OF sp, of a G idl] NRecv by (simp add: ni_equiv_def)
    next
      case (Some l)
      have "ni_eq G idl l s s'" using eu Some by (simp add: ni_equiv_def)
      then show ?thesis using step_consistency_recv[OF i1 i2 ev] NRecv Some by (simp add: ni_equiv_def)
    qed
  next
    case (NWait t sl)
    have ev: "ni_eq G idl (lab G t) s s'" using ea NWait by (simp add: ni_dom_def ni_equiv_def)
    have sp: "sched_pos s s'" using ev unfolding ni_eq_def by blast
    show ?thesis
    proof (cases u)
      case None then show ?thesis using sched_pos_ni_step[OF sp, of a G idl] NWait by (simp add: ni_equiv_def)
    next
      case (Some l)
      have "ni_eq G idl l s s'" using eu Some by (simp add: ni_equiv_def)
      then show ?thesis using step_consistency_wait[OF i1 i2 ev] NWait Some by (simp add: ni_equiv_def)
    qed
  qed
qed

section ‹The theorem›

text ‹Run any sequence of kernel ticks, thread-scheduler decisions, signals, sends, receives and waits;
  then remove every action whose domain may not flow to u.  If the two start states look the same to
  every domain that may flow to u, domain u cannot tell the two runs apart.  The start states must
  satisfy the invariant (a capability-valid, policy-refined state in which the current thread is the
  idle thread or belongs to the current domain).  Not yet covered: fault, restart, IRQ, VCPU and the
  capability operations.›
theorem kernel_noninterference:
  assumes i1: "ni_inv G idl s" and i2: "ni_inv G idl t"
    and H: "∀v. dflow G v u ⟶ ni_equiv G idl v s t"
  shows "ni_equiv G idl u (ni.run G idl s as) (ni.run G idl t (ni.purge G u as))"
  by (rule ni.noninterference[OF i1 i2 H])

end

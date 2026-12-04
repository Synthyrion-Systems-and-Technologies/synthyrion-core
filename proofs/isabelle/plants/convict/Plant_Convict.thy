(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS that must be CONVICTED.  Each section defines a deliberately broken variant of an
   operation (or a broken policy / scheduler) and PROVES that it violates the property the
   real operation is proved to keep.  This session must build green: it shows the properties
   have teeth.  The sessions SYNTHYRION_Plant_*_Attempt in plants/ try to re-prove the real property
   for the broken variant and must FAIL. *)
theory Plant_Convict
  imports SYNTHYRION_Core.Synthyrion_NIExample SYNTHYRION_Core.Synthyrion_IpcInv3
begin

section ‹Plant 1: copy that escalates rights (A5, capability derivation)›

definition bad_derive :: "cap ⇒ right set ⇒ badge option ⇒ cap option" where
  "bad_derive c rs b ≡ (case c of EndpointCap p bd r ⇒ Some (EndpointCap p bd rs) | _ ⇒ derive_cap c rs b)"

lemma plant_derive_convicted:
  "∃c'. bad_derive (EndpointCap p bd {Read}) {Read, Write} None = Some c'
        ∧ ¬ (cap_auth c' ⊆ cap_auth (EndpointCap p bd {Read}))"
  by (simp add: bad_derive_def)

section ‹Plant 2: retype that forgets to advance the watermark (inv_caps)›

definition bad_retype :: "kstate ⇒ slot ⇒ slot ⇒ otype ⇒ kstate option" where
  "bad_retype s us dst ty ≡
     (case caps s us of
        UntypedCap b sz fr ⇒
          if otype_wf ty ∧ empty_slot s dst ∧ fr + otype_size ty ≤ sz then
            Some ((new_obj s (b + fr) ty)⦇ caps := (caps s)(dst := new_cap (b + fr) ty),
                                          cdt := (cdt s)(dst ↦ us) ⦈)
          else None
      | _ ⇒ None)"

lemma plant_retype_convicted:
  assumes op: "bad_retype s us dst TcbObj = Some s'"
  shows "¬ inv_caps s'"
proof
  assume inv: "inv_caps s'"
  from op obtain b sz fr where usc: "caps s us = UntypedCap b sz fr" and emp: "empty_slot s dst"
    and fit: "fr + 1 ≤ sz"
    and s': "s' = (new_obj s (b + fr) TcbObj)⦇ caps := (caps s)(dst := new_cap (b + fr) TcbObj), cdt := (cdt s)(dst ↦ us) ⦈"
    unfolding bad_retype_def by (auto split: cap.splits if_splits)
  from emp have "caps s dst = NullCap" by (simp add: empty_slot_def)
  with usc have ne: "us ≠ dst" by auto
  have c': "caps s' us = UntypedCap b sz fr" using usc ne by (simp add: s')
  have fr_in: "b + fr ∈ free_range b sz fr" using fit by (simp add: free_range_def)
  have "obj_exists s' (b + fr)" by (simp add: s' new_obj_def obj_exists_def)
  with inv_capsD(5)[OF inv c' fr_in] show False by blast
qed

section ‹Plant 3: an operation that rewrites any thread's TCB (A5, integrity)›

definition bad_op :: "kstate ⇒ oid ⇒ kstate" where
  "bad_op s x ≡ s⦇ tcbs := (tcbs s)(x ↦ default_tcb) ⦈"

lemma plant_integrity_convicted:
  "pas_refined G_ex (init_state d_ex) ∧ ¬ integrity G_ex (lab G_ex 11) (init_state d_ex) (bad_op (init_state d_ex) 21)"
proof (intro conjI)
  show "pas_refined G_ex (init_state d_ex)" using boot_example by blast
next
  show "¬ integrity G_ex (lab G_ex 11) (init_state d_ex) (bad_op (init_state d_ex) 21)"
  proof
    assume h: "integrity G_ex (lab G_ex 11) (init_state d_ex) (bad_op (init_state d_ex) 21)"
    have ne: "tcbs (init_state d_ex) 21 ≠ tcbs (bad_op (init_state d_ex) 21) 21"
      by (simp add: bad_op_def init_state_def d_ex_def default_tcb_def)
    from h ne have "tcb_integrity G_ex (lab G_ex 11) (init_state d_ex) (bad_op (init_state d_ex) 21) 21"
      unfolding integrity_def by blast
    then show False
      by (auto simp: tcb_integrity_def ipc_only_def bad_op_def init_state_def d_ex_def default_tcb_def)
  qed
qed

section ‹Plant 4: scheduler without the maximality condition (SCHED-PRIO-1)›

definition sched_choice_bad :: "kstate ⇒ oid ⇒ bool" where
  "sched_choice_bad s t ≡ ∃tc. tcbs s t = Some tc ∧ runnable s t ∧ tcb_dom tc = cur_dom s"

lemma plant_sched_convicted:
  "∃s t t' tc tc'. sched_choice_bad s t ∧ tcbs s t = Some tc ∧ tcbs s t' = Some tc' ∧ runnable s t'
      ∧ tcb_dom tc' = cur_dom s ∧ ¬ (tier (tcb_class tc') ≤ tier (tcb_class tc))"
proof -
  let ?lo = "default_tcb⦇ tcb_state := Ready, tcb_class := StrideClass ⦈"
  let ?hi = "default_tcb⦇ tcb_state := Ready, tcb_class := RtClass ⦈"
  let ?s = "(init_state d_ex)⦇ tcbs := (λx. if x = 1 then Some ?lo else if x = 2 then Some ?hi else None), cur_dom := 0 ⦈"
  show ?thesis
    apply (rule exI[where x="?s"], rule exI[where x=1], rule exI[where x=2],
           rule exI[where x="?lo"], rule exI[where x="?hi"])
    by (simp add: sched_choice_bad_def runnable_def default_tcb_def)
qed

section ‹Plant 5: unwinding with a leaking step (A6)›

datatype act = Leak | Noop

fun leak_step :: "nat × nat ⇒ act ⇒ nat × nat" where
  "leak_step (p, h) Leak = (h, h)"
| "leak_step s Noop = s"

text ‹Low observes the first component; High the whole state; low may flow to high only.
  The Leak action (a High action) copies the secret into the low component, so
  local respect is false: the witness state below is a counterexample.›
lemma plant_leak_convicted:
  "fst (leak_step (0, 1) Leak) ≠ fst (0::nat, 1::nat)" by simp

section ‹Plant 6: a domain tick that does not park the outgoing thread (A6)›

text ‹At a domain switch the real tick yields the outgoing thread and parks `cur` on the idle thread;
  without that, the new domain's scheduler would act on the old domain's thread.  The scheduler
  invariant of the non-interference theorem is then not preserved.›
definition bad_tick :: "kstate ⇒ kstate" where
  "bad_tick s ≡ dom_advance s"

lemma plant_tick_convicted:
  "∃s. ni_inv G_ex 99 s ∧ ¬ ni_inv G_ex 99 (bad_tick s)"
proof -
  let ?s = "(init_state d_ex)⦇ cur := 11, dom_left := 1 ⦈"
  have "ni_inv G_ex 99 ?s"
  proof (rule ni_inv_of_tcb_update[OF boot_ni_inv])
    show "caps ?s = caps (init_state d_ex)" "cdt ?s = cdt (init_state d_ex)" "cnodes ?s = cnodes (init_state d_ex)"
      "eps ?s = eps (init_state d_ex)" "ntfns ?s = ntfns (init_state d_ex)" "vcpus ?s = vcpus (init_state d_ex)"
      "irq_ntfn ?s = irq_ntfn (init_state d_ex)" by simp_all
  next
    fix x show "(tcbs ?s x = None) = (tcbs (init_state d_ex) x = None)" by simp
  next
    fix x tc assume "tcbs ?s x = Some tc" then show "∃tc0. tcbs (init_state d_ex) x = Some tc0 ∧ tcb_croot tc = tcb_croot tc0 ∧ tcb_dom tc = tcb_dom tc0" by auto
  next
    show "cur ?s = 99 ∨ lab G_ex (cur ?s) = cur_dom ?s" by (simp add: init_state_def d_ex_def)
  qed
  moreover have "¬ ni_inv G_ex 99 (bad_tick ?s)"
    by (simp add: ni_inv_def bad_tick_def dom_advance_def Let_def init_state_def d_ex_def)
  ultimately show ?thesis by blast
qed

section ‹Plant 7: a send that queues the sender without blocking it (IPC queue invariant)›

definition bad_send_nostate :: "kstate ⇒ oid ⇒ oid ⇒ kstate" where
  "bad_send_nostate s t e ≡ s⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈"

lemma plant_ipcinv_convicted:
  "∃s. inv_ipc s ∧ ¬ inv_ipc (bad_send_nostate s 11 30)"
proof -
  let ?s = "(init_state d_ex)⦇ tcbs := (tcbs (init_state d_ex))(11 ↦ default_tcb⦇ tcb_state := Running ⦈) ⦈"
  have "inv_ipc ?s"
    by (simp add: inv_ipc_def inv_abs_def sendq_def recvq_def ntfq_def init_state_def d_ex_def)
  moreover have "¬ inv_ipc (bad_send_nostate ?s 11 30)"
  proof
    assume h: "inv_ipc (bad_send_nostate ?s 11 30)"
    have "11 ∈ set (sendq (bad_send_nostate ?s 11 30) 30)"
      by (simp add: bad_send_nostate_def sendq_def init_state_def d_ex_def)
    from inv_absD(2)[OF h[unfolded inv_ipc_def] this] show False
      by (simp add: bad_send_nostate_def tstate_def init_state_def d_ex_def)
  qed
  ultimately show ?thesis by blast
qed

end

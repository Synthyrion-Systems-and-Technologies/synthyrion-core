(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core abstract specification, part 6: endpoints and notifications
   (synchronous IPC and asynchronous signals), faults, IRQs and the minimal VCPU object.
   Capability transfer in messages and reply capabilities are NOT yet modelled (disclosed):
   a message is one abstract word plus the badge. *)
theory Synthyrion_Ipc
  imports Synthyrion_Sched
begin

section ‹Helpers›

definition wake :: "kstate ⇒ oid ⇒ nat ⇒ badge ⇒ kstate" where
  "wake s t m bd ≡ (case tcbs s t of
      None ⇒ s
    | Some tc ⇒ s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := Ready, tcb_msg := m, tcb_badge := bd ⦈) ⦈)"

definition block :: "kstate ⇒ oid ⇒ thread_state ⇒ nat ⇒ badge ⇒ kstate" where
  "block s t st m bd ≡ (case tcbs s t of
      None ⇒ s
    | Some tc ⇒ s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := st, tcb_msg := m, tcb_badge := bd ⦈) ⦈)"

definition take_msg :: "kstate ⇒ oid ⇒ nat ⇒ badge ⇒ kstate" where
  "take_msg s t m bd ≡ (case tcbs s t of
      None ⇒ s
    | Some tc ⇒ s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_msg := m, tcb_badge := bd ⦈) ⦈)"

definition sendq :: "kstate ⇒ oid ⇒ oid list" where
  "sendq s e ≡ (case eps s e of Some (SendEP q) ⇒ q | _ ⇒ [])"
definition recvq :: "kstate ⇒ oid ⇒ oid list" where
  "recvq s e ≡ (case eps s e of Some (RecvEP q) ⇒ q | _ ⇒ [])"
definition ntfq :: "kstate ⇒ oid ⇒ oid list" where
  "ntfq s n ≡ (case ntfns s n of Some (WaitNtfn q) ⇒ q | _ ⇒ [])"

lemma tstate_wake: "tstate (wake s r m b) x = (if x = r ∧ tstate s r ≠ None then Some Ready else tstate s x)"
  by (cases "tcbs s r") (auto simp: tstate_def wake_def)
lemma tstate_block: "tstate (block s r st m b) x = (if x = r ∧ tstate s r ≠ None then Some st else tstate s x)"
  by (cases "tcbs s r") (auto simp: tstate_def block_def)
lemma tstate_take: "tstate (take_msg s r m b) x = tstate s x"
  by (cases "tcbs s r") (auto simp: tstate_def take_msg_def)

lemma wake_eps [simp]: "eps (wake s r m b) = eps s" by (cases "tcbs s r") (simp_all add: wake_def)
lemma wake_ntfns [simp]: "ntfns (wake s r m b) = ntfns s" by (cases "tcbs s r") (simp_all add: wake_def)
lemma block_eps [simp]: "eps (block s r st m b) = eps s" by (cases "tcbs s r") (simp_all add: block_def)
lemma block_ntfns [simp]: "ntfns (block s r st m b) = ntfns s" by (cases "tcbs s r") (simp_all add: block_def)
lemma take_eps [simp]: "eps (take_msg s r m b) = eps s" by (cases "tcbs s r") (simp_all add: take_msg_def)
lemma take_ntfns [simp]: "ntfns (take_msg s r m b) = ntfns s" by (cases "tcbs s r") (simp_all add: take_msg_def)
lemma ss_eps [simp]: "eps (set_state s r st) = eps s" by (cases "tcbs s r") (simp_all add: set_state_def)
lemma ss_ntfns [simp]: "ntfns (set_state s r st) = ntfns s" by (cases "tcbs s r") (simp_all add: set_state_def)

section ‹Endpoint operations›

fun recv_head :: "ep ⇒ (oid × oid list) option" where
  "recv_head (RecvEP (r # rs)) = Some (r, rs)" | "recv_head _ = None"
fun send_head :: "ep ⇒ (oid × oid list) option" where
  "send_head (SendEP (x # xs)) = Some (x, xs)" | "send_head _ = None"
fun wait_head :: "ntfn ⇒ (oid × oid list) option" where
  "wait_head (WaitNtfn (w # ws)) = Some (w, ws)" | "wait_head _ = None"

definition mk_recv :: "oid list ⇒ ep" where "mk_recv rs ≡ if rs = [] then IdleEP else RecvEP rs"
definition mk_send :: "oid list ⇒ ep" where "mk_send rs ≡ if rs = [] then IdleEP else SendEP rs"
definition mk_wait :: "oid list ⇒ ntfn" where "mk_wait rs ≡ if rs = [] then IdleNtfn else WaitNtfn rs"

definition send_op :: "kstate ⇒ oid ⇒ oid ⇒ badge ⇒ nat ⇒ kstate option" where
  "send_op s t e bd msg ≡
     if tstate s t = Some Running then
       (case eps s e of
          None ⇒ None
        | Some ep ⇒
            (case recv_head ep of
               Some (r, rs) ⇒ Some ((wake s r msg bd)⦇ eps := (eps s)(e ↦ mk_recv rs) ⦈)
             | None ⇒ Some ((block s t (BlockedSend e) msg bd)⦇ eps := (eps s)(e ↦ SendEP (sendq s e @ [t])) ⦈)))
     else None"

definition recv_op :: "kstate ⇒ oid ⇒ oid ⇒ kstate option" where
  "recv_op s t e ≡
     if tstate s t = Some Running then
       (case eps s e of
          None ⇒ None
        | Some ep ⇒
            (case send_head ep of
               Some (x, xs) ⇒
                 (case tcbs s x of
                    None ⇒ None
                  | Some xc ⇒
                      Some ((set_state (take_msg s t (tcb_msg xc) (tcb_badge xc)) x Ready)⦇
                              eps := (eps s)(e ↦ mk_send xs) ⦈))
             | None ⇒ Some ((set_state s t (BlockedRecv e))⦇ eps := (eps s)(e ↦ RecvEP (recvq s e @ [t])) ⦈)))
     else None"

definition signal_op :: "kstate ⇒ oid ⇒ badge ⇒ kstate option" where
  "signal_op s n bd ≡
     (case ntfns s n of
        None ⇒ None
      | Some nf ⇒
          (case wait_head nf of
             Some (w, ws) ⇒ Some ((wake s w 0 bd)⦇ ntfns := (ntfns s)(n ↦ mk_wait ws) ⦈)
           | None ⇒ (case nf of
                       ActiveNtfn b ⇒ Some (s⦇ ntfns := (ntfns s)(n ↦ ActiveNtfn (max b bd)) ⦈)
                     | _ ⇒ Some (s⦇ ntfns := (ntfns s)(n ↦ ActiveNtfn bd) ⦈))))"

definition wait_op :: "kstate ⇒ oid ⇒ oid ⇒ kstate option" where
  "wait_op s t n ≡
     if tstate s t = Some Running then
       (case ntfns s n of
          None ⇒ None
        | Some (ActiveNtfn b) ⇒
            Some ((take_msg s t 0 b)⦇ ntfns := (ntfns s)(n ↦ IdleNtfn) ⦈)
        | Some _ ⇒
            Some ((set_state s t (BlockedNtfn n))⦇ ntfns := (ntfns s)(n ↦ WaitNtfn (ntfq s n @ [t])) ⦈))
     else None"

section ‹Faults, IRQs, VCPU›

definition fault_op :: "kstate ⇒ oid ⇒ fault ⇒ kstate option" where
  "fault_op s t f ≡
     (case tcbs s t of
        Some tc ⇒ if tcb_state tc = Running
                  then Some (s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := BlockedFault, tcb_fault := Some f ⦈) ⦈)
                  else None
      | None ⇒ None)"

definition restart_op :: "kstate ⇒ oid ⇒ kstate option" where
  "restart_op s t ≡
     (case tcbs s t of
        Some tc ⇒ if tcb_state tc = BlockedFault
                  then Some (s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := Ready, tcb_fault := None ⦈) ⦈)
                  else None
      | None ⇒ None)"

definition irq_set_handler_op :: "kstate ⇒ irq ⇒ oid ⇒ kstate option" where
  "irq_set_handler_op s i n ≡
     if ntfns s n ≠ None
     then Some (s⦇ irq_ntfn := (irq_ntfn s)(i ↦ n), irq_state := (irq_state s)(i := IRQSignal) ⦈)
     else None"

definition irq_event_op :: "kstate ⇒ irq ⇒ kstate option" where
  "irq_event_op s i ≡
     (case irq_ntfn s i of
        None ⇒ None
      | Some n ⇒ (case signal_op s n (Suc i) of
                    None ⇒ None
                  | Some s' ⇒ Some (s'⦇ irq_state := (irq_state s')(i := IRQMasked) ⦈)))"

definition vcpu_bind_op :: "kstate ⇒ oid ⇒ oid ⇒ kstate option" where
  "vcpu_bind_op s v t ≡
     (case vcpus s v of
        Some vc ⇒ if vcpu_tcb vc = None ∧ tcbs s t ≠ None
                  then Some (s⦇ vcpus := (vcpus s)(v ↦ vc⦇ vcpu_tcb := Some t ⦈) ⦈)
                  else None
      | None ⇒ None)"

section ‹IPC invariant›

text ‹Every queued thread is distinct within its queue and is blocked on exactly that object.›
definition inv_ipc :: "kstate ⇒ bool" where
  "inv_ipc s ≡ ∀e.
       distinct (sendq s e) ∧ (∀t ∈ set (sendq s e). tstate s t = Some (BlockedSend e))
     ∧ distinct (recvq s e) ∧ (∀t ∈ set (recvq s e). tstate s t = Some (BlockedRecv e))
     ∧ distinct (ntfq s e)  ∧ (∀t ∈ set (ntfq s e). tstate s t = Some (BlockedNtfn e))"

lemma inv_ipcD:
  assumes "inv_ipc s"
  shows "distinct (sendq s e)" "⋀t. t ∈ set (sendq s e) ⟹ tstate s t = Some (BlockedSend e)"
        "distinct (recvq s e)" "⋀t. t ∈ set (recvq s e) ⟹ tstate s t = Some (BlockedRecv e)"
        "distinct (ntfq s e)"  "⋀t. t ∈ set (ntfq s e) ⟹ tstate s t = Some (BlockedNtfn e)"
  using assms unfolding inv_ipc_def by blast+

lemma sendq_eps_upd: "sendq (s⦇ eps := E ⦈) e = (case E e of Some (SendEP q) ⇒ q | _ ⇒ [])"
  by (simp add: sendq_def)
lemma recvq_eps_upd: "recvq (s⦇ eps := E ⦈) e = (case E e of Some (RecvEP q) ⇒ q | _ ⇒ [])"
  by (simp add: recvq_def)
lemma ntfq_ntfns_upd: "ntfq (s⦇ ntfns := N ⦈) e = (case N e of Some (WaitNtfn q) ⇒ q | _ ⇒ [])"
  by (simp add: ntfq_def)

lemma recv_headD: "recv_head ep = Some (r, rs) ⟹ ep = RecvEP (r # rs)"
  by (cases ep rule: recv_head.cases) auto
lemma send_headD: "send_head ep = Some (r, rs) ⟹ ep = SendEP (r # rs)"
  by (cases ep rule: send_head.cases) auto
lemma wait_headD: "wait_head nf = Some (r, rs) ⟹ nf = WaitNtfn (r # rs)"
  by (cases nf rule: wait_head.cases) auto


end

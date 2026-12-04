(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core abstract specification, part 8: the user-invocable operations.
   A thread invokes capabilities by naming slots in its own CSpace.  A CSpace is the tree
   of CNodes reachable from the thread's root CNode through CNode capabilities (the guard
   and radix-bit consumption of seL4's guarded page tables is abstracted away). *)
theory Synthyrion_Step
  imports Synthyrion_Ipc
begin

inductive cspace_reach :: "kstate ⇒ oid ⇒ oid ⇒ bool" for s :: kstate where
  cr_base: "cspace_reach s r r"
| cr_step: "⟦cspace_reach s r m; caps s (m, i) = CNodeCap n⟧ ⟹ cspace_reach s r n"

definition in_cspace :: "kstate ⇒ oid ⇒ slot ⇒ bool" where
  "in_cspace s t sl ≡ ∃tc r. tcbs s t = Some tc ∧ tcb_croot tc = Some r ∧ cspace_reach s r (fst sl)"

datatype kop =
    OpCopy slot slot "right set" "badge option"
  | OpMove slot slot
  | OpDelete slot
  | OpRevoke slot
  | OpRetype slot slot otype
  | OpSend slot nat
  | OpRecv slot
  | OpSignal slot
  | OpWait slot
  | OpSetPrio slot nat
  | OpRestart slot
  | OpFault fault
  | OpIrqHandler slot irq slot      \<comment> ‹IrqHandler cap slot, irq, notification cap slot›
  | OpVcpuBind slot slot            \<comment> ‹VCPU cap slot, thread cap slot›

definition step :: "kstate ⇒ oid ⇒ kop ⇒ kstate option" where
  "step s t op ≡
     if cur s = t ∧ tstate s t = Some Running then
       (case op of
          OpCopy src dst rs b ⇒
            if in_cspace s t src ∧ in_cspace s t dst then cap_derive_op s src dst rs b else None
        | OpMove src dst ⇒
            if in_cspace s t src ∧ in_cspace s t dst then cap_move_op s src dst else None
        | OpDelete sl ⇒ if in_cspace s t sl then cap_delete_op s sl else None
        | OpRevoke sl ⇒ if in_cspace s t sl then cap_revoke_op s sl else None
        | OpRetype us dst ty ⇒
            if in_cspace s t us ∧ in_cspace s t dst then retype_op s us dst ty else None
        | OpSend sl m ⇒
            if in_cspace s t sl then
              (case caps s sl of
                 EndpointCap e bd r ⇒ if Write ∈ r then send_op s t e bd m else None
               | _ ⇒ None)
            else None
        | OpRecv sl ⇒
            if in_cspace s t sl then
              (case caps s sl of
                 EndpointCap e bd r ⇒ if Read ∈ r then recv_op s t e else None
               | _ ⇒ None)
            else None
        | OpSignal sl ⇒
            if in_cspace s t sl then
              (case caps s sl of
                 NotificationCap n bd r ⇒ if Write ∈ r then signal_op s n bd else None
               | _ ⇒ None)
            else None
        | OpWait sl ⇒
            if in_cspace s t sl then
              (case caps s sl of
                 NotificationCap n bd r ⇒ if Read ∈ r then wait_op s t n else None
               | _ ⇒ None)
            else None
        | OpSetPrio sl p ⇒
            if in_cspace s t sl then
              (case caps s sl of ThreadCap tt ⇒ set_prio_op s t tt p | _ ⇒ None)
            else None
        | OpRestart sl ⇒
            if in_cspace s t sl then
              (case caps s sl of ThreadCap tt ⇒ restart_op s tt | _ ⇒ None)
            else None
        | OpFault f ⇒ fault_op s t f
        | OpIrqHandler hs i ns ⇒
            if in_cspace s t hs ∧ in_cspace s t ns then
              (case (caps s hs, caps s ns) of
                 (IrqHandlerCap j, NotificationCap n bd r) ⇒
                   if j = i ∧ Write ∈ r then irq_set_handler_op s i n else None
               | _ ⇒ None)
            else None
        | OpVcpuBind vs ts ⇒
            if in_cspace s t vs ∧ in_cspace s t ts then
              (case (caps s vs, caps s ts) of
                 (VcpuCap v, ThreadCap tt) ⇒ vcpu_bind_op s v tt
               | _ ⇒ None)
            else None)
     else None"

end

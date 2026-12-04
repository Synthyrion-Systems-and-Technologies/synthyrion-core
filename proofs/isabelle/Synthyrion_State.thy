(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core (SYNTHYRION) abstract specification, part 1: state.
   Written from scratch for SYNTHYRION. Structure follows the public description of
   seL4's abstract specification (objects, CNode slots, derivation tree,
   untyped memory, TCBs, endpoints, notifications, IRQs); no l4v text is copied.
   Names are chosen to line up row by row with docs/proofs/ISABELLE_PROGRESS.md. *)
theory Synthyrion_State
  imports Main
begin

section \<open>Basic types\<close>

type_synonym oid = nat                 \<comment> \<open>object id = abstract address; one address per object\<close>
type_synonym slot = "oid \<times> nat"       \<comment> \<open>(CNode id, index)\<close>
type_synonym badge = nat
type_synonym dom_id = nat
type_synonym irq = nat

datatype right = Read | Write | Grant | GrantReply

datatype cap =
    NullCap
  | UntypedCap oid nat nat             \<comment> \<open>base, size, free watermark (offset from base)\<close>
  | EndpointCap oid badge "right set"
  | NotificationCap oid badge "right set"
  | CNodeCap oid
  | ThreadCap oid
  | IrqHandlerCap irq
  | IrqControlCap
  | VcpuCap oid
  | DomainCap

datatype sched_class = RtClass | StrictClass | StrideClass

datatype thread_state =
    Inactive | Ready | Running
  | BlockedSend oid | BlockedRecv oid | BlockedNtfn oid | BlockedFault

datatype fault = CapFault nat | VMFault nat | UnknownSyscall nat | UserException nat

record tcb =
  tcb_state  :: thread_state
  tcb_class  :: sched_class
  tcb_prio   :: nat                    \<comment> \<open>0..255 strict priority (SCHED-PRIO-1)\<close>
  tcb_mcp    :: nat                    \<comment> \<open>maximum controlled priority\<close>
  tcb_pass   :: nat                    \<comment> \<open>stride pass value\<close>
  tcb_dom    :: dom_id
  tcb_croot  :: "oid option"           \<comment> \<open>root CNode of the thread's CSpace\<close>
  tcb_fault  :: "fault option"
  tcb_msg    :: nat                    \<comment> \<open>abstract message word\<close>
  tcb_badge  :: badge

datatype ep = IdleEP | SendEP "oid list" | RecvEP "oid list"
datatype ntfn = IdleNtfn | WaitNtfn "oid list" | ActiveNtfn nat

record vcpu =
  vcpu_tcb :: "oid option"

datatype irq_st = IRQInactive | IRQSignal | IRQMasked

record kstate =
  caps      :: "slot \<Rightarrow> cap"                \<comment> \<open>NullCap = empty slot\<close>
  cdt       :: "slot \<Rightarrow> slot option"        \<comment> \<open>derivation tree: parent of a slot\<close>
  cnodes    :: "oid \<Rightarrow> nat option"          \<comment> \<open>CNode id -> number of slots\<close>
  tcbs      :: "oid \<Rightarrow> tcb option"
  eps       :: "oid \<Rightarrow> ep option"
  ntfns     :: "oid \<Rightarrow> ntfn option"
  vcpus     :: "oid \<Rightarrow> vcpu option"
  irq_ntfn  :: "irq \<Rightarrow> oid option"
  irq_state :: "irq \<Rightarrow> irq_st"
  cur       :: oid                          \<comment> \<open>current thread\<close>
  cur_dom   :: dom_id
  dom_sched :: "(dom_id \<times> nat) list"        \<comment> \<open>static domain schedule\<close>
  dom_idx   :: nat
  dom_left  :: nat

definition obj_exists :: "kstate \<Rightarrow> oid \<Rightarrow> bool" where
  "obj_exists s p \<equiv> cnodes s p \<noteq> None \<or> tcbs s p \<noteq> None \<or> eps s p \<noteq> None
                    \<or> ntfns s p \<noteq> None \<or> vcpus s p \<noteq> None"

definition valid_slot :: "kstate \<Rightarrow> slot \<Rightarrow> bool" where
  "valid_slot s sl \<equiv> \<exists>n. cnodes s (fst sl) = Some n \<and> snd sl < n"

definition empty_slot :: "kstate \<Rightarrow> slot \<Rightarrow> bool" where
  "empty_slot s sl \<equiv> valid_slot s sl \<and> caps s sl = NullCap"

fun cap_obj :: "cap \<Rightarrow> oid option" where
  "cap_obj (EndpointCap p _ _) = Some p"
| "cap_obj (NotificationCap p _ _) = Some p"
| "cap_obj (CNodeCap p) = Some p"
| "cap_obj (ThreadCap p) = Some p"
| "cap_obj (VcpuCap p) = Some p"
| "cap_obj _ = None"

definition cdt_rel :: "kstate \<Rightarrow> (slot \<times> slot) set" where
  "cdt_rel s \<equiv> {(c, p). cdt s c = Some p}"

definition descendants :: "kstate \<Rightarrow> slot \<Rightarrow> slot set" where
  "descendants s sl \<equiv> {c. (c, sl) \<in> (cdt_rel s)\<^sup>+}"

definition has_children :: "kstate \<Rightarrow> slot \<Rightarrow> bool" where
  "has_children s sl \<equiv> \<exists>c. cdt s c = Some sl"

end

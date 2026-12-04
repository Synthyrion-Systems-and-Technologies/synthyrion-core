(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for Synthyrion_NICallK.  Each broken operation is PROVED, on a concrete state of the invariant, to change a row of a domain its actor cannot flow to (local respect is false for it).  Must build green.
   plant 1: a reply that does not check the slot's RECEIVER (a reply that reaches a task that is not the caller's answerer): a stranger's reply completes a call of another domain;
   plant 2: a fault report delivered to a task that is NOT the faulting task's handler: the report lands in a domain the faulting task cannot flow to;
   plant 3: a call without the endpoint authority (ep): it queues a Call in an unrelated domain's inbox.
   The real operations refuse or keep the policy on the same state.  The sessions SYNTHYRION_Plant_NICallKStrangerReply_Attempt, SYNTHYRION_Plant_NICallKFaultElsewhere_Attempt and SYNTHYRION_Plant_NICallKUnguardedCall_Attempt
   try to prove the real local respect for the broken operations and must FAIL. *)
theory Plant_ConvictNICallK
  imports SYNTHYRION_NICallK.Synthyrion_NICallK
begin

definition cdm :: "nat => nat" where
  "cdm u == (if u = 3 then 3 else 1)"

interpretation conc: nic_policy cdm "(=)" "(%a t. False)" "(%r t. False)"
  by unfold_locales simp_all

(* a reply with the receiver check removed *)
definition reply_bad :: "cst => nat => nat => nat => nat => cres * cst" where
  "reply_bad s who cl sq m =
     (case ct s cl of None => (CInvalid, s)
      | Some kc => (case cslot kc of None => (CInvalid, s)
          | Some sl => if sseq sl \<noteq> sq then (CInvalid, s)
                       else (COk, modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |)
                                                       else k(| cslot := None, ccall := CDone m |))))))"

(* a fault whose report goes to ANY task h' instead of the faulting task's handler *)
definition fault_bad :: "cst => nat => nat => cres * cst" where
  "fault_bad s task h' =
     (case ct s task of None => (CNotRunning, s)
      | Some k => if cheld k then (CNotRunning, s)
                  else if h' \<in> dom (ct s) \<and> h' \<noteq> task
                  then (COk, modc (modc s task (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1,
                                  cslot := Some (| srecv = h', sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h' cwake)
                  else (CKilled, s(| ct := (ct s)(task := None) |)))"

definition k0 :: ctk where
  "k0 == (| cin = [], crun = True, ccall = CIdle, cslot = None, cfault = False, cwn = False, chand = None, crest = 0, cseq = 0 |)"

definition kw :: ctk where
  "kw == (| cin = [], crun = False, ccall = CWaiting,
           cslot = Some (| srecv = 2, sgrant = False, sfault = False, srep = False, sseq = 1 |),
           cfault = False, cwn = False, chand = None, crest = 0, cseq = 1 |)"

(* state A: task 1 waits for an answer from task 2 (same domain); task 3 is another domain *)
definition sA :: cst where
  "sA == (| ct = (%u. if u = 1 then Some kw else if u = 2 then Some k0 else if u = 3 then Some k0 else None) |)"

(* state B: task 1 has task 2 (same domain) as its fault handler; task 3 is another domain, not running *)
definition sB :: cst where
  "sB == (| ct = (%u. if u = 1 then Some (k0(| chand := Some 2 |)) else if u = 2 then Some k0
                      else if u = 3 then Some (k0(| crun := False |)) else None) |)"

(* state C: tasks 1, 2 (domain 1) and 3 (domain 3), all idle *)
definition sC :: cst where
  "sC == (| ct = (%u. if u = 1 then Some k0 else if u = 2 then Some k0 else if u = 3 then Some (k0(| crun := False |)) else None) |)"

lemma row_ok_k0: "row_ok k0" by (simp add: row_ok_def k0_def)
lemma row_ok_kw: "row_ok kw" by (simp add: row_ok_def kw_def)
lemma row_ok_k0n: "row_ok (k0(| crun := False |))" by (simp add: row_ok_def k0_def)
lemma row_ok_k0h: "row_ok (k0(| chand := Some 2 |))" by (simp add: row_ok_def k0_def)

lemma sA_inv: "conc.cinvc sA"
  unfolding conc.cinvc_def inv_c_def
  by (auto simp: sA_def row_ok_def conc.rauth_def conc.auth_def cdm_def kw_def k0_def split: if_splits)

lemma sB_inv: "conc.cinvc sB"
  unfolding conc.cinvc_def inv_c_def
  by (auto simp: sB_def row_ok_def conc.rauth_def conc.auth_def cdm_def k0_def split: if_splits)

lemma sC_inv: "conc.cinvc sC"
  unfolding conc.cinvc_def inv_c_def
  by (auto simp: sC_def row_ok_def conc.rauth_def conc.auth_def cdm_def k0_def split: if_splits)

(* plant 1: task 3 (domain 3) replies to the call of task 1 (domain 1), whose answerer is task 2 *)
lemma plant_stranger_reply_breaks_local_respect:
  "conc.cinvc sA \<and> \<not> (3 = cdm 1) \<and> \<not> conc.ceqv 1 sA (snd (reply_bad sA 3 1 1 7))"
proof -
  have "\<not> conc.ceqv 1 sA (snd (reply_bad sA 3 1 1 7))"
    by (simp add: conc.ceqv_def reply_bad_def sA_def kw_def k0_def modc_def cwake_def cheld_def cdm_def)
  then show ?thesis using sA_inv by (simp add: cdm_def)
qed

lemma the_real_reply_refuses_the_stranger: "snd (reply_k sA 3 1 1 7 True) = sA"
  by (simp add: reply_k_def sA_def kw_def)

(* plant 2: task 1 (domain 1) faults; its handler is task 2, but the report goes to task 3 (domain 3) *)
lemma plant_fault_elsewhere_breaks_local_respect:
  "conc.cinvc sB \<and> \<not> (cdm 1 = cdm 3) \<and> \<not> conc.ceqv 3 sB (snd (fault_bad sB 1 3))"
proof -
  have "\<not> conc.ceqv 3 sB (snd (fault_bad sB 1 3))"
    by (simp add: conc.ceqv_def fault_bad_def sB_def k0_def modc_def cwake_def cheld_def cdm_def dom_def)
  then show ?thesis using sB_inv by (simp add: cdm_def)
qed

lemma the_real_fault_reports_to_the_handler:
  "ct (snd (raise_fault_k sB 1)) 3 = ct sB 3"
  by (simp add: raise_fault_k_def sB_def k0_def modc_def cwake_def cheld_def dom_def)

(* plant 3: task 1 (domain 1) calls task 3 (domain 3) without any endpoint authority *)
lemma plant_unguarded_call_breaks_local_respect:
  "conc.cinvc sC \<and> \<not> (cdm 1 = cdm 3) \<and> \<not> conc.ceqv 3 sC (snd (call_k sC 1 3 5 False))"
proof -
  have "\<not> conc.ceqv 3 sC (snd (call_k sC 1 3 5 False))"
    by (simp add: conc.ceqv_def call_k_def sC_def k0_def modc_def cwake_def cheld_def cidle_def cdm_def INBOX_SLOTS_def INBOX_CAP_def incoming_def)
  then show ?thesis using sC_inv by (simp add: cdm_def)
qed

lemma the_real_step_refuses_the_unauthorised_call: "conc.cstep sC (ACall 1 3 5 False) = sC"
  by simp

end

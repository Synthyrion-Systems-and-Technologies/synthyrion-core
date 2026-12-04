(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the call / reply / fault model (Synthyrion_CallK).  Each defines the operation with ONE kernel behaviour
   wrong and PROVES, on a concrete state, that the broken variant breaks what the real one keeps.  Must build green.
   The Attempt sessions try to prove the real property for the broken variant and must FAIL.
   plant 1: a reply that does not consume the slot (not one-shot): the same reply capability answers twice
            (ipcx.rs:1043 reply_remove removed).
   plant 2: a reply accepted from a task that is not the slot's receiver (ipcx.rs:1034 `slot.receiver != replier`
            check removed): anyone holding a copy of the reply capability can answer.
   plant 3: a restart that leaves the fault slot behind (ipcx.rs:2318 drop_reply_slot removed): the task runs again
            while its fault report is still open. *)
theory Plant_ConvictCallK
  imports SYNTHYRION_InboxK.Synthyrion_CallK
begin

definition bad_reply_keep :: "cst => nat => nat => nat => nat => bool => cres * cst" where
  "bad_reply_keep s who cl sq m capok =
     (if \<not> capok then (CDenied, s)
      else case ct s cl of
        None => (CInvalid, s)
      | Some kc =>
          (case cslot kc of
             None => (CInvalid, s)
           | Some sl =>
               if sseq sl \<noteq> sq then (CInvalid, s)
               else if srecv sl \<noteq> who then (CDenied, s)
               else (COk, modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |)
                                                      else k(| ccall := CDone m |))))))"

definition bad_reply_anyone :: "cst => nat => nat => nat => nat => bool => cres * cst" where
  "bad_reply_anyone s who cl sq m capok =
     (if \<not> capok then (CDenied, s)
      else case ct s cl of
        None => (CInvalid, s)
      | Some kc =>
          (case cslot kc of
             None => (CInvalid, s)
           | Some sl =>
               if sseq sl \<noteq> sq then (CInvalid, s)
               else (COk, modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |)
                                                      else k(| cslot := None, ccall := CDone m |))))))"

definition bad_restart_keep :: "cst => nat => bool => cres * cst" where
  "bad_restart_keep s task wr =
     (if \<not> wr then (CDenied, s)
      else case ct s task of
        Some k => if \<not> cfault k then (CInvalid, s)
                  else (COk, modc s task (\<lambda>k. cwake (k(| cfault := False, crest := crest k + 1 |))))
      | None => (CInvalid, s))"

definition cs0 :: cst where
  "cs0 = (| ct = (\<lambda>t. if t < 3 then Some (| cin = [], crun = True, ccall = CIdle, cslot = None, cfault = False, cwn = False,
                                                   chand = (if t = 0 then Some 1 else None), crest = 0, cseq = 0 |) else None) |)"

lemma cs0_ct: "ct cs0 t = (if t < 3 then Some (| cin = [], crun = True, ccall = CIdle, cslot = None, cfault = False, cwn = False,
                                                   chand = (if t = 0 then Some 1 else None), crest = 0, cseq = 0 |) else None)"
  by (simp add: cs0_def)

lemma cs0_inv: "inv_c cs0"
  by (rule inv_cI) (auto simp: cs0_ct row_ok_def split: if_splits)

lemma cs0_call: "\<exists>s1. call_k cs0 0 1 5 False = (COk, s1)"
proof -
  have "fst (call_k cs0 0 1 5 False) = COk"
    by (simp add: call_k_def cs0_ct cidle_def cheld_def INBOX_SLOTS_def INBOX_CAP_def incoming_def)
  then show ?thesis by (cases "call_k cs0 0 1 5 False") auto
qed

(* plant 1 *)
lemma plant_reply_not_one_shot:
  "\<exists>s1 s2 s2b s3b. call_k cs0 0 1 5 False = (COk, s1)
     \<and> reply_k s1 1 0 1 7 True = (COk, s2) \<and> reply_k s2 1 0 1 7 True = (CInvalid, s2)
     \<and> bad_reply_keep s1 1 0 1 7 True = (COk, s2b) \<and> bad_reply_keep s2b 1 0 1 7 True = (COk, s3b)"
proof -
  obtain s1 where C: "call_k cs0 0 1 5 False = (COk, s1)" using cs0_call by blast
  have s1_0: "\<exists>k. ct s1 0 = Some k \<and> cslot k = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |)"
    using C by (auto simp: call_k_def cs0_ct cidle_def cheld_def INBOX_SLOTS_def INBOX_CAP_def incoming_def ct_modc cwake_def split: if_splits)
  then obtain k0 where k0: "ct s1 0 = Some k0" "cslot k0 = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |)" by blast
  have R1: "\<exists>s2. reply_k s1 1 0 1 7 True = (COk, s2)" using k0 by (cases "reply_k s1 1 0 1 7 True") (auto simp: reply_k_def)
  then obtain s2 where R: "reply_k s1 1 0 1 7 True = (COk, s2)" by blast
  have again: "reply_k s2 1 0 1 7 True = (CInvalid, s2)" using reply_is_one_shot(2)[OF R] .
  have B: "\<exists>s2b. bad_reply_keep s1 1 0 1 7 True = (COk, s2b)" using k0 by (cases "bad_reply_keep s1 1 0 1 7 True") (auto simp: bad_reply_keep_def)
  then obtain s2b where Bk: "bad_reply_keep s1 1 0 1 7 True = (COk, s2b)" by blast
  have s2b0: "\<exists>k. ct s2b 0 = Some k \<and> cslot k = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |)"
    using Bk k0 by (auto simp: bad_reply_keep_def ct_modc cwake_def split: if_splits)
  then obtain k1 where k1: "ct s2b 0 = Some k1" "cslot k1 = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |)" by blast
  have B2: "\<exists>s3b. bad_reply_keep s2b 1 0 1 7 True = (COk, s3b)" using k1 by (cases "bad_reply_keep s2b 1 0 1 7 True") (auto simp: bad_reply_keep_def)
  then show ?thesis using C R again Bk by blast
qed

(* plant 2 *)
lemma plant_reply_by_a_stranger:
  "\<exists>s1 s2. call_k cs0 0 1 5 False = (COk, s1) \<and> reply_k s1 2 0 1 7 True = (CDenied, s1)
       \<and> bad_reply_anyone s1 2 0 1 7 True = (COk, s2)"
proof -
  obtain s1 where C: "call_k cs0 0 1 5 False = (COk, s1)" using cs0_call by blast
  have s1_0: "\<exists>k. ct s1 0 = Some k \<and> cslot k = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |)"
    using C by (auto simp: call_k_def cs0_ct cidle_def cheld_def INBOX_SLOTS_def INBOX_CAP_def incoming_def ct_modc cwake_def split: if_splits)
  then obtain k0 where k0: "ct s1 0 = Some k0" "cslot k0 = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |)" by blast
  have d: "reply_k s1 2 0 1 7 True = (CDenied, s1)" using reply_only_the_receiver_may_answer[OF k0(1) k0(2)] by simp
  have b: "\<exists>s2. bad_reply_anyone s1 2 0 1 7 True = (COk, s2)" using k0 by (cases "bad_reply_anyone s1 2 0 1 7 True") (auto simp: bad_reply_anyone_def)
  then show ?thesis using C d by blast
qed

(* plant 3: a fault, then the broken restart leaves a fault slot on a task that is no longer fault-suspended *)
lemma plant_restart_leaves_the_fault_slot:
  "\<exists>s1 s2. raise_fault_k cs0 0 = (COk, s1) \<and> inv_c s1 \<and> bad_restart_keep s1 0 True = (COk, s2) \<and> \<not> inv_c s2
       \<and> (\<exists>s3. restart_k s1 0 True = (COk, s3) \<and> inv_c s3)"
proof -
  have "fst (raise_fault_k cs0 0) = COk" by (simp add: raise_fault_k_def cs0_ct cheld_def dom_def)
  then obtain s1 where F: "raise_fault_k cs0 0 = (COk, s1)" by (cases "raise_fault_k cs0 0") auto
  have i1: "inv_c s1" by (rule fault_inv[OF cs0_inv F])
  obtain k1 where k1: "ct s1 0 = Some k1" and f1: "cfault k1"
    using F by (auto simp: raise_fault_k_def cs0_ct cheld_def dom_def ct_modc cwake_def split: if_splits)
  have sl1: "\<exists>sl. cslot k1 = Some sl \<and> sfault sl" using inv_cD[OF i1 k1] f1 by (auto simp: row_ok_def)
  have B: "\<exists>s2. bad_restart_keep s1 0 True = (COk, s2)" using k1 f1 by (cases "bad_restart_keep s1 0 True") (auto simp: bad_restart_keep_def)
  then obtain s2 where Bk: "bad_restart_keep s1 0 True = (COk, s2)" by blast
  obtain k2 where k2: "ct s2 0 = Some k2" and "cslot k2 = cslot k1" "\<not> cfault k2"
    using Bk k1 f1 by (auto simp: bad_restart_keep_def ct_modc cwake_def cheld_def)
  then have "\<not> inv_c s2" using sl1 inv_cD[of s2 0 k2] by (auto simp: row_ok_def)
  have Rr: "\<exists>s3. restart_k s1 0 True = (COk, s3)" using k1 f1 by (cases "restart_k s1 0 True") (auto simp: restart_k_def)
  then obtain s3 where R: "restart_k s1 0 True = (COk, s3)" by blast
  show ?thesis using F i1 Bk \<open>\<not> inv_c s2\<close> R restart_inv[OF i1 R] by blast
qed

end

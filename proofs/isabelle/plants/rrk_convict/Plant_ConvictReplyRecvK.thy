(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for reply-and-receive and its fastpath (Synthyrion_ReplyRecvK).  Each defines the variant with ONE kernel check
   wrong and PROVES on a concrete state that the broken variant breaks the differential statement (fast = slow) or
   the all-or-nothing rule.  Must build green.  The Attempt sessions try to prove the real property for the broken
   variants and must FAIL.
   plant 1: a fast route that does not check the reply slot was issued to the replier (ipcx.rs:2402 `slot.receiver == who`
            removed): a stranger's reply completes a call the slow path refuses.
   plant 2: a fast route that also takes a FAULT report (ipcx.rs:2402 `!slot.fault` removed): the report is answered as a
            call, the faulted task stays suspended.
   plant 3: a reply_recv that is not atomic (ipcx.rs:1069-1072 `refused => return Err` removed): a refused reply still
            performs the receive. *)
theory Plant_ConvictReplyRecvK
  imports SYNTHYRION_Plants_ConvictCallK.Plant_ConvictCallK SYNTHYRION_InboxK.Synthyrion_ReplyRecvK
begin

definition bad_fast_ok_stranger :: "cst => nat => nat => nat => bool => bool" where
  "bad_fast_ok_stranger s who cl sq capok ==
     capok \<and> (\<exists>kc sl. ct s cl = Some kc \<and> cslot kc = Some sl \<and> sseq sl = sq \<and> \<not> sfault sl)"

definition bad_fast_ok_fault :: "cst => nat => nat => nat => bool => bool" where
  "bad_fast_ok_fault s who cl sq capok ==
     capok \<and> (\<exists>kc sl. ct s cl = Some kc \<and> cslot kc = Some sl \<and> sseq sl = sq \<and> srecv sl = who)"

definition bad_rrf_stranger :: "cst => nat => nat => nat => nat => bool => bool => nat => cres * cst" where
  "bad_rrf_stranger s who cl sq m capok epok ft =
     (if epok \<and> bad_fast_ok_stranger s who cl sq capok then receive_k (fast_reply s cl m) who ft
      else reply_recv_k s who cl sq m capok epok ft)"

definition bad_rrf_fault :: "cst => nat => nat => nat => nat => bool => bool => nat => cres * cst" where
  "bad_rrf_fault s who cl sq m capok epok ft =
     (if epok \<and> bad_fast_ok_fault s who cl sq capok then receive_k (fast_reply s cl m) who ft
      else reply_recv_k s who cl sq m capok epok ft)"

definition bad_rr_nonatomic :: "cst => nat => nat => nat => nat => bool => bool => nat => cres * cst" where
  "bad_rr_nonatomic s who cl sq m capok epok ft =
     (if \<not> epok then (CDenied, s)
      else case reply_k s who cl sq m capok of
             (COk, s1) => receive_k s1 who ft
           | (r, s1) => receive_k s who ft)"

(* a call 0 -> 1 is open; task 1 holds the reply capability (sequence 1); task 2 is a stranger *)
lemma open_call: "\<exists>s1. call_k cs0 0 1 5 False = (COk, s1)" by (rule cs0_call)

lemma call_slot_facts:
  assumes "call_k cs0 0 1 5 False = (COk, s1)"
  shows "\<exists>k0. ct s1 0 = Some k0 \<and> cslot k0 = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |)"
    and "\<exists>k1. ct s1 1 = Some k1 \<and> cin k1 = [DCall 0 5]"
  using assms by (auto simp: call_k_def cs0_ct cidle_def cheld_def INBOX_SLOTS_def INBOX_CAP_def incoming_def ct_modc cwake_def split: if_splits)

lemma receive_k_never_denied: "fst (receive_k s who ft) \<noteq> CDenied"
  by (auto simp: receive_k_def split: option.splits list.splits dlv.splits)

(* plant 1 *)
lemma plant_fast_route_for_a_stranger:
  "\<exists>s1. call_k cs0 0 1 5 False = (COk, s1) \<and> fst (reply_recv_k s1 2 0 1 7 True True 0) = CDenied
        \<and> fst (bad_rrf_stranger s1 2 0 1 7 True True 0) \<noteq> CDenied"
proof -
  obtain s1 where C: "call_k cs0 0 1 5 False = (COk, s1)" using cs0_call by blast
  obtain k0 where k0: "ct s1 0 = Some k0" "cslot k0 = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |)"
    using call_slot_facts(1)[OF C] by blast
  have den: "reply_k s1 2 0 1 7 True = (CDenied, s1)" using reply_only_the_receiver_may_answer[OF k0(1) k0(2)] by simp
  have slow: "reply_recv_k s1 2 0 1 7 True True 0 = (CDenied, s1)" using den by (simp add: reply_recv_k_def)
  have fo: "bad_fast_ok_stranger s1 2 0 1 True" using k0 by (auto simp: bad_fast_ok_stranger_def)
  have "fst (receive_k (fast_reply s1 0 7) 2 0) \<noteq> CDenied" by (rule receive_k_never_denied)
  then show ?thesis using C slow fo by (auto simp: bad_rrf_stranger_def)
qed

(* plant 2: a fault report answered as a call *)
lemma plant_fast_route_takes_a_fault:
  "\<exists>s1 k. raise_fault_k cs0 0 = (COk, s1) \<and> ct (fast_reply s1 0 7) 0 = Some k \<and> cfault k \<and> \<not> inv_c (fast_reply s1 0 7)
      \<and> bad_fast_ok_fault s1 1 0 1 True \<and> \<not> fast_ok s1 1 0 1 True"
proof -
  have "fst (raise_fault_k cs0 0) = COk" by (simp add: raise_fault_k_def cs0_ct cheld_def dom_def)
  then obtain s1 where F: "raise_fault_k cs0 0 = (COk, s1)" by (cases "raise_fault_k cs0 0") auto
  have i1: "inv_c s1" by (rule fault_inv[OF cs0_inv F])
  obtain k1 where k1: "ct s1 0 = Some k1" and f1: "cfault k1"
    using F by (auto simp: raise_fault_k_def cs0_ct cheld_def dom_def ct_modc cwake_def split: if_splits)
  obtain sl where sl: "cslot k1 = Some sl" "sfault sl" using inv_cD[OF i1 k1] f1 by (auto simp: row_ok_def)
  have sq: "sseq sl = 1" "srecv sl = 1"
    using F k1 sl by (auto simp: raise_fault_k_def cs0_ct cheld_def dom_def ct_modc cwake_def split: if_splits)
  have e: "ct (fast_reply s1 0 7) 0 = Some (cwake (k1(| cslot := None, ccall := CDone 7 |)))" using k1 by (simp add: fast_reply_def ct_modc)
  have kf: "cfault (cwake (k1(| cslot := None, ccall := CDone 7 |)))" using f1 by (simp add: cwake_def cheld_def)
  have bad: "\<not> inv_c (fast_reply s1 0 7)"
  proof
    assume I: "inv_c (fast_reply s1 0 7)"
    have ro: "row_ok (cwake (k1(| cslot := None, ccall := CDone 7 |)))" by (rule inv_cD[OF I e])
    have fs: "cslot (cwake (k1(| cslot := None, ccall := CDone 7 |))) = None"
      by (simp add: cwake_def)
    note r = ro[unfolded row_ok_def]
    have r3: "cfault (cwake (k1(| cslot := None, ccall := CDone 7 |))) \<longrightarrow>
              (\<exists>sl. cslot (cwake (k1(| cslot := None, ccall := CDone 7 |))) = Some sl \<and> sfault sl)"
      using conjunct1[OF conjunct2[OF conjunct2[OF r]]] .
    show False using r3 kf fs by simp
  qed
  have bf: "bad_fast_ok_fault s1 1 0 1 True" using k1 sl sq by (auto simp: bad_fast_ok_fault_def)
  have nf: "\<not> fast_ok s1 1 0 1 True" using k1 sl by (auto simp: fast_ok_def)
  show ?thesis using F e kf bad bf nf by blast
qed

(* plant 3: the refused reply (wrong sequence number) still receives, and the receive changes the state *)
lemma plant_reply_recv_not_atomic:
  "\<exists>s1. call_k cs0 0 1 5 False = (COk, s1) \<and> reply_recv_k s1 1 0 9 7 True True 0 = (CInvalid, s1)
        \<and> snd (bad_rr_nonatomic s1 1 0 9 7 True True 0) \<noteq> s1"
proof -
  obtain s1 where C: "call_k cs0 0 1 5 False = (COk, s1)" using cs0_call by blast
  obtain k0 where k0: "ct s1 0 = Some k0" "cslot k0 = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |)"
    using call_slot_facts(1)[OF C] by blast
  obtain k1 where k1: "ct s1 1 = Some k1" "cin k1 = [DCall 0 5]" using call_slot_facts(2)[OF C] by blast
  have rf: "reply_k s1 1 0 9 7 True = (CInvalid, s1)" using reply_stale_id_is_invalid[OF k0(1) k0(2)] by simp
  have slow: "reply_recv_k s1 1 0 9 7 True True 0 = (CInvalid, s1)" using rf by (simp add: reply_recv_k_def)
  have nofault: "\<not> oldest_fault s1 1 0"
    using k0 k1 by (auto simp: oldest_fault_def pending_fault_def)
  have e: "snd (receive_k s1 1 0) = modc s1 1 (\<lambda>k. k(| cin := [] |))"
    using k0 k1 nofault by (simp add: receive_k_def)
  have ne: "k1(| cin := [] |) \<noteq> k1"
  proof
    assume x: "k1(| cin := [] |) = k1"
    have "cin (k1(| cin := [] |)) = cin k1" by (rule arg_cong[OF x])
    then show False using k1(2) by simp
  qed
  have "ct (snd (receive_k s1 1 0)) 1 \<noteq> ct s1 1" using e k1 ne by (simp add: ct_modc)
  then have "snd (receive_k s1 1 0) \<noteq> s1" by auto
  then show ?thesis using C slow rf by (auto simp: bad_rr_nonatomic_def)
qed

end

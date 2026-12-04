(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANT for the exit/bounce model (Synthyrion_InboxKExit): an exit that DROPS the leaving task's queued messages instead of
   bouncing them (the V-560 defect the kernel fixed: the sender held an Ok for a message nobody would read).
   Proves, on the state p2 of Plant_ConvictInboxK, that the broken exit leaves the invariant, and that the real
   exit_k keeps it and puts the message back in the sender inbox as a bounce.  Must build green.  The session
   SYNTHYRION_Plant_InboxKDropOnExit_Attempt tries to prove the real property for the broken variant and must FAIL. *)
theory Plant_ConvictInboxKExit
  imports Plant_ConvictInboxK SYNTHYRION_InboxK.Synthyrion_InboxKExit
begin

definition bad_exit_drop :: "kst => nat => kst" where
  "bad_exit_drop s x = (let s0 = modk s x (\<lambda>k. k(| inbox := [] |)) in s0(| cs := (cs s0)(x := None) |))"

lemma plant_drop_on_exit_leaks_outstanding:
  "inv_k p2 \<and> \<not> inv_k (bad_exit_drop p2 1)"
proof -
  define s' where "s' = bad_exit_drop p2 1"
  have c0: "cs s' 0 = Some (| inbox = [], outst = 1, runnable = False, held = False |)"
    by (simp add: s'_def bad_exit_drop_def Let_def cs_modk p2_cs)
  have c1: "cs s' 1 = None" by (simp add: s'_def bad_exit_drop_def Let_def)
  have cx: "\<And>v. v \<noteq> 0 ==> cs s' v = None"
    by (auto simp: s'_def bad_exit_drop_def Let_def cs_modk p2_cs)
  have ib: "\<And>v. inbox_of s' v = []"
    by (case_tac "v = 0") (simp_all add: inbox_of_def c0 cx)
  have sz: "sent s' 0 = 0" by (simp add: sent_def ib cntm_def)
  have "\<not> inv_k s'"
  proof
    assume I: "inv_k s'"
    show False using inv_kD[OF I c0] sz by (simp add: cntb_def)
  qed
  then show ?thesis using p2_inv by (simp add: s'_def)
qed

lemma real_exit_bounces_p2:
  "inv_k (exit_k p2 1) \<and> inbox_of (exit_k p2 1) 0 = [DBounce 5]"
proof -
  have "inv_k (exit_k p2 1)" by (rule exit_inv[OF p2_inv])
  moreover have "inbox_of (exit_k p2 1) 0 = [DBounce 5]"
    by (simp add: exit_k_def Let_def inbox_of_def p2_cs bounce1_def cs_modk INBOX_SLOTS_def)
  ultimately show ?thesis by blast
qed

end

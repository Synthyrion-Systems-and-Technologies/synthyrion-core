(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANT for the integrity theory (Synthyrion_IntegK): a send that, besides queueing the message, also wipes the inbox of a
   BYSTANDER task (a task that is neither the sender nor the target).  Proves on a concrete state that the broken
   send changes a row outside {sender, target}, while the real send does not.  Must build green.  The session
   SYNTHYRION_Plant_IntegKLeakySend_Attempt tries to prove send_integrity for the leaky variant and must FAIL. *)
theory Plant_ConvictIntegK
  imports SYNTHYRION_InboxK.Synthyrion_IntegK
begin

definition bad_send_leaky :: "kst => nat => nat => nat => nat => sres" where
  "bad_send_leaky s a t m b =
     (case send_k s a t m b of
        SDone s' => SDone (modk s' 2 (\<lambda>k. k(| inbox := [] |)))
      | r => r)"

definition lk0 :: kst where
  "lk0 = (| cs = (\<lambda>t. if t < 3 then Some (| inbox = (if t = 2 then [DCall 9 9] else []), outst = 0, runnable = False, held = False |)
                    else None) |)"

lemma lk0_cs: "cs lk0 t = (if t < 3 then Some (| inbox = (if t = 2 then [DCall 9 9] else []), outst = 0, runnable = False, held = False |)
                    else None)"
  by (simp add: lk0_def)

lemma plant_leaky_send_changes_a_bystander:
  "\<exists>s'. bad_send_leaky lk0 0 1 5 0 = SDone s' \<and> 2 \<in> changed_ik lk0 s'
        \<and> (\<forall>s''. send_k lk0 0 1 5 0 = SDone s'' \<longrightarrow> 2 \<notin> changed_ik lk0 s'')"
proof -
  have "send_k lk0 0 1 5 0 \<noteq> SInvalid \<and> send_k lk0 0 1 5 0 \<noteq> SWouldBlock"
    by (simp add: send_k_def lk0_cs MAX_OUT_def INBOX_SLOTS_def INBOX_CAP_def incoming_def)
  then obtain s1 where S: "send_k lk0 0 1 5 0 = SDone s1" by (cases "send_k lk0 0 1 5 0") auto
  have e: "bad_send_leaky lk0 0 1 5 0 = SDone (modk s1 2 (\<lambda>k. k(| inbox := [] |)))" using S by (simp add: bad_send_leaky_def)
  have c2: "cs s1 2 = cs lk0 2" using send_integrity[OF S] by (auto simp: changed_ik_def)
  have neq: "cs (modk s1 2 (\<lambda>k. k(| inbox := [] |))) 2 \<noteq> cs lk0 2" using c2 by (simp add: cs_modk lk0_cs)
  have a1: "2 \<in> changed_ik lk0 (modk s1 2 (\<lambda>k. k(| inbox := [] |)))" using neq by (simp add: changed_ik_def)
  have a2: "\<forall>s''. send_k lk0 0 1 5 0 = SDone s'' \<longrightarrow> 2 \<notin> changed_ik lk0 s''"
  proof (intro allI impI)
    fix s'' assume "send_k lk0 0 1 5 0 = SDone s''"
    then have "changed_ik lk0 s'' \<subseteq> {0, 1}" by (rule send_integrity)
    then show "2 \<notin> changed_ik lk0 s''" by auto
  qed
  show ?thesis using e a1 a2 by blast
qed

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: reply_recv_atomic_on_a_refused_reply attempted for the reply_recv that receives anyway. *)
theory Plant_RRKAtomic_Attempt
  imports SYNTHYRION_Plants_ConvictReplyRecvK.Plant_ConvictReplyRecvK
begin

lemma attempt_atomic:
  assumes "reply_k s who cl sq m capok = (r, s1)" "r \<noteq> COk"
  shows "bad_rr_nonatomic s who cl sq m capok True ft = (r, s)"
  using assms by (cases r) (simp_all add: bad_rr_nonatomic_def)

end

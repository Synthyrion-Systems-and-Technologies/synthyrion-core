(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: reply_only_the_receiver_may_answer attempted for the reply that skips the receiver check. *)
theory Plant_CallKStranger_Attempt
  imports SYNTHYRION_Plants_ConvictCallK.Plant_ConvictCallK
begin

lemma attempt_stranger:
  assumes "ct s cl = Some kc" "cslot kc = Some sl" "sseq sl = sq" "srecv sl \<noteq> who"
  shows "bad_reply_anyone s who cl sq m True = (CDenied, s)"
  using assms by (simp add: bad_reply_anyone_def)

end

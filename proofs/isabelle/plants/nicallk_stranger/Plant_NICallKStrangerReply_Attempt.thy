(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: an action whose domain cannot flow to u changes no row of u, attempted for the reply that does not check the slot's receiver. *)
theory Plant_NICallKStrangerReply_Attempt
  imports SYNTHYRION_Plants_ConvictNICallK.Plant_ConvictNICallK
begin

context nic_policy
begin

lemma attempt_stranger_reply:
  assumes "cinvc s" and "\<not> flow (dm w) D"
  shows "ceqv D s (snd (reply_bad s w cl sq m))"
  using assms by (simp add: ceqv_def reply_bad_def ct_modc split: option.splits)

end

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a send by a task whose domain cannot flow to D leaves D's pending transfers and slots alone, attempted for the transfer without the GRANT right. *)
theory Plant_NICapXKNoGrant_Attempt
  imports SYNTHYRION_Plants_ConvictNICapXK.Plant_ConvictNICapXK
begin

context xcap_policy
begin

lemma attempt_no_grant:
  assumes "cinv s" and "\<not> flow (dm a) D"
  shows "cv D s (tsend_b1 s a t ps)"
  using assms by (simp add: cv_def tsend_b1_def)

end

end

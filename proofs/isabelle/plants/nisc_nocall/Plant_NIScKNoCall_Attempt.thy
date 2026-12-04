(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a donation by a server whose domain cannot flow to D leaves D's contexts alone, attempted for the donation with no queued call. *)
theory Plant_NIScKNoCall_Attempt
  imports SYNTHYRION_Plants_ConvictNIScK.Plant_ConvictNIScK
begin

context xcap_policy
begin

lemma attempt_no_call:
  assumes "sinv s" and "\<not> flow (dm server) D"
  shows "sv D s (sdon_b3 s server cl)"
  using assms by (simp add: sdon_b3_def sv_def)

end

end

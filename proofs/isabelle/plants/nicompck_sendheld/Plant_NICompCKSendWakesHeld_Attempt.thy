(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a send keeps the combined invariant, attempted for the send whose wake ignores the call-held flag. *)
theory Plant_NICompCKSendWakesHeld_Attempt
  imports SYNTHYRION_Plants_ConvictNICompCK.Plant_ConvictNICompCK
begin

context xcomp_policy
begin

lemma attempt_send_wakes_held:
  assumes "xinv s"
  shows "xinv (wik s (nik.nstep (vik_bad s) a))"
  using assms by (simp add: xinv_def vik_bad_def)

end

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: an action whose domain cannot flow to u changes no view of u (rows and notification objects), attempted for the call whose combined step also signals the notification bound to its target. *)
theory Plant_NICompCKCallWakesNtfn_Attempt
  imports SYNTHYRION_Plants_ConvictNICompCK.Plant_ConvictNICompCK
begin

context xcomp_policy
begin

lemma attempt_call_wakes_ntfn:
  assumes "xinv s" and "\<not> flow (dm c) D"
  shows "xeqv D s (xcall_bad s c t m g n)"
  using assms by (simp add: xeqv_def xcall_bad_def)

end

end

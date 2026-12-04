(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: local respect for the combined system (an action by a domain that cannot flow to D leaves D's view
   unchanged) attempted for the signal that also wipes a foreign inbox. *)
theory Plant_NICompKSignalInbox_Attempt
  imports SYNTHYRION_Plants_ConvictNICompK.Plant_ConvictNICompK
begin

lemma attempt_signal_inbox:
  assumes "p2.cinv s" "a = 0" "n = 0" "D = 1"
  shows "p2.ueqv D s (bad_signal_inbox s (NA (NSig a n b)))"
  using assms
  by (simp add: bad_signal_inbox_def p2.ueqv_def)

end

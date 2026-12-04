(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: local respect for the combined system attempted for the send that also clears a foreign notification word. *)
theory Plant_NICompKSendNtfn_Attempt
  imports SYNTHYRION_Plants_ConvictNICompK.Plant_ConvictNICompK
begin

lemma attempt_send_ntfn:
  assumes "p2.cinv s" "a = 0" "t = 0" "D = 1"
  shows "p2.ueqv D s (bad_send_ntfn s (IA (ASend a t m b)))"
  using assms
  by (simp add: bad_send_ntfn_def p2.ueqv_def)

end

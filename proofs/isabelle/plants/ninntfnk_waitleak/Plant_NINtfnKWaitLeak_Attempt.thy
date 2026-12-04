(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: local respect attempted for the wait that also clears a foreign notification word. *)
theory Plant_NINtfnKWaitLeak_Attempt
  imports SYNTHYRION_Plants_ConvictNINtfnK.Plant_ConvictNINtfnK
begin

lemma attempt_wait_leak:
  assumes "p1.ninv s" "w = 0" "n = 0" "D = 1"
  shows "p1.eqv D s (bad_nnstep_wait s (NWait w n))"
  using assms
  by (simp add: bad_nnstep_wait_def p1.eqv_def)

end

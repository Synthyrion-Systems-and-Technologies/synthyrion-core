(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: local respect (an action by a domain that cannot flow to D leaves D's view unchanged) attempted for the
   signal that also wakes a bystander. *)
theory Plant_NINtfnKSignalLeak_Attempt
  imports SYNTHYRION_Plants_ConvictNINtfnK.Plant_ConvictNINtfnK
begin

lemma attempt_signal_leak:
  assumes "p1.ninv s" "\<not> (a::nat) = D" "a = 0" "n = 0" "D = 1"
  shows "p1.eqv D s (bad_nnstep_signal s (NSig a n b))"
  using assms
  by (simp add: bad_nnstep_signal_def p1.eqv_def)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the exit of a task whose domain cannot flow to D leaves every row and notification object of D alone, attempted for the exit that withdraws EVERY queued Call from every inbox. *)
theory Plant_NIExitCKWithdrawAll_Attempt
  imports SYNTHYRION_Plants_ConvictNIExitCK.Plant_ConvictNIExitCK
begin

context xcomp_policy
begin

lemma attempt_withdraw_all:
  assumes "xinv2 s" and "\<not> flow (dm x) D"
  shows "xeqv D s (xretire_b2 s x)"
  using assms by (simp add: xeqv_def xretire_b2_def retire_row_b2_def)

end

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: an action whose domain cannot flow to u changes no row of u, attempted for the fault whose report goes to a task that is not the handler. *)
theory Plant_NICallKFaultElsewhere_Attempt
  imports SYNTHYRION_Plants_ConvictNICallK.Plant_ConvictNICallK
begin

context nic_policy
begin

lemma attempt_fault_elsewhere:
  assumes "cinvc s" and "\<not> flow (dm t) D"
  shows "ceqv D s (snd (fault_bad s t h'))"
  using assms by (simp add: ceqv_def fault_bad_def ct_modc split: option.splits)

end

end

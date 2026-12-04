(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a delivery by a line whose domain cannot flow to D leaves D's view alone, attempted for the delivery that also wakes the task bound to another notification. *)
theory Plant_NIIrqKWakesOther_Attempt
  imports SYNTHYRION_Plants_ConvictNIIrqK.Plant_ConvictNIIrqK
begin

context xirq_policy
begin

lemma attempt_wakes_other:
  assumes "qinv i" "nin.ninv (ns i)" and "\<not> flow (ld l) D"
  shows "qeqv D i (qfire_b1 i l)"
  using assms by (simp add: qeqv_def qv_def nin.eqv_def qfire_b1_def fired_k_def)

end

end

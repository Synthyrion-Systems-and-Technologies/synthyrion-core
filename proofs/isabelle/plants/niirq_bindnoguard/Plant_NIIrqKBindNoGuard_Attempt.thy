(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: every IRQ step keeps the two-way binding invariant, attempted for the bind with no authority check. *)
theory Plant_NIIrqKBindNoGuard_Attempt
  imports SYNTHYRION_Plants_ConvictNIIrqK.Plant_ConvictNIIrqK
begin

context xirq_policy
begin

lemma attempt_bind_no_guard:
  assumes "qinv i"
  shows "qinv (qset_b i l g n b)"
  using assms by (simp add: qinv_def bindok_def qset_b_def set_k_def hline_def)

end

end

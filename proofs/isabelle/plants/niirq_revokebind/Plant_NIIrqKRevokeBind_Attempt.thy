(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: every IRQ step keeps the invariant (every binding has a handler entry), attempted for the revoke that leaves the binding live. *)
theory Plant_NIIrqKRevokeBind_Attempt
  imports SYNTHYRION_Plants_ConvictNIIrqK.Plant_ConvictNIIrqK
begin

context xirq_policy
begin

lemma attempt_revoke_keeps_binding:
  assumes "qinv i"
  shows "qinv (qrevoke_b i l)"
  using assms by (simp add: qinv_def inv_i_def bindok_def qrevoke_b_def)

end

end

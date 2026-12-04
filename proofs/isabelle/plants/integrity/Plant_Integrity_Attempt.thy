(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: prove integrity for an operation that rewrites an arbitrary thread's TCB *)
theory Plant_Integrity_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_Convict
begin

lemma attempt_integrity:
  assumes "pas_refined G s"
  shows "integrity G (lab G t) s (bad_op s x)"
  using assms by (auto simp: integrity_def bad_op_def tcb_integrity_def)

end

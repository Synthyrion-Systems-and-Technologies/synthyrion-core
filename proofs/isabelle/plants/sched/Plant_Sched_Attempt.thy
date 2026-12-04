(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the priority theorem for a scheduler without the maximality condition *)
theory Plant_Sched_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_Convict
begin

lemma attempt_sched:
  assumes "sched_choice_bad s t" "tcbs s t = Some tc" "tcbs s t' = Some tc'" "runnable s t'"
    "tcb_dom tc' = cur_dom s"
  shows "tier (tcb_class tc') ≤ tier (tcb_class tc)"
  using assms by (auto simp: sched_choice_bad_def)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: local respect of the non-interference theorem for a restart that needs no authority over its target. *)
theory Plant_NI3Restart_Attempt
  imports SYNTHYRION_Plants_ConvictNI3.Plant_ConvictNI3
begin

lemma attempt_restart:
  assumes "ni_inv G idl s" "¬ lflow G (lab G t) u"
  shows "ni_eq G idl u s (bad_restart_any s tt)"
  using assms by (auto simp: ni_eq_def sched_pos_def cur_view_def bad_restart_any_def split: option.splits)

end

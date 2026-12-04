(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: local respect of the non-interference theorem for a capability copy that bypasses
   the policy.  The step changes a slot of label 0, which the client cannot flow to. *)
theory Plant_NICap_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictNI
begin

lemma attempt_capcopy:
  assumes "ni_inv G idl s" "¬ lflow G (lab G t) u"
  shows "ni_eq G idl u s (bad_copy_any s src dst)"
  using assms by (auto simp: ni_eq_def sched_pos_def cur_view_def bad_copy_any_def)

end

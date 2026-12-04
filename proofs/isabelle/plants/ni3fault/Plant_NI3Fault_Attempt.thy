(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: local respect of the non-interference theorem for a fault that blocks a thread other than the faulting one. *)
theory Plant_NI3Fault_Attempt
  imports SYNTHYRION_Plants_ConvictNI3.Plant_ConvictNI3
begin

lemma attempt_fault:
  assumes "ni_inv G idl s" "¬ lflow G (lab G t) u"
  shows "ni_eq G idl u s (bad_fault_other s tt f)"
  using assms by (auto simp: ni_eq_def sched_pos_def cur_view_def bad_fault_other_def split: option.splits)

end

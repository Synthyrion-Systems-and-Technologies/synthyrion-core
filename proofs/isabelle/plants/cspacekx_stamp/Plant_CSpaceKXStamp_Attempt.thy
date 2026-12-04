(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: removal by a stale reference changes nothing (stale_removal_is_a_no_op), attempted for the variant that ignores the stamp. *)
theory Plant_CSpaceKXStamp_Attempt
  imports SYNTHYRION_Plants_ConvictCSpaceKX.Plant_ConvictCSpaceKX
begin

lemma attempt_stamp:
  assumes "~ live_ref x r"
  shows "bad_remove_ref x r = Refused"
  using assms unfolding bad_remove_ref_def x_delete_def delete_k_def live_ref_def by (auto split: option.splits if_splits res.splits)

end

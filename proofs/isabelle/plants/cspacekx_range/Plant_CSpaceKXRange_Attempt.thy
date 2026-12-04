(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a derive only ever writes a slot inside its CNode (derive_dest_in_range), attempted for the variant without the bound. *)
theory Plant_CSpaceKXRange_Attempt
  imports SYNTHYRION_Plants_ConvictCSpaceKX.Plant_ConvictCSpaceKX
begin

lemma attempt_range:
  assumes "bad_derive_range s d src m b = Done s'"
  shows "valid_slot s d"
  using assms unfolding bad_derive_range_def empty_slot_def by (auto split: option.splits if_splits)

end

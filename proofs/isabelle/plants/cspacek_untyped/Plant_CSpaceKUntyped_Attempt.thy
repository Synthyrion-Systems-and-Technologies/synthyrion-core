(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a derive keeps the set of holders of a region with live children (derive_keeps_region_holders),
   attempted for the variant without the untyped refusal.  The attempt copies the shape of the real proof. *)
theory Plant_CSpaceKUntyped_Attempt
  imports SYNTHYRION_Plants_ConvictCSpaceK.Plant_ConvictCSpaceK
begin

lemma attempt_untyped:
  assumes "bad_derive_k s d src m b = Done s'" and "is_ut s rg" and "kids s rg"
  shows "caps_to s' rg = caps_to s rg"
  using assms
  by (auto simp: bad_derive_k_def caps_to_def empty_slot_def fun_upd_def ut_with_kids_def
           split: option.splits if_splits)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: contain leaves the survivors in the order they had (contain_keeps_the_survivors_order), attempted for the variant that
   rebuilds the ring in slot order. *)
theory Plant_CSpaceKXOrder_Attempt
  imports SYNTHYRION_Plants_ConvictCSpaceKX.Plant_ConvictCSpaceKX
begin

lemma attempt_order:
  assumes "bad_contain x R = Done x'" and "p ~: R"
  shows "ring x' p = filter (%c. c ~: R) (ring x p)"
  using assms unfolding bad_contain_def by (auto split: if_splits)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: after a retype the region has a live child (retype_makes_a_child), attempted for the variant that records the new object without
   a parent. *)
theory Plant_RetypeChild_Attempt
  imports SYNTHYRION_Plants_ConvictRetype.Plant_ConvictRetype
begin

lemma attempt_child:
  assumes "bad_apply_child rs us d cu ou ty n = rs'"
  shows "kid_pred (objs rs') (nobj cu)"
  using assms unfolding bad_apply_child_def kid_pred_def retype_apply_def
  by (auto simp: fun_upd_def)

end

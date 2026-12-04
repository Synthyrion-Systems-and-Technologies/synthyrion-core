(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: inv_caps preserved by an untyped reset that does not check the region is empty. *)
theory Plant_CapReset_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_capreset:
  assumes "inv_caps s" "bad_reset_op s us = Some s'"
  shows "inv_caps s'"
  using assms
  by (auto simp: bad_reset_op_def inv_caps_def free_range_def split: cap.splits)

end

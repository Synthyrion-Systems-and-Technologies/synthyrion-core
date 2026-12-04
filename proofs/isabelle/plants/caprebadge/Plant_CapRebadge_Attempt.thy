(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: inv_mono (hence badge-once) preserved by a mint that overwrites an existing badge. *)
theory Plant_CapRebadge_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_caprebadge:
  assumes "inv_caps s" "inv_mono s" "bad_rebadge_op s src dst rs b = Some s'"
  shows "inv_mono s'"
  using assms
  by (auto simp: bad_rebadge_op_def inv_mono_def edge_ok_def empty_slot_def derive_cap_def
           split: if_splits option.splits cap.splits)

end

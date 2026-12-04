(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: inv_mono (authority never grows down the derivation tree) preserved by a copy
   that escalates rights.  The attempt copies the shape of inv_mono_derive. *)
theory Plant_CapMono_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_capmono:
  assumes "inv_caps s" "inv_mono s" "bad_derive_op s src dst rs b = Some s'"
  shows "inv_mono s'"
  using assms
  by (auto simp: bad_derive_op_def inv_mono_def edge_ok_def empty_slot_def derive_cap_def
           split: if_splits option.splits cap.splits)

end

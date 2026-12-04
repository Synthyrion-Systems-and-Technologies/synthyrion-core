(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a new CNode starts with every slot empty whatever the memory held (retype_apply_cnode_starts_empty), attempted for the variant
   that takes the record area as found. *)
theory Plant_RetypeDirty_Attempt
  imports SYNTHYRION_Plants_ConvictRetype.Plant_ConvictRetype
begin

lemma attempt_dirty:
  shows "caps (rcs (bad_apply_dirty rs us d cu ou (OCNode bits) n)) (nextid rs, i) = None"
  unfolding bad_apply_dirty_def retype_apply_def
  by (auto simp: fun_upd_def)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the region tiling (tile_ok: children never overlap, all inside the handed-out part) is kept by a retype, attempted for the
   variant that does not advance the watermark. *)
theory Plant_RetypeMark_Attempt
  imports SYNTHYRION_Plants_ConvictRetype.Plant_ConvictRetype
begin

lemma attempt_mark:
  assumes "inv_rs rs" and "bad_apply_mark rs us d cu ou ty n = rs'" and "objs rs (nobj cu) = Some ou"
    and "otp ou = OUntyped" and "omark ou + n <= oframes ou" and "0 < n"
  shows "tile_ok rs'"
  using assms unfolding inv_rs_def tile_ok_def tile_objs_def bad_apply_mark_def retype_apply_def
  by (auto simp: fun_upd_def)

end

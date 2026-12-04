(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the capability of a retyped object never has more rights than the untyped capability it was made through (retype_cap_never_exceeds_the_untyped),
   attempted for the variant that gives the kind's rights whole. *)
theory Plant_RetypeCeiling_Attempt
  imports SYNTHYRION_Plants_ConvictRetype.Plant_ConvictRetype
begin

lemma attempt_ceiling:
  assumes "bad_apply_ceiling rs us d cu ou ty n = rs'" and "caps (rcs rs') d = Some nn"
  shows "nrts nn <= nrts cu"
  using assms unfolding bad_apply_ceiling_def retype_apply_def
  by (auto simp: fun_upd_def)

end

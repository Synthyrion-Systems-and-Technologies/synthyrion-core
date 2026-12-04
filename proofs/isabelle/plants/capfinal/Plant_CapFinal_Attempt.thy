(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: inv_caps preserved by a finalisation that ignores the capabilities still naming the object. *)
theory Plant_CapFinal_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_capfinal:
  assumes "inv_caps s"
  shows "inv_caps (bad_finalise s a)"
  using assms unfolding inv_caps_def bad_finalise_def
  by (auto simp: obj_exists_def valid_slot_def)

end

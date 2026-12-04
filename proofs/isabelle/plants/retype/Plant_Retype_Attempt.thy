(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: re-prove "retype preserves inv_caps" for the retype that forgets the watermark *)
theory Plant_Retype_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_Convict
begin

lemma attempt_retype:
  assumes "inv_caps s" "bad_retype s us dst ty = Some s'"
  shows "inv_caps s'"
  using assms by (auto simp: bad_retype_def inv_caps_def)

end

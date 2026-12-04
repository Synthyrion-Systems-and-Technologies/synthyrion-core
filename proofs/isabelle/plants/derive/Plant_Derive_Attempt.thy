(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: re-prove "derive preserves the policy" for the rights-escalating copy *)
theory Plant_Derive_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_Convict
begin

lemma attempt_derive:
  assumes "pas_cap_ok G n c" "bad_derive c rs b = Some c'"
  shows "pas_cap_ok G n c'"
  using assms by (cases c) (auto simp: bad_derive_def pas_cap_ok_def)

end

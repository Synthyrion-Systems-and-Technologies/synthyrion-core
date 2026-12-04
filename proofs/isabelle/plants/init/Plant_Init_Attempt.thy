(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the boot description conforms to a policy that does not let the client send *)
theory Plant_Init_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_Convict
begin

lemma attempt_init: "cd_ok G_bad d_ex"
  by (simp add: cd_ok_def d_ex_def pas_cap_ok_def)

end

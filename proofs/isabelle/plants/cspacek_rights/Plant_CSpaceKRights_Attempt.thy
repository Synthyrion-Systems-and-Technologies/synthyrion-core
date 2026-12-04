(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a by-pointer copy without WRITE on the destination path is Denied (copy_needs_path_rights),
   attempted for the variant that does not look at the path rights. *)
theory Plant_CSpaceKRights_Attempt
  imports SYNTHYRION_Plants_ConvictCSpaceK.Plant_ConvictCSpaceK
begin

lemma attempt_rights:
  assumes "Wr ~: vd | Rd ~: vs"
  shows "bad_cs_copy s d vd src vs m = Denied"
  using assms unfolding bad_cs_copy_def by auto

end

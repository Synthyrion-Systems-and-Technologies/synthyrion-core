(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the real property (a signal keeps every pending bit) attempted for the max-merge variant. *)
theory Plant_NtfnKMax_Attempt
  imports SYNTHYRION_Plants_ConvictNtfnK.Plant_ConvictNtfnK
begin

lemma attempt_max:
  assumes "ntfs s n = Some nf" "nwaiters nf = []" "bit (nword nf) i"
  shows "\<exists>nf'. ntfs (bad_raise_max s n b) n = Some nf' \<and> bit (nword nf') i"
  using assms by (simp add: bad_raise_max_def ntfs_upd_n)

end

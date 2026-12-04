(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a return by a server that no longer holds the context leaves the contexts alone, attempted for the return that does not check the holder. *)
theory Plant_NIScKSteal_Attempt
  imports SYNTHYRION_Plants_ConvictNIScK.Plant_ConvictNIScK
begin

lemma attempt_steal:
  assumes "dn s cl = Some sid" "slot_to s cl w" "\<not> (sid = cl \<or> sh s sid = Some w)"
  shows "so (sret_b2 s w cl) = so s"
  using assms by (simp add: sret_b2_def)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a server that already runs on a context keeps it (the donation refuses), attempted for the donation that does not check it. *)
theory Plant_NIScKFreeServer_Attempt
  imports SYNTHYRION_Plants_ConvictNIScK.Plant_ConvictNIScK
begin

lemma attempt_free_server:
  assumes "so s server \<noteq> None"
  shows "sdon_b1 s server cl = s"
  using assms by (simp add: sdon_b1_def)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a receive never overwrites an occupied slot of the receiver, attempted for the receive that installs into a slot the receiver did not offer. *)
theory Plant_NICapXKOverwrite_Attempt
  imports SYNTHYRION_Plants_ConvictNICapXK.Plant_ConvictNICapXK
begin

lemma attempt_overwrite:
  assumes "ck s t q = Some x"
  shows "ck (trecv_b2 s t first) t q = Some x"
  using assms by (cases "cp s t") (simp_all add: trecv_b2_def)

end

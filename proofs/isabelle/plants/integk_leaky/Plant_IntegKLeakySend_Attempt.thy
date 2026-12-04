(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: send_integrity (only the sender and the target rows change) attempted for the leaky send. *)
theory Plant_IntegKLeakySend_Attempt
  imports SYNTHYRION_Plants_ConvictIntegK.Plant_ConvictIntegK
begin

lemma attempt_leaky:
  assumes "bad_send_leaky s a t m b = SDone s'"
  shows "changed_ik s s' \<subseteq> {a, t}"
  using assms
  by (auto simp: bad_send_leaky_def send_k_def changed_ik_def cs_modk split: option.splits if_splits sres.splits)

end

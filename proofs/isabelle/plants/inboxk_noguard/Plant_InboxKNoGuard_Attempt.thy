(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the real property (send preserves inv_k) attempted for the variant without the outstanding-sends refusal.
   The attempt copies the shape of the real proof. *)
theory Plant_InboxKNoGuard_Attempt
  imports SYNTHYRION_Plants_ConvictInboxK.Plant_ConvictInboxK
begin

lemma attempt_noguard:
  assumes "inv_k s" and "bad_send_noguard s sdr tgt msg bdg = SDone s'"
  shows "inv_k s'"
  using assms
  by (auto simp: bad_send_noguard_def inv_k_def cs_modk split: option.splits if_splits)

end

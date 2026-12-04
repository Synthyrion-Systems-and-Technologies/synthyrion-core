(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the real property (exit preserves inv_k) attempted for the exit that drops the queued messages.
   The attempt copies the shape of the real proof's final step. *)
theory Plant_InboxKDropOnExit_Attempt
  imports SYNTHYRION_Plants_ConvictInboxK.Plant_ConvictInboxKExit
begin

lemma attempt_drop:
  assumes "inv_k s"
  shows "inv_k (bad_exit_drop s x)"
  using assms
  by (auto simp: bad_exit_drop_def Let_def inv_k_def cs_modk)

end

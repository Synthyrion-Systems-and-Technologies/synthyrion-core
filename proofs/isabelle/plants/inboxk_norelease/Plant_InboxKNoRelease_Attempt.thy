(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the real property (recv preserves inv_k) attempted for the variant that does not release the sender
   outstanding count.  The attempt copies the shape of the real proof. *)
theory Plant_InboxKNoRelease_Attempt
  imports SYNTHYRION_Plants_ConvictInboxK.Plant_ConvictInboxK
begin

lemma attempt_norelease:
  assumes "inv_k s" and "bad_recv_norelease s c obj fp = (r, s')"
  shows "inv_k s'"
  using assms
  by (auto simp: bad_recv_norelease_def inv_k_def front_rich_def split: list.splits dlv.splits if_splits)

end

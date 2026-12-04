(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: reply_is_one_shot (after a successful reply the same reply capability answers nothing) attempted for the
   reply that does not consume the slot. *)
theory Plant_CallKOneShot_Attempt
  imports SYNTHYRION_Plants_ConvictCallK.Plant_ConvictCallK
begin

lemma attempt_oneshot:
  assumes "bad_reply_keep s who cl sq m True = (COk, s')"
  shows "bad_reply_keep s' who cl sq m' True = (CInvalid, s')"
  using assms
  by (simp add: bad_reply_keep_def split: option.splits if_splits)

end

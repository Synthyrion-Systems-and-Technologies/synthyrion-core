(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the real property (a delivery masks the line until the ack) attempted for the variant that does not mask. *)
theory Plant_IrqKNoMask_Attempt
  imports SYNTHYRION_Plants_ConvictIrqK.Plant_ConvictIrqK
begin

lemma attempt_nomask:
  assumes "bad_fired_nomask s line = (DDelivered, s')"
  shows "line \<in> msk s'"
  using assms
  by (auto simp: bad_fired_nomask_def split: option.splits prod.splits if_splits)

end

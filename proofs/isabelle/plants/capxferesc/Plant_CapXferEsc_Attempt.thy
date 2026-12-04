(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: inv_mono preserved by a transfer that escalates rights. *)
theory Plant_CapXferEsc_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_xferesc:
  assumes "inv_caps s" "inv_mono s" "bad_transfer_escalate s epslot src dst = Some s'"
  shows "inv_mono s'"
  using assms
  by (auto simp: bad_transfer_escalate_def inv_mono_def edge_ok_def empty_slot_def split: if_splits cap.splits)

end

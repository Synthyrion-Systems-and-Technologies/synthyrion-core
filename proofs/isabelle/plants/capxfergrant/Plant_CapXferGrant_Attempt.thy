(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: transfer_requires_grant for a transfer that skips the Grant check. *)
theory Plant_CapXferGrant_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_xfergrant:
  assumes "bad_transfer_nogrant s epslot src dst = Some s'"
  shows "∃p bd r. caps s epslot = EndpointCap p bd r ∧ Grant ∈ r"
  using assms by (auto simp: bad_transfer_nogrant_def split: cap.splits)

end

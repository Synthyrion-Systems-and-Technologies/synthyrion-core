(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the real property (revoke preserves inv_i: a binding implies an issued handler) attempted for the variant
   that leaves the binding behind. *)
theory Plant_IrqKRevokeKeepsBind_Attempt
  imports SYNTHYRION_Plants_ConvictIrqK.Plant_ConvictIrqK
begin

lemma attempt_revoke_keeps_bind:
  assumes "inv_i s" "bad_revoke_keep_bind s c line = (r, s')"
  shows "inv_i s'"
  using assms
  by (auto simp: bad_revoke_keep_bind_def inv_i_def split: if_splits)

end

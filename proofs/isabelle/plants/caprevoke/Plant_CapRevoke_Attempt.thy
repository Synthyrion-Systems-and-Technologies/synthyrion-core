(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: revoke_exact (every descendant is emptied) for a revoke that only removes the
   direct children. *)
theory Plant_CapRevoke_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_caprevoke:
  assumes "inv_caps s" "bad_revoke_op s sl = Some s'"
  shows "∀x ∈ descendants s sl. caps s' x = NullCap"
  using assms
  by (auto simp: bad_revoke_op_def descendants_def cdt_rel_def split: if_splits)

end

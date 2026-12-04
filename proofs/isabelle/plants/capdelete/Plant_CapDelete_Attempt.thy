(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: delete_ancestry for a delete that orphans the children. *)
theory Plant_CapDelete_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_capdelete:
  assumes "inv_caps s" "bad_delete_op s sl = Some s'" "c ≠ sl" "a ≠ sl"
  shows "((c, a) ∈ (cdt_rel s')^+) = ((c, a) ∈ (cdt_rel s)^+)"
  using assms
  by (auto simp: bad_delete_op_def cdt_rel_def split: if_splits)

end

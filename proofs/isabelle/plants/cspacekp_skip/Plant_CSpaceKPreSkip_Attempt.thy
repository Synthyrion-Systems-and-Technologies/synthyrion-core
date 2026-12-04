(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: every revoke unit keeps the derivation-tree invariant (unit_step_inv), attempted for the step that skips a descendant. *)
theory Plant_CSpaceKPreSkip_Attempt
  imports SYNTHYRION_Plants_ConvictCSpaceKPre.Plant_ConvictCSpaceKPre
begin

lemma attempt_skip:
  assumes "bad_skip_step sl x x'" and "inv_k (ps x)"
  shows "inv_k (ps x')"
  using assms unfolding bad_skip_step_def inv_k_def desc_def cdt_rel_def
  by (auto simp: fun_upd_def)

end

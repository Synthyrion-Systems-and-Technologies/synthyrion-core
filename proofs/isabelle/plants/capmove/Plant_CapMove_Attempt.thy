(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: move_ancestry for a move that leaves the children pointing at the vacated slot. *)
theory Plant_CapMove_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_capmove:
  assumes "inv_caps s" "bad_move_op s src dst = Some s'" "c ≠ dst" "a ≠ dst"
  shows "((c, a) ∈ (cdt_rel s)^+) = ((mv_pi src dst c, mv_pi src dst a) ∈ (cdt_rel s')^+)"
  using assms
  by (auto simp: bad_move_op_def mv_pi_def cdt_rel_def split: if_splits)

end

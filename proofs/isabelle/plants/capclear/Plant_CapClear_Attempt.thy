(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: clear_cnode_ready (every slot empty afterwards) for a clear that skips the last slot. *)
theory Plant_CapClear_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_capclear:
  assumes "inv_caps s" "cnodes s a = Some n"
  shows "∀i. caps (bad_clear_cnode s a n) (a, i) = NullCap"
  using assms
  by (auto simp: bad_clear_cnode_def clear_slots_caps)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: after a cut at or beyond the commit word, recovery leaves the NEW slot (old_or_new_after_any_cut), attempted for the recovery that keeps the partial write. *)
theory Plant_CSpaceKSlotRecover_Attempt
  imports SYNTHYRION_Plants_ConvictCSpaceKSlot.Plant_ConvictCSpaceKSlot
begin

context slotjrn
begin

lemma attempt_recover:
  assumes "sd j0 = od" "sseal j0 = seal od" "length (jbody j0) = length od" "jcommit j0 = 0"
    and "length nd = length od" and "k <= length (wseq t nd)" and "length nd + 2 <= k"
  shows "sd (bad_recover (runw (take k (wseq t nd)) j0)) = nd & sseal (bad_recover (runw (take k (wseq t nd)) j0)) = seal nd"
  using assms unfolding bad_recover_def
  by simp

end

end

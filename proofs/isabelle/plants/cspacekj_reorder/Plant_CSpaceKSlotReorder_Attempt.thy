(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: whatever the cut, after recovery the slot is whole (the_slot_is_whole_and_old_or_new), attempted for the write order that rewrites the slot before the journal. *)
theory Plant_CSpaceKSlotReorder_Attempt
  imports SYNTHYRION_Plants_ConvictCSpaceKSlot.Plant_ConvictCSpaceKSlot
begin

context slotjrn
begin

lemma attempt_reorder:
  assumes "sd j0 = od" "sseal j0 = seal od" "length (jbody j0) = length od" "jcommit j0 = 0"
    and "length nd = length od" and "k <= length (wseq_bad t nd)"
  shows "whole (recover (runw (take k (wseq_bad t nd)) j0))"
  using assms unfolding whole_def
  by simp

end

end

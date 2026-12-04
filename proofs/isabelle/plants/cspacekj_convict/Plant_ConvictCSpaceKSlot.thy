(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for Synthyrion_CSpaceKSlot.  Each defines the routine with ONE rule removed and PROVES, on a one-word slot, that the broken variant leaves a slot that is not whole
   (new data beside the old check word: the state the object memory's one-word repair cannot fix).  Must build green.  The sessions SYNTHYRION_Plant_CSpaceKSlotRecover_Attempt and
   SYNTHYRION_Plant_CSpaceKSlotReorder_Attempt try to prove the real property (OLD or NEW after any cut) for the broken variant and must FAIL.
   plant_slot_recovery_skipped / plant_slot_write_reordered are the kernel features slotjrn.rs has for the same two faults. *)
theory Plant_ConvictCSpaceKSlot
  imports SYNTHYRION_CSpaceKSlot.Synthyrion_CSpaceKSlot
begin

context slotjrn
begin

(* plant 1: a recovery that KEEPS a partial write: it clears the commit word but never redoes the slot from the journal *)
definition bad_recover :: "jmem => jmem" where
  "bad_recover s == (if jcommit s = 0 then s else s(| jcommit := 0 |))"

(* plant 2: the writes in the wrong order: the slot is rewritten BEFORE the journal exists *)
definition wseq_bad :: "nat => nat list => wop list" where
  "wseq_bad t d == target_ops d @ body_ops d @ [WT t, WC (cw t d), WC 0]"

(* a one-word slot holding [1], about to become [2] *)
definition one_slot :: jmem where
  "one_slot == (| sd = [1], sseal = seal [1], jbody = [0], jtag = 0, jcommit = 0 |)"

lemma plant_bad_recover_leaves_new_data_beside_the_old_seal:
  assumes "seal [1] ~= seal [2]"
  shows "~ whole (bad_recover (runw (take 4 (wseq t [2])) one_slot))"
    and "sd (bad_recover (runw (take 4 (wseq t [2])) one_slot)) = [2]"
  using assms cw_nonzero
  unfolding bad_recover_def wseq_def body_ops_def target_ops_def one_slot_def whole_def runw_def
  by (simp_all add: upt_rec)

lemma the_real_recovery_finishes_the_same_cut:
  "sd (recover (runw (take 4 (wseq t [2])) one_slot)) = [2] & sseal (recover (runw (take 4 (wseq t [2])) one_slot)) = seal [2]"
proof -
  have "let r = recover (runw (take 4 (wseq t [2])) one_slot) in
           (4 <= length [2::nat] + 1 --> sd r = [1] & sseal r = seal [1])
         & (length [2::nat] + 2 <= 4 --> sd r = [2] & sseal r = seal [2]) & jcommit r = 0"
    by (rule old_or_new_after_any_cut[where od = "[1]" and nd = "[2]"])
       (simp_all add: one_slot_def wseq_def body_ops_def target_ops_def)
  then show ?thesis unfolding Let_def by simp
qed

lemma plant_reordered_writes_leave_a_mix_and_no_journal:
  assumes "seal [1] ~= seal [2]"
  shows "~ whole (recover (runw (take 1 (wseq_bad t [2])) one_slot))"
  using assms cw_nonzero
  unfolding wseq_bad_def body_ops_def target_ops_def one_slot_def whole_def runw_def recover_def recover_ops_def
  by (simp add: upt_rec)

end

end

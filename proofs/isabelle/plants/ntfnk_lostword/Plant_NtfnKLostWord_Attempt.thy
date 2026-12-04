(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the real property (the blocked waiter is handed the badge) attempted for the variant that hands 0. *)
theory Plant_NtfnKLostWord_Attempt
  imports SYNTHYRION_Plants_ConvictNtfnK.Plant_ConvictNtfnK
begin

lemma attempt_lost:
  assumes "inv_n s" "ntfs s n = Some nf" "nwaiters nf = w # r"
  shows "wg (bad_raise_lost s n b) w = Some (None, GGot b)"
  using assms
  by (auto simp: bad_raise_lost_def bad_handoff_def handoff_def wake_def wg_def tks_upd_t is_held_def inv_n_def
           split: option.splits if_splits)

end

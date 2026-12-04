(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: restart_inv (the call / fault invariant survives a restart) attempted for the restart that leaves the
   fault slot behind. *)
theory Plant_CallKRestart_Attempt
  imports SYNTHYRION_Plants_ConvictCallK.Plant_ConvictCallK
begin

lemma attempt_restart_keep:
  assumes "inv_c s" "bad_restart_keep s task wr = (r, s')"
  shows "inv_c s'"
  using assms
  by (auto simp: bad_restart_keep_def inv_c_def row_ok_def ct_modc cwake_def cheld_def split: option.splits if_splits)

end

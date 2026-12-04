(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the real property (a bound line keeps its binding when set_notification is called again) attempted for the
   variant without the already-bound refusal. *)
theory Plant_IrqKRebind_Attempt
  imports SYNTHYRION_Plants_ConvictIrqK.Plant_ConvictIrqK
begin

lemma attempt_rebind:
  assumes "bnd s l = Some x" "bad_set_rebind s rw line gen sg n b = (r, s')"
  shows "bnd s' l = Some x"
  using assms
  by (auto simp: bad_set_rebind_def hline_def split: hl.splits if_splits)

end

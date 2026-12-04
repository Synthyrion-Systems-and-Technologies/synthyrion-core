(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: resolve_guard_depth (a successful resolution respects the first-level guard) for a
   resolver that skips the guard check. *)
theory Plant_CapLookup_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictCspace
begin

lemma attempt_caplookup:
  assumes "bad_resolve c n bs = LFound x"
  shows "num (take (fst (c n)) bs) = fst (snd (c n))"
  using assms
  by (cases "c n") (auto simp: bad_resolve_def split: if_splits)

end

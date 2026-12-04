(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the scheduler invariant of the non-interference theorem for a domain tick that does
   not park the outgoing thread on the idle thread at a domain switch *)
theory Plant_Tick_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_Convict
begin

lemma attempt_tick:
  assumes "ni_inv G idl s"
  shows "ni_inv G idl (bad_tick s)"
  using assms by (auto simp: ni_inv_def bad_tick_def dom_advance_def Let_def)

end

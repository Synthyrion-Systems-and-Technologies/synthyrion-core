(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: an action whose domain cannot flow to u changes no row of u, attempted for the call that is run WITHOUT the endpoint authority check. *)
theory Plant_NICallKUnguardedCall_Attempt
  imports SYNTHYRION_Plants_ConvictNICallK.Plant_ConvictNICallK
begin

context nic_policy
begin

lemma attempt_unguarded_call:
  assumes "cinvc s" and "\<not> flow (dm c) D"
  shows "ceqv D s (snd (call_k s c t m g))"
  using assms by (simp add: ceqv_def call_k_def ct_modc split: option.splits)

end

end

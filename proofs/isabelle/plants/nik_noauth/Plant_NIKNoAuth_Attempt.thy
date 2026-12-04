(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the local-respect half of non-interference (an action by a domain that cannot flow to D leaves D's view
   unchanged) attempted for the send that skips the capability check. *)
theory Plant_NIKNoAuth_Attempt
  imports SYNTHYRION_Plants_ConvictNIK.Plant_ConvictNIK
begin

lemma attempt_noauth_local_respect:
  assumes "inbox_auth (\<lambda>a t::nat. False) s" "\<not> (a::nat) = D" "t = D"
  shows "p0.eqv D s (bad_nstep_noauth s (ASend a t m b))"
  using assms
  by (auto simp: bad_nstep_noauth_def p0.eqv_def send_k_def cs_modk split: option.splits if_splits sres.splits)

end

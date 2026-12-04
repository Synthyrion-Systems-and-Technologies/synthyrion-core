(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: a send leaves the sender's capability slots alone (the transfer is a copy), attempted for the transfer that moves the capability. *)
theory Plant_NICapXKMove_Attempt
  imports SYNTHYRION_Plants_ConvictNICapXK.Plant_ConvictNICapXK
begin

lemma attempt_move: "ck (tsend_move g s a t ps) = ck s"
  by (cases "mkents (ck s a) a ps") (simp_all add: tsend_move_def)

end

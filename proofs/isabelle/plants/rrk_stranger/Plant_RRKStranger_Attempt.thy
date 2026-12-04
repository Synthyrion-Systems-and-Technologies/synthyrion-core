(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the differential statement (fast route = slow path) attempted for the fast route that skips the receiver check. *)
theory Plant_RRKStranger_Attempt
  imports SYNTHYRION_Plants_ConvictReplyRecvK.Plant_ConvictReplyRecvK
begin

lemma attempt_stranger_fast:
  "bad_rrf_stranger s who cl sq m capok epok ft = reply_recv_k s who cl sq m capok epok ft"
  by (simp add: bad_rrf_stranger_def bad_fast_ok_stranger_def reply_recv_k_def reply_k_def split: option.splits if_splits)

end

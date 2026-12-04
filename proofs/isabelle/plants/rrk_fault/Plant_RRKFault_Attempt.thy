(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the differential statement attempted for the fast route that also takes a fault report. *)
theory Plant_RRKFault_Attempt
  imports SYNTHYRION_Plants_ConvictReplyRecvK.Plant_ConvictReplyRecvK
begin

lemma attempt_fault_fast:
  "bad_rrf_fault s who cl sq m capok epok ft = reply_recv_k s who cl sq m capok epok ft"
  by (simp add: bad_rrf_fault_def bad_fast_ok_fault_def reply_recv_k_def reply_k_def split: option.splits if_splits)

end

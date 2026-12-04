(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: local respect of the non-interference theorem for a send that writes a message into
   a thread of another partition without an endpoint. *)
theory Plant_NIIpc_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_ConvictNI
begin

lemma attempt_ipcdirect:
  assumes "ni_inv G idl s" "¬ lflow G (lab G t) u"
  shows "ni_eq G idl u s (bad_send_direct s r m)"
  using assms by (auto simp: ni_eq_def sched_pos_def cur_view_def bad_send_direct_def split: option.splits)

end

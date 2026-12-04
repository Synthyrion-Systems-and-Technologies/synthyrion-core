(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the IPC queue invariant for a send that enqueues the sender without blocking it *)
theory Plant_IpcInv_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_Convict
begin

lemma attempt_ipcinv:
  assumes "inv_ipc s"
  shows "inv_ipc (bad_send_nostate s t e)"
  using assms by (auto simp: inv_ipc_def inv_abs_def bad_send_nostate_def sendq_def tstate_def)

end

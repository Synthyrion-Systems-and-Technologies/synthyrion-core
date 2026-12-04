(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: preservation of the scheduler invariant (at most the current thread is Running) by a restart that makes the restarted thread Running. *)
theory Plant_NI3Sched_Attempt
  imports SYNTHYRION_Plants_ConvictNI3.Plant_ConvictNI3
begin

lemma attempt_sched:
  assumes "inv_sched s"
  shows "inv_sched (bad_restart_running s tt)"
  using assms by (auto simp: inv_sched_def tstate_def bad_restart_running_def split: option.splits)

end

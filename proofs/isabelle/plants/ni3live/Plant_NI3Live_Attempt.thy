(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: preservation of the IRQ-liveness invariant by an IRQ binding that does not check the notification exists. *)
theory Plant_NI3Live_Attempt
  imports SYNTHYRION_Plants_ConvictNI3.Plant_ConvictNI3
begin

lemma attempt_irqlive:
  assumes "irq_live s"
  shows "irq_live (bad_irq_bind s i n)"
  using assms by (simp add: irq_live_def bad_irq_bind_def)

end

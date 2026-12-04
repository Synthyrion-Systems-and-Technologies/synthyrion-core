(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: local respect of the non-interference theorem for a hardware IRQ delivery that masks an IRQ of another label. *)
theory Plant_NI3Irq_Attempt
  imports SYNTHYRION_Plants_ConvictNI3.Plant_ConvictNI3
begin

lemma attempt_irq:
  assumes "ni_inv G idl s" "¬ lflow G (ilab G i) u"
  shows "ni_eq G idl u s (bad_irq_mask_other s i)"
  using assms by (auto simp: ni_eq_def sched_pos_def cur_view_def bad_irq_mask_other_def)

end

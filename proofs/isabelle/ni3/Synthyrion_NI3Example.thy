(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 extended to fault, restart and IRQ: the invariant of kernel_noninterference3 is
   satisfiable -- the boot state of the worked client/server example satisfies it (no IRQ is bound, so
   every binding trivially names a live notification), so the theorem is not vacuous. *)
theory Synthyrion_NI3Example
  imports Synthyrion_NI3 SYNTHYRION_Core.Synthyrion_NI2Example
begin

lemma boot_irq_live: "irq_live (init_state d)"
  by (simp add: irq_live_def init_state_def)

lemma boot_ni3_inv: "ni3_inv G_ex 99 (init_state d_ex)"
  using boot_ni2_inv boot_irq_live by (simp add: ni3_inv_def)

text ‹The example's policy gives no flow from the client (label 1) to label 0, so the theorem has
  content: a client fault, restart or IRQ binding is invisible to label 0.›
lemma ex3_client_invisible_to_0: "¬ lflow G_ex (lab G_ex 11) 0"
  using ex_no_flow_1_0 by simp

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 extended: the invariant of kernel_noninterference2 is satisfiable -- the
   boot state of the worked client/server example satisfies it (the CDT is empty), so the theorem is
   not vacuous.  The example policy gives no flow from the client (label 1) to label 0. *)
theory Synthyrion_NI2Example
  imports Synthyrion_NI2 Synthyrion_NIExample
begin

lemma boot_pas_cdt: "pas_cdt G (init_state d)"
  by (simp add: pas_cdt_def init_state_def)

lemma boot_ni2_inv: "ni2_inv G_ex 99 (init_state d_ex)"
  using boot_ni_inv boot_pas_cdt by (simp add: ni2_inv_def)

lemma ex_reach: "(fe G_ex)^** 1 b ⟹ b = 1 ∨ b = 2 ∨ b = 3"
proof (induction rule: rtranclp_induct)
  case base then show ?case by simp
next
  case (step y z) then show ?case by (auto simp: fe_def split: if_splits)
qed

lemma ex_no_flow_1_0: "¬ lflow G_ex 1 0"
proof
  assume h: "lflow G_ex 1 0"
  then have "(fe G_ex)^** 1 0" by (simp add: lflow_def)
  from ex_reach[OF this] show False by simp
qed

end

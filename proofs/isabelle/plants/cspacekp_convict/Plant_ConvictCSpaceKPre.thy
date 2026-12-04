(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANT for Synthyrion_CSpaceKPre: a revoke step that SKIPS a descendant: it deletes a descendant that still has children (the deepest-last rule of revoke_ids is dropped),
   so its children are left pointing at an empty slot.  This theory must build green: it PROVES, on the concrete chain a <- b <- c, that the step breaks the derivation-tree
   invariant.  Session SYNTHYRION_Plant_CSpaceKPreSkip_Attempt tries to prove the real property (every unit keeps inv_k) for the broken step and must FAIL. *)
theory Plant_ConvictCSpaceKPre
  imports SYNTHYRION_CSpaceKPre.Synthyrion_CSpaceKPre
begin

definition bad_skip_step :: "slot => pstate => pstate => bool" where
  "bad_skip_step sl x x' == (EX l. l : desc (ps x) sl & x' = x(| ps := (ps x)(| caps := (caps (ps x))(l := None), par := (par (ps x))(l := None) |) |))"

definition chain_after_skip :: pstate where
  "chain_after_skip == (| ps = chain(| caps := (caps chain)((0, 1) := None), par := (par chain)((0, 1) := None) |), pend = 0 |)"

lemma the_skipping_step_is_a_step_on_the_chain:
  "bad_skip_step (0, 0) (| ps = chain, pend = 0 |) chain_after_skip"
proof -
  have "(0, 1) : desc chain (0, 0)" unfolding desc_def cdt_rel_def chain_def by (auto intro: r_into_trancl)
  then show ?thesis unfolding bad_skip_step_def chain_after_skip_def by (intro exI[of _ "(0, 1)"] conjI) simp_all
qed

lemma the_skipping_step_breaks_the_invariant: "~ inv_k (ps chain_after_skip)"
proof
  assume "inv_k (ps chain_after_skip)"
  then have i: "inv_k (chain(| caps := (caps chain)((0, 1) := None), par := (par chain)((0, 1) := None) |))" unfolding chain_after_skip_def by simp
  from inv_kD(2)[OF i, of "(0, 2)" "(0, 1)"] show False unfolding chain_def by simp
qed

lemma the_real_step_on_the_same_chain_keeps_the_invariant:
  "unit_step (0, 0) (| ps = chain, pend = 0 |) x' ==> inv_k (ps x')"
  using unit_step_inv[of "(0, 0)" "(| ps = chain, pend = 0 |)" x'] chain_sound by simp

end

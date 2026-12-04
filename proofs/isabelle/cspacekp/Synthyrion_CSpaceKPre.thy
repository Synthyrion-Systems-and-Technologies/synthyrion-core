(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: the PREEMPTIBLE REVOKE on the kernel-faithful capability model (PROOF-CSPACE, ruling PREEMPTIBLE-LONG-OPS-1).
   Kernel: cspace.rs revoke_ids(root, budget): `budget` units of work, each either PAYS one unit of queued destruction (step_work: the objects whose last capability went)
   or DELETES the deepest-last descendant (one revoke_leaf); the call returns Done when nothing is left, else More{remaining}; `Invalid` for a zero budget.
   Between calls anything may happen (a new derivation, a delete, another revoke): nothing blocks.
   MODEL: [pend] is the queue of destruction units (a deletion queues any finite number [k] of them: the object-memory teardown is not modelled, only its count); a UNIT is
   [pay] (pend = Suc n, pend := n) or [del] (pend = 0, one revoke_leaf of a leaf descendant, pend := k); a CALL runs n <= budget units and stops only at the budget or when
   nothing is left.  The leaf chosen and the number queued are nondeterministic, so everything proved holds for the kernel's order (deepest-last first) and every other.
   NOT MODELLED: the budget accounting inside a unit (what a unit costs), the cap-ring edit failures (a refused edit makes the step answer More, never Done: only adds refusals). *)
theory Synthyrion_CSpaceKPre
  imports SYNTHYRION_CSpaceK.Synthyrion_CSpaceK
begin

record pstate =
  ps   :: cstate
  pend :: nat

inductive unit_step :: "slot => pstate => pstate => bool" for sl where
  pay: "pend x = Suc n ==> unit_step sl x (x(| pend := n |))"
| del: "pend x = 0 ==> revoke_leaf (ps x) sl l = Done s' ==> unit_step sl x (x(| ps := s', pend := k |))"

definition fin_rev :: "slot => pstate => bool" where
  "fin_rev sl x == (desc (ps x) sl = {} & pend x = 0)"

inductive rrun :: "slot => nat => pstate => pstate => bool" for sl where
  run0: "rrun sl 0 x x"
| runS: "unit_step sl x x1 ==> rrun sl n x1 x' ==> rrun sl (Suc n) x x'"

(* one revoke CALL with budget b: it ran n <= b units and stopped at the budget or because nothing is left *)
definition rev_call :: "nat => slot => pstate => pstate => bool" where
  "rev_call b sl x x' == (EX n. n <= b & rrun sl n x x' & (n = b | fin_rev sl x'))"

(* the atomic revoke of the older model: every descendant goes, at once *)
definition atomic_revoke :: "cstate => slot => cstate" where
  "atomic_revoke s sl == s(| caps := (%z. if z : desc s sl then None else caps s z),
                             par := (%z. if z : desc s sl then None else par s z) |)"

lemma unit_stepE:
  assumes "unit_step sl x x'"
  obtains (pay2) n where "pend x = Suc n" "x' = x(| pend := n |)"
        | (del2) l s' k where "pend x = 0" "revoke_leaf (ps x) sl l = Done s'" "x' = x(| ps := s', pend := k |)"
  using assms by (cases rule: unit_step.cases) auto

section \<open>Facts about one deletion\<close>

lemma revoke_leaf_shape:
  assumes "revoke_leaf s sl l = Done s'"
  shows "l : desc s sl" and "~ has_kid s l"
    and "s' = s(| caps := (caps s)(l := None), par := (par s)(l := None) |)"
  using assms unfolding revoke_leaf_def by (auto split: if_splits)

lemma desc_live: "inv_k s ==> desc s sl <= {x. caps s x ~= None}"
proof
  fix x assume inv: "inv_k s" and "x : desc s sl"
  then have "(x, sl) : (cdt_rel s)^+" by (simp add: desc_def)
  from tranclD[OF this] obtain z where "par s x = Some z" by (auto simp: cdt_rel_def)
  with inv_kD(2)[OF inv this] show "x : {x. caps s x ~= None}" by simp
qed

lemma desc_finite: "inv_k s ==> finite {x. caps s x ~= None} ==> finite (desc s sl)"
  by (rule finite_subset[OF desc_live]) simp_all

section \<open>(a) every unit keeps the derivation-tree invariant; (d) so no interruption exposes a broken state\<close>

lemma unit_step_inv: "unit_step sl x x' ==> inv_k (ps x) ==> inv_k (ps x')"
proof (induct rule: unit_step.induct)
  case (pay x n) then show ?case by simp
next
  case (del x l s' k)
  then show ?case using revoke_leaf_inv by simp
qed

lemma rrun_inv: "rrun sl n x x' ==> inv_k (ps x) ==> inv_k (ps x')"
  by (induct rule: rrun.induct) (use unit_step_inv in auto)

theorem rev_call_inv: "rev_call b sl x x' ==> inv_k (ps x) ==> inv_k (ps x')"
  unfolding rev_call_def using rrun_inv by blast

(* (d) EVERY intermediate state of a call, not only its end, satisfies the invariant *)
theorem every_intermediate_state_is_sound:
  "rrun sl n x x' ==> inv_k (ps x) ==> m <= n ==> EX x1. rrun sl m x x1 & inv_k (ps x1)"
proof (induct arbitrary: m rule: rrun.induct)
  case (run0 x) then show ?case by (auto intro: rrun.run0)
next
  case (runS x x1 n x')
  have u: "unit_step sl x x1" using runS(1) .
  have ih: "!!m. inv_k (ps x1) ==> m <= n ==> EX y. rrun sl m x1 y & inv_k (ps y)" using runS(3) .
  have iv: "inv_k (ps x)" using runS(4) .
  have mle: "m <= Suc n" using runS(5) .
  show ?case
  proof (cases m)
    case 0 then show ?thesis using iv by (auto intro: rrun.run0)
  next
    case (Suc m')
    have i1: "inv_k (ps x1)" by (rule unit_step_inv[OF u iv])
    from ih[of m'] i1 Suc mle obtain y where "rrun sl m' x1 y" "inv_k (ps y)" by auto
    then show ?thesis using Suc u by (auto intro: rrun.runS)
  qed
qed

(* anything may happen between two calls: a new derivation, a delete, a move, another revoke; the invariant holds after each, so after any interleaving *)
inductive any_step :: "slot => pstate => pstate => bool" for sl where
  a_unit: "unit_step sl x x' ==> any_step sl x x'"
| a_derive: "derive_k (ps x) d src m b = Done s' ==> any_step sl x (x(| ps := s' |))"
| a_mutate: "mutate_k (ps x) d src m b = Done s' ==> any_step sl x (x(| ps := s' |))"
| a_delete: "delete_k (ps x) sl2 = Done s' ==> any_step sl x (x(| ps := s' |))"

theorem interleaving_keeps_the_invariant: "any_step sl x x' ==> inv_k (ps x) ==> inv_k (ps x')"
proof (induct rule: any_step.induct)
  case (a_unit x x') then show ?case using unit_step_inv by blast
next
  case (a_derive x d src m b s') then show ?case using derive_k_inv by simp
next
  case (a_mutate x d src m b s') then show ?case using mutate_k_inv by simp
next
  case (a_delete x sl2 s') then show ?case using delete_k_inv by simp
qed

theorem any_interleaving_of_steps_is_sound: "(any_step sl)^** x x' ==> inv_k (ps x) ==> inv_k (ps x')"
  by (induct rule: rtranclp.induct) (use interleaving_keeps_the_invariant in auto)

section \<open>The frame: only descendants go; the revoked capability and everything outside its subtree is untouched\<close>

lemma unit_step_frame:
  assumes "unit_step sl x x'" and "inv_k (ps x)" and "z ~: desc (ps x) sl"
  shows "caps (ps x') z = caps (ps x) z & par (ps x') z = par (ps x) z & z ~: desc (ps x') sl"
  using assms(1)
proof (cases rule: unit_stepE)
  case (pay2 n) then show ?thesis using assms(3) by simp
next
  case (del2 l s' k)
  from revoke_leaf_shape[OF del2(2)] have ld: "l : desc (ps x) sl" and sh: "s' = (ps x)(| caps := (caps (ps x))(l := None), par := (par (ps x))(l := None) |)" by simp_all
  have zl: "z ~= l" using assms(3) ld by blast
  have dd: "desc s' sl = desc (ps x) sl - {l}" using revoke_leaf_desc[OF del2(2)] .
  show ?thesis using zl assms(3) sh del2(3) dd by simp
qed

lemma rrun_frame:
  "rrun sl n x x' ==> inv_k (ps x) ==> z ~: desc (ps x) sl ==> caps (ps x') z = caps (ps x) z & par (ps x') z = par (ps x) z"
proof (induct arbitrary: z rule: rrun.induct)
  case (run0 x) then show ?case by simp
next
  case (runS x x1 n x')
  have u: "unit_step sl x x1" using runS(1) .
  have ih: "!!z. inv_k (ps x1) ==> z ~: desc (ps x1) sl ==> caps (ps x') z = caps (ps x1) z & par (ps x') z = par (ps x1) z" using runS(3) .
  have iv: "inv_k (ps x)" using runS(4) .
  have zn: "z ~: desc (ps x) sl" using runS(5) .
  from unit_step_frame[OF u iv zn] have f1: "caps (ps x1) z = caps (ps x) z" "par (ps x1) z = par (ps x) z" "z ~: desc (ps x1) sl" by simp_all
  from ih[OF unit_step_inv[OF u iv] f1(3)] f1(1,2) show ?case by simp
qed

section \<open>(b) progress: a step with work left exists, and every step strictly decreases a measure\<close>

lemma live_mono:
  assumes "unit_step sl x x'"
  shows "{z. caps (ps x') z ~= None} <= {z. caps (ps x) z ~= None}"
  using assms
proof (cases rule: unit_stepE)
  case (pay2 n) then show ?thesis by simp
next
  case (del2 l s' k)
  from revoke_leaf_shape[OF del2(2)] del2(3) show ?thesis by auto
qed

(* the measure: (number of descendants left, queued destruction units), compared lexicographically *)
definition meas :: "slot => pstate => nat * nat" where
  "meas sl x == (card (desc (ps x) sl), pend x)"

lemma unit_step_decreases:
  assumes "unit_step sl x x'" and "inv_k (ps x)" and "finite {z. caps (ps x) z ~= None}"
  shows "(meas sl x', meas sl x) : less_than <*lex*> less_than"
  using assms(1)
proof (cases rule: unit_stepE)
  case (pay2 n) then show ?thesis unfolding meas_def by simp
next
  case (del2 l s' k)
  have ld: "l : desc (ps x) sl" using revoke_leaf_shape(1)[OF del2(2)] .
  have fd: "finite (desc (ps x) sl)" using desc_finite[OF assms(2,3)] .
  have dd: "desc s' sl = desc (ps x) sl - {l}" using revoke_leaf_desc[OF del2(2)] .
  have "card (desc (ps x) sl - {l}) < card (desc (ps x) sl)" by (rule card_Diff1_less[OF fd ld])
  then have "card (desc s' sl) < card (desc (ps x) sl)" using dd by simp
  then show ?thesis unfolding meas_def using del2(3) by simp
qed

theorem a_revoke_unit_always_terminates:
  "wf {(x', x). unit_step sl x x' & inv_k (ps x) & finite {z. caps (ps x) z ~= None}}"
proof -
  have sub: "{(x', x). unit_step sl x x' & inv_k (ps x) & finite {z. caps (ps x) z ~= None}} <= inv_image (less_than <*lex*> less_than) (meas sl)"
  proof
    fix q assume "q : {(x', x). unit_step sl x x' & inv_k (ps x) & finite {z. caps (ps x) z ~= None}}"
    then obtain x' x where q: "q = (x', x)" and h1: "unit_step sl x x'" and h2: "inv_k (ps x)" and h3: "finite {z. caps (ps x) z ~= None}" by auto
    show "q : inv_image (less_than <*lex*> less_than) (meas sl)"
      using unit_step_decreases[OF h1 h2 h3] q by (simp add: inv_image_def)
  qed
  show ?thesis by (rule wf_subset[OF wf_inv_image[OF wf_lex_prod[OF wf_less_than wf_less_than]] sub])
qed

theorem a_step_exists_while_work_is_left:
  assumes "inv_k (ps x)" and "finite {z. caps (ps x) z ~= None}" and "~ fin_rev sl x"
  shows "EX x'. unit_step sl x x'"
proof (cases "pend x")
  case (Suc n) then show ?thesis by (auto intro: unit_step.pay)
next
  case 0
  with assms(3) have ne: "desc (ps x) sl ~= {}" unfolding fin_rev_def by simp
  from leaf_exists[OF assms(1,2) ne] obtain l where ld: "l : desc (ps x) sl" and lf: "~ has_kid (ps x) l" by blast
  have "revoke_leaf (ps x) sl l = Done ((ps x)(| caps := (caps (ps x))(l := None), par := (par (ps x))(l := None) |))"
    using ld lf unfolding revoke_leaf_def by simp
  with 0 show ?thesis by (auto intro: unit_step.del[where k = 0])
qed

theorem no_step_when_nothing_is_left: "fin_rev sl x ==> ~ unit_step sl x x'"
proof
  assume f: "fin_rev sl x" and u: "unit_step sl x x'"
  from u show False
  proof (cases rule: unit_stepE)
    case (pay2 n) with f show False unfolding fin_rev_def by simp
  next
    case (del2 l s' k) with f revoke_leaf_shape(1)[OF del2(2)] show False unfolding fin_rev_def by simp
  qed
qed

(* so repeated calls terminate: from any sound finite state a run reaches 'nothing left' *)
theorem repeated_calls_reach_the_end:
  "inv_k (ps x) ==> finite {z. caps (ps x) z ~= None} ==> EX n x'. rrun sl n x x' & fin_rev sl x'"
proof (induct x rule: wf_induct[OF a_revoke_unit_always_terminates[of sl]])
  case (1 x)
  show ?case
  proof (cases "fin_rev sl x")
    case True then show ?thesis by (auto intro: rrun.run0)
  next
    case False
    from a_step_exists_while_work_is_left[OF 1(2,3) False] obtain x1 where u: "unit_step sl x x1" by blast
    have i1: "inv_k (ps x1)" by (rule unit_step_inv[OF u 1(2)])
    have f1: "finite {z. caps (ps x1) z ~= None}" using live_mono[OF u] 1(3) by (rule finite_subset)
    have "(x1, x) : {(x', x). unit_step sl x x' & inv_k (ps x) & finite {z. caps (ps x) z ~= None}}" using u 1(2,3) by simp
    from 1(1)[rule_format, OF this i1 f1] obtain n x' where "rrun sl n x1 x'" "fin_rev sl x'" by blast
    with u show ?thesis by (auto intro: rrun.runS)
  qed
qed

section \<open>(c) the composition of budgeted steps equals the atomic revoke\<close>

lemma atomic_revoke_when_nothing_is_left: "desc s sl = {} ==> atomic_revoke s sl = s"
  unfolding atomic_revoke_def by simp

lemma unit_step_keeps_the_atomic_result:
  assumes "unit_step sl x x'" and "inv_k (ps x)"
  shows "atomic_revoke (ps x') sl = atomic_revoke (ps x) sl"
  using assms(1)
proof (cases rule: unit_stepE)
  case (pay2 n) then show ?thesis by simp
next
  case (del2 l s' k)
  from revoke_leaf_shape[OF del2(2)] have ld: "l : desc (ps x) sl" and sh: "s' = (ps x)(| caps := (caps (ps x))(l := None), par := (par (ps x))(l := None) |)" by simp_all
  have dd: "desc s' sl = desc (ps x) sl - {l}" using revoke_leaf_desc[OF del2(2)] .
  have c: "(%z. if z : desc s' sl then None else caps s' z) = (%z. if z : desc (ps x) sl then None else caps (ps x) z)"
  proof (rule ext)
    fix z show "(if z : desc s' sl then None else caps s' z) = (if z : desc (ps x) sl then None else caps (ps x) z)"
      using dd sh ld by (cases "z = l") auto
  qed
  have p: "(%z. if z : desc s' sl then None else par s' z) = (%z. if z : desc (ps x) sl then None else par (ps x) z)"
  proof (rule ext)
    fix z show "(if z : desc s' sl then None else par s' z) = (if z : desc (ps x) sl then None else par (ps x) z)"
      using dd sh ld by (cases "z = l") auto
  qed
  have psx: "ps x' = s'" using del2(3) by simp
  have e: "atomic_revoke s' sl = (ps x)(| caps := (%z. if z : desc s' sl then None else caps s' z), par := (%z. if z : desc s' sl then None else par s' z) |)"
    unfolding atomic_revoke_def by (simp add: sh)
  show ?thesis using psx e c p unfolding atomic_revoke_def[of "ps x" sl] by simp
qed

lemma rrun_keeps_the_atomic_result:
  "rrun sl n x x' ==> inv_k (ps x) ==> atomic_revoke (ps x') sl = atomic_revoke (ps x) sl"
proof (induct rule: rrun.induct)
  case (run0 x) then show ?case by simp
next
  case (runS x x1 n x')
  have u: "unit_step sl x x1" using runS(1) .
  have ih: "inv_k (ps x1) ==> atomic_revoke (ps x') sl = atomic_revoke (ps x1) sl" using runS(3) .
  have iv: "inv_k (ps x)" using runS(4) .
  from unit_step_keeps_the_atomic_result[OF u iv] ih[OF unit_step_inv[OF u iv]] show ?case by simp
qed

(* THE COMPOSITION THEOREM: however the calls are cut, whatever order the leaves go in, the state when nothing is left IS the atomic revoke *)
theorem composition_of_budgeted_steps_is_the_atomic_revoke:
  assumes "rrun sl n x x'" and "fin_rev sl x'" and "inv_k (ps x)"
  shows "ps x' = atomic_revoke (ps x) sl"
proof -
  have "atomic_revoke (ps x') sl = atomic_revoke (ps x) sl" by (rule rrun_keeps_the_atomic_result[OF assms(1) assms(3)])
  moreover have "atomic_revoke (ps x') sl = ps x'" using assms(2) unfolding fin_rev_def by (intro atomic_revoke_when_nothing_is_left) simp
  ultimately show ?thesis by simp
qed

theorem a_finished_call_is_the_atomic_revoke:
  assumes "rev_call b sl x x'" and "fin_rev sl x'" and "inv_k (ps x)"
  shows "ps x' = atomic_revoke (ps x) sl"
  using assms unfolding rev_call_def by (blast intro: composition_of_budgeted_steps_is_the_atomic_revoke)

(* and the atomic revoke is itself sound, because a run to the end exists *)
theorem atomic_revoke_is_sound:
  assumes "inv_k s" and "finite {z. caps s z ~= None}"
  shows "inv_k (atomic_revoke s sl)"
proof -
  let ?x = "(| ps = s, pend = 0 |)"
  from repeated_calls_reach_the_end[of ?x sl] assms obtain n x' where r: "rrun sl n ?x x'" and f: "fin_rev sl x'" by auto
  have "ps x' = atomic_revoke s sl" using composition_of_budgeted_steps_is_the_atomic_revoke[OF r f] assms(1) by simp
  moreover have "inv_k (ps x')" using rrun_inv[OF r] assms(1) by simp
  ultimately show ?thesis by simp
qed

section \<open>Non-vacuity: a concrete chain a <- b <- c, revoked in budgeted calls\<close>

definition chain :: cstate where
  "chain == (| caps = (%sl. if sl = (0, 0) | sl = (0, 1) | sl = (0, 2) then Some (| nkind = KEp, nobj = 7, nrts = {Rd, Wr}, nbdg = 0 |) else None),
               par = (%sl. if sl = (0, 1) then Some (0, 0) else if sl = (0, 2) then Some (0, 1) else None),
               cnodes = (%c. if c = 0 then Some 4 else None), is_ut = (%r. False), kids = (%r. False) |)"

lemma chain_sound: "inv_k chain"
  unfolding inv_k_def chain_def valid_slot_def edge_inv_def edge_ok_def
  by (auto intro: exI[of _ "%sl::slot. snd sl"])

lemma a_step_exists_on_the_chain:
  "EX x'. unit_step (0, 0) (| ps = chain, pend = 0 |) x'"
proof -
  have fin: "finite {z. caps chain z ~= None}"
  proof -
    have "{z. caps chain z ~= None} <= {(0, 0), (0, 1), (0, 2)}" unfolding chain_def by auto
    then show ?thesis by (rule finite_subset) simp
  qed
  have nf: "~ fin_rev (0, 0) (| ps = chain, pend = 0 |)"
  proof
    assume "fin_rev (0, 0) (| ps = chain, pend = 0 |)"
    then have "desc chain (0, 0) = {}" unfolding fin_rev_def by simp
    moreover have "(0, 1) : desc chain (0, 0)"
      unfolding desc_def cdt_rel_def chain_def by (auto intro: r_into_trancl)
    ultimately show False by simp
  qed
  from a_step_exists_while_work_is_left[of "(| ps = chain, pend = 0 |)" "(0, 0)"] chain_sound fin nf show ?thesis by simp
qed

end

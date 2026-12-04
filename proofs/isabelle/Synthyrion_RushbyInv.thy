(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6 groundwork (2): the unwinding theorem relative to a state invariant.
   Local respect and step consistency are only required on states satisfying `inv`, and the
   step must preserve `inv`.  This is the form the kernel instance needs: the kernel's
   guarantees hold in states that satisfy the capability and policy invariants. *)
theory Synthyrion_RushbyInv
  imports Main
begin

locale unwinding_inv =
  fixes step  :: "'s ⇒ 'a ⇒ 's"
    and dom   :: "'a ⇒ 'd"
    and flow  :: "'d ⇒ 'd ⇒ bool"
    and equiv :: "'d ⇒ 's ⇒ 's ⇒ bool"
    and inv   :: "'s ⇒ bool"
  assumes flow_refl:  "flow d d"
    and flow_trans: "flow d1 d2 ⟹ flow d2 d3 ⟹ flow d1 d3"
    and eq_refl:  "equiv u s s"
    and eq_sym:   "equiv u s t ⟹ equiv u t s"
    and eq_trans: "equiv u s t ⟹ equiv u t r ⟹ equiv u s r"
    and inv_step: "inv s ⟹ inv (step s a)"
    and local_respect: "inv s ⟹ ¬ flow (dom a) u ⟹ equiv u s (step s a)"
    and step_consistency: "inv s ⟹ inv t ⟹ equiv (dom a) s t ⟹ equiv u s t ⟹ equiv u (step s a) (step t a)"
begin

fun run :: "'s ⇒ 'a list ⇒ 's" where
  "run s [] = s"
| "run s (a # as) = run (step s a) as"

definition purge :: "'d ⇒ 'a list ⇒ 'a list" where
  "purge u as ≡ filter (λa. flow (dom a) u) as"

lemma inv_run: "inv s ⟹ inv (run s as)"
  by (induction as arbitrary: s) (simp_all add: inv_step)

theorem noninterference:
  assumes ins: "inv s" and int: "inv t" and H: "∀v. flow v u ⟶ equiv v s t"
  shows "equiv u (run s as) (run t (purge u as))"
  using ins int H
proof (induction as arbitrary: s t)
  case Nil then show ?case using flow_refl by (simp add: purge_def)
next
  case (Cons a as)
  show ?case
  proof (cases "flow (dom a) u")
    case True
    have step_h: "∀v. flow v u ⟶ equiv v (step s a) (step t a)"
    proof (intro allI impI)
      fix v assume fv: "flow v u"
      show "equiv v (step s a) (step t a)"
      proof (cases "flow (dom a) v")
        case True
        have "equiv (dom a) s t" using Cons.prems(3) flow_trans[OF True fv] by blast
        moreover have "equiv v s t" using Cons.prems(3) fv by blast
        ultimately show ?thesis by (rule step_consistency[OF Cons.prems(1) Cons.prems(2)])
      next
        case False
        have "equiv v s (step s a)" by (rule local_respect[OF Cons.prems(1) False])
        moreover have "equiv v t (step t a)" by (rule local_respect[OF Cons.prems(2) False])
        moreover have "equiv v s t" using Cons.prems(3) fv by blast
        ultimately show ?thesis using eq_sym eq_trans by blast
      qed
    qed
    from Cons.IH[OF inv_step[OF Cons.prems(1)] inv_step[OF Cons.prems(2)] step_h] True show ?thesis
      by (simp add: purge_def)
  next
    case False
    have step_h: "∀v. flow v u ⟶ equiv v (step s a) t"
    proof (intro allI impI)
      fix v assume fv: "flow v u"
      have nf: "¬ flow (dom a) v" using False fv flow_trans by blast
      have "equiv v s (step s a)" by (rule local_respect[OF Cons.prems(1) nf])
      moreover have "equiv v s t" using Cons.prems(3) fv by blast
      ultimately show "equiv v (step s a) t" using eq_sym eq_trans by blast
    qed
    from Cons.IH[OF inv_step[OF Cons.prems(1)] Cons.prems(2) step_h] False show ?thesis
      by (simp add: purge_def)
  qed
qed

end

end

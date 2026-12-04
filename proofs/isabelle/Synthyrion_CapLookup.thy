(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, PROOF-CSPACE unit 4: guard/radix capability-pointer resolution.

   The model is the one synthyrion_kmath::cspace::model_resolve states for the two-level domain (root +
   one child, guards of 0..2 bits, radix 1..2, depths 1..=8, V-5xx resolution sweep), generalised to
   ANY number of levels and ANY guard/radix: a pointer is a list of bits, most significant first;
   each CNode consumes guard bits, then radix bits (the slot index), then either ends (the slot is
   the result) or descends through a CNode capability found in that slot.  Fault kinds as in the
   kernel: DepthMismatch (too few bits, or the slot cannot be descended into), GuardMismatch.

   Differences from the Rust model, stated: a CNode with guard bits + radix = 0 consumes nothing
   and is treated as DepthMismatch (the Rust sweep's domain has radix >= 1); the guard/radix of a
   CNode is a parameter `c :: oid => (guard bits, guard, radix)` here (the abstract kernel state
   of Synthyrion_State has only a slot count).

   Strength: UNBOUNDED (every guard/radix configuration, every depth, every tree), SPEC-LEVEL.  The
   bounded sweep over the real `Kernel::resolve_cptr` stays the code-level evidence. *)
theory Synthyrion_CapLookup
  imports Synthyrion_CapMove
begin

datatype lookup_res = LFound slot | LDepth | LGuard

type_synonym ccfg = "oid ⇒ nat × nat × nat"   ― ‹guard bits, guard value, radix›

definition num :: "bool list ⇒ nat" where
  "num bs ≡ foldl (λa b. 2 * a + (if b then 1 else 0)) 0 bs"

lemma num_snoc: "num (bs @ [b]) = 2 * num bs + (if b then 1 else 0)"
  by (simp add: num_def)

lemma num_lt: "num bs < 2 ^ length bs"
proof (induction bs rule: rev_induct)
  case Nil then show ?case by (simp add: num_def)
next
  case (snoc b bs)
  then show ?case by (cases b) (auto simp: num_snoc)
qed

function resolve :: "kstate ⇒ ccfg ⇒ oid ⇒ bool list ⇒ lookup_res" where
  "resolve s c n bs =
     (case c n of (gb, g, r) ⇒
        if gb + r = 0 ∨ length bs < gb + r then LDepth
        else if num (take gb bs) ≠ g then LGuard
        else (if drop (gb + r) bs = [] then LFound (n, num (take r (drop gb bs)))
              else (case caps s (n, num (take r (drop gb bs))) of
                      CNodeCap m ⇒ resolve s c m (drop (gb + r) bs)
                    | _ ⇒ LDepth)))"
  by auto
termination
  by (relation "measure (λ(s, c, n, bs). length bs)") auto

declare resolve.simps[simp del]


section ‹The first level: depth and guard are enforced›

theorem resolve_guard_depth:
  assumes "resolve s c n bs = LFound x"
  shows "length bs ≥ fst (c n) + snd (snd (c n)) ∧ fst (c n) + snd (snd (c n)) > 0
         ∧ num (take (fst (c n)) bs) = fst (snd (c n))"
  using assms
  by (cases "c n") (auto simp: resolve.simps[of s c n bs] split: if_splits cap.splits)

text ‹The first level, case by case (these are the cases of `model_resolve` in synthyrion_kmath::cspace).›
lemma fl_depth: "c n = (gb, g, r) ⟹ gb + r = 0 ∨ length bs < gb + r ⟹ resolve s c n bs = LDepth"
  by (auto simp: resolve.simps[of s c n bs])

lemma fl_guard:
  "c n = (gb, g, r) ⟹ 0 < gb + r ⟹ gb + r ≤ length bs ⟹ num (take gb bs) ≠ g ⟹ resolve s c n bs = LGuard"
  by (simp add: resolve.simps[of s c n bs])

lemma fl_found:
  "c n = (gb, g, r) ⟹ 0 < gb + r ⟹ length bs = gb + r ⟹ num (take gb bs) = g
     ⟹ resolve s c n bs = LFound (n, num (take r (drop gb bs)))"
  by (simp add: resolve.simps[of s c n bs])

lemma fl_nodescend:
  "c n = (gb, g, r) ⟹ 0 < gb + r ⟹ gb + r < length bs ⟹ num (take gb bs) = g
     ⟹ (∀k. caps s (n, num (take r (drop gb bs))) ≠ CNodeCap k) ⟹ resolve s c n bs = LDepth"
  by (cases "caps s (n, num (take r (drop gb bs)))") (auto simp: resolve.simps[of s c n bs])

lemma fl_descend:
  "c n = (gb, g, r) ⟹ 0 < gb + r ⟹ gb + r < length bs ⟹ num (take gb bs) = g
     ⟹ caps s (n, num (take r (drop gb bs))) = CNodeCap m
     ⟹ resolve s c n bs = resolve s c m (drop (gb + r) bs)"
  by (auto simp: resolve.simps[of s c n bs])

lemma resolve_found_top:
  assumes cn: "c n = (gb, g, r)" and res: "resolve s c n bs = LFound (m, i)" and e: "drop (gb + r) bs = []"
  shows "(m, i) = (n, num (take r (drop gb bs)))"
proof -
  from resolve_guard_depth[OF res] cn have f: "gb + r ≤ length bs" "0 < gb + r" "num (take gb bs) = g" by auto
  have len: "length bs = gb + r" using f(1) e by (simp add: drop_eq_Nil)
  from fl_found[of c n, OF cn f(2) len f(3)] res show ?thesis by simp
qed

section ‹Composition: descending is exactly resolution of the remainder›

lemma resolve_compose_aux:
  "∀n bs m i cs. length bs ≤ L ⟶ resolve s c n bs = LFound (m, i) ⟶ cs ≠ [] ⟶
     resolve s c n (bs @ cs) = (case caps s (m, i) of CNodeCap k ⇒ resolve s c k cs | _ ⇒ LDepth)"
proof (induction L)
  case 0
  show ?case
  proof (intro allI impI)
    fix n m i and bs cs :: "bool list" assume len0: "length bs ≤ 0" and res: "resolve s c n bs = LFound (m, i)"
    from resolve_guard_depth[OF res] have a: "fst (c n) + snd (snd (c n)) ≤ length bs"
      and b: "0 < fst (c n) + snd (snd (c n))" by auto
    from a b len0 have False by linarith
    then show "resolve s c n (bs @ cs) = (case caps s (m, i) of CNodeCap k ⇒ resolve s c k cs | _ ⇒ LDepth)" by simp
  qed
next
  case (Suc L)
  show ?case
  proof (intro allI impI)
    fix n m i and bs cs :: "bool list"
    assume len: "length bs ≤ Suc L" and res: "resolve s c n bs = LFound (m, i)" and cs: "cs ≠ []"
    obtain gb g r where cn: "c n = (gb, g, r)" by (cases "c n") auto
    from res cn have f: "0 < gb + r" "gb + r ≤ length bs" "num (take gb bs) = g"
      using resolve_guard_depth[OF res] by auto
    have f2: "gb + r ≤ length (bs @ cs)" using f by simp
    have tk: "take gb (bs @ cs) = take gb bs" using f by simp
    have idx: "take r (drop gb (bs @ cs)) = take r (drop gb bs)" using f by simp
    have dr: "drop (gb + r) (bs @ cs) = drop (gb + r) bs @ cs" using f by simp
    have gd: "num (take gb (bs @ cs)) = g" by (subst tk) (rule f(3))
    show "resolve s c n (bs @ cs) = (case caps s (m, i) of CNodeCap k ⇒ resolve s c k cs | _ ⇒ LDepth)"
    proof (cases "drop (gb + r) bs = []")
      case True
      from resolve_found_top[OF cn res True] have mi: "(m, i) = (n, num (take r (drop gb bs)))" .
      from True dr cs have ne: "drop (gb + r) (bs @ cs) ≠ []" by simp
      have lt: "gb + r < length (bs @ cs)" using ne[unfolded drop_eq_Nil] by (simp only: not_le)
      consider (cnc) k where "caps s (m, i) = CNodeCap k" | (ncn) "∀k. caps s (m, i) ≠ CNodeCap k"
        by (cases "caps s (m, i)") auto
      then show ?thesis
      proof cases
        case cnc
        with mi have ck: "caps s (n, num (take r (drop gb bs))) = CNodeCap k" by simp
        have ck': "caps s (n, num (take r (drop gb (bs @ cs)))) = CNodeCap k" by (subst idx) (rule ck)
        have "resolve s c n (bs @ cs) = resolve s c k (drop (gb + r) (bs @ cs))"
          using fl_descend[of c n, OF cn f(1) lt gd ck'] by (simp add: dr)
        also have "drop (gb + r) (bs @ cs) = cs" using True dr by simp
        finally show ?thesis using cnc by simp
      next
        case ncn
        with mi have nk: "∀k. caps s (n, num (take r (drop gb bs))) ≠ CNodeCap k" by simp
        have "resolve s c n (bs @ cs) = LDepth"
          by (rule fl_nodescend[of c n, OF cn f(1) lt gd]) (subst idx, rule nk)
        moreover have "(case caps s (m, i) of CNodeCap k ⇒ resolve s c k cs | _ ⇒ LDepth) = LDepth"
          using ncn by (cases "caps s (m, i)") auto
        ultimately show ?thesis by simp
      qed
    next
      case False
      then obtain k where ck: "caps s (n, num (take r (drop gb bs))) = CNodeCap k"
        and rr: "resolve s c k (drop (gb + r) bs) = LFound (m, i)"
        using res cn f by (auto simp: resolve.simps[of s c n bs] split: cap.splits)
      have shorter: "length (drop (gb + r) bs) ≤ L" unfolding length_drop using len f(1) f(2) by arith
      from False dr have ne: "drop (gb + r) (bs @ cs) ≠ []" by simp
      have lt: "gb + r < length (bs @ cs)" using ne[unfolded drop_eq_Nil] by (simp only: not_le)
      have ck': "caps s (n, num (take r (drop gb (bs @ cs)))) = CNodeCap k" by (subst idx) (rule ck)
      have "resolve s c n (bs @ cs) = resolve s c k (drop (gb + r) bs @ cs)"
        by (subst dr[symmetric]) (rule fl_descend[of c n, OF cn f(1) lt gd ck'])
      also have "… = (case caps s (m, i) of CNodeCap k' ⇒ resolve s c k' cs | _ ⇒ LDepth)"
        using Suc.IH shorter rr cs by blast
      finally show ?thesis .
    qed
  qed
qed

text ‹If a pointer prefix resolves to a slot, any longer pointer with that prefix is resolved by
  descending through the capability in that slot (or fails with DepthMismatch when the slot holds
  no CNode capability).  This is the multi-level statement the bounded two-level sweep checks only
  up to depth 8.›
theorem resolve_compose:
  assumes "resolve s c n bs = LFound (m, i)" and "cs ≠ []"
  shows "resolve s c n (bs @ cs) =
           (case caps s (m, i) of CNodeCap k ⇒ resolve s c k cs | _ ⇒ LDepth)"
  using resolve_compose_aux[of "length bs" s c] assms by blast

section ‹Soundness: a resolved slot is a real slot›

definition cfg_wf :: "kstate ⇒ ccfg ⇒ bool" where
  "cfg_wf s c ≡ ∀k sz. cnodes s k = Some sz ⟶ sz = 2 ^ snd (snd (c k))"

lemma resolve_valid_aux:
  assumes I: "inv_caps s" and W: "cfg_wf s c"
  shows "∀n bs m i. length bs ≤ L ⟶ cnodes s n ≠ None ⟶ resolve s c n bs = LFound (m, i) ⟶ valid_slot s (m, i)"
proof (induction L)
  case 0
  then show ?case using resolve_guard_depth by fastforce
next
  case (Suc L)
  show ?case
  proof (intro allI impI)
    fix n bs m i
    assume len: "length bs ≤ Suc L" and ex: "cnodes s n ≠ None" and res: "resolve s c n bs = LFound (m, i)"
    obtain gb g r where cn: "c n = (gb, g, r)" by (cases "c n") auto
    from res cn have f: "0 < gb + r" "gb + r ≤ length bs" "num (take gb bs) = g"
      using resolve_guard_depth[OF res] by auto
    have il: "num (take r (drop gb bs)) < 2 ^ r"
    proof -
      have "length (take r (drop gb bs)) = r" using f by simp
      with num_lt[of "take r (drop gb bs)"] show ?thesis by simp
    qed
    from ex obtain sz where sz: "cnodes s n = Some sz" by blast
    from W sz have "sz = 2 ^ snd (snd (c n))" unfolding cfg_wf_def by blast
    with cn have szr: "sz = 2 ^ r" by simp
    show "valid_slot s (m, i)"
    proof (cases "drop (gb + r) bs = []")
      case True
      from resolve_found_top[OF cn res True] have mi: "(m, i) = (n, num (take r (drop gb bs)))" .
      with sz szr il show ?thesis by (simp add: valid_slot_def)
    next
      case False
      then obtain k where ck: "caps s (n, num (take r (drop gb bs))) = CNodeCap k"
        and rr: "resolve s c k (drop (gb + r) bs) = LFound (m, i)"
        using res cn f by (auto simp: resolve.simps[of s c n bs] split: cap.splits)
      from inv_capsD(4)[OF I, of "(n, num (take r (drop gb bs)))"] ck have kx: "cnodes s k ≠ None" by simp
      have shorter: "length (drop (gb + r) bs) ≤ L" unfolding length_drop using len f(1) f(2) by arith
      from Suc.IH shorter kx rr show ?thesis by blast
    qed
  qed
qed

theorem resolve_valid_slot:
  assumes "inv_caps s" "cfg_wf s c" "cnodes s n ≠ None" "resolve s c n bs = LFound (m, i)"
  shows "valid_slot s (m, i)"
  using resolve_valid_aux[OF assms(1,2), of "length bs"] assms(3,4) by blast

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for PROOF-CSPACE (inv_mono, revoke_exact, delete_ancestry, badge_once).  Each defines a
   deliberately broken capability operation and PROVES, on a concrete state, that it violates
   the property the real operation is proved to keep.  This theory must build green; the
   sessions SYNTHYRION_Plant_CapMono_Attempt, SYNTHYRION_Plant_CapRebadge_Attempt, SYNTHYRION_Plant_CapDelete_Attempt
   and SYNTHYRION_Plant_CapRevoke_Attempt try to prove the real property for the broken variant and
   must FAIL. *)
theory Plant_ConvictCspace
  imports SYNTHYRION_Core.Synthyrion_CapLookup SYNTHYRION_Core.Synthyrion_CapFinal2 SYNTHYRION_Core.Synthyrion_InitExample
begin

text ‹Concrete states: the worked-example boot state with its slots (CNode 10, four slots) and
  derivation tree replaced.›
definition cs_a :: kstate where
  "cs_a ≡ (init_state d_ex)⦇
     caps := (λ_. NullCap)((10, 0) := EndpointCap 30 0 {Read}), cdt := (λ_. None) ⦈"

definition cs_b :: kstate where
  "cs_b ≡ (init_state d_ex)⦇
     caps := (λ_. NullCap)((10, 0) := EndpointCap 30 5 {Read, Write}), cdt := (λ_. None) ⦈"

text ‹A chain A <- B <- C (B derived from A, C derived from B).›
definition cs_chain :: kstate where
  "cs_chain ≡ (init_state d_ex)⦇
     caps := (λ_. NullCap)((10, 0) := EndpointCap 30 0 {Read, Write},
                            (10, 1) := EndpointCap 30 0 {Read, Write},
                            (10, 2) := EndpointCap 30 0 {Read}),
     cdt := (λ_. None)((10, 1) ↦ (10, 0), (10, 2) ↦ (10, 1)) ⦈"

lemma vs_init [simp]: "valid_slot (init_state d_ex) (10, k) = (k < 4)"
  by (simp add: valid_slot_def init_state_def d_ex_def)

lemma cs_valid_slots [simp]:
  "valid_slot cs_a (10, k) = (k < 4)" "valid_slot cs_b (10, k) = (k < 4)"
  "valid_slot cs_chain (10, k) = (k < 4)"
  by (simp_all add: cs_a_def cs_b_def cs_chain_def valid_slot_def init_state_def d_ex_def)

section ‹Plant 11: a copy that escalates rights (breaks inv_mono)›

definition bad_derive_op :: "kstate ⇒ slot ⇒ slot ⇒ right set ⇒ badge option ⇒ kstate option" where
  "bad_derive_op s src dst rs b ≡
     if valid_slot s src ∧ empty_slot s dst then
       (case (case caps s src of EndpointCap p bd r ⇒ Some (EndpointCap p bd rs)
                               | c ⇒ derive_cap c rs b) of
          None ⇒ None
        | Some c ⇒ Some (s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst := Some src) ⦈))
     else None"

lemma plant_mono_convicted:
  "inv_mono cs_a ∧ (∃s1. bad_derive_op cs_a (10, 0) (10, 1) {Read, Write} None = Some s1 ∧ ¬ inv_mono s1)"
proof
  show "inv_mono cs_a" by (simp add: inv_mono_def cs_a_def)
next
  have emp: "empty_slot cs_a (10, 1)" by (simp add: empty_slot_def cs_a_def)
  show "∃s1. bad_derive_op cs_a (10, 0) (10, 1) {Read, Write} None = Some s1 ∧ ¬ inv_mono s1"
    using emp by (auto simp: bad_derive_op_def cs_a_def inv_mono_def edge_ok_def)
qed

section ‹Plant 12: a mint that overwrites the badge of an already-badged capability›

definition bad_rebadge_op :: "kstate ⇒ slot ⇒ slot ⇒ right set ⇒ badge option ⇒ kstate option" where
  "bad_rebadge_op s src dst rs b ≡
     if valid_slot s src ∧ empty_slot s dst then
       (case (case caps s src of
                EndpointCap p bd r ⇒
                  if rs ⊆ r then Some (EndpointCap p (case b of None ⇒ bd | Some x ⇒ x) rs) else None
              | c ⇒ derive_cap c rs b) of
          None ⇒ None
        | Some c ⇒ Some (s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst := Some src) ⦈))
     else None"

lemma plant_rebadge_convicted:
  "inv_mono cs_b ∧ (∃s1. bad_rebadge_op cs_b (10, 0) (10, 1) {Read} (Some 7) = Some s1
        ∧ caps s1 (10, 1) = EndpointCap 30 7 {Read} ∧ ¬ inv_mono s1)"
proof
  show "inv_mono cs_b" by (simp add: inv_mono_def cs_b_def)
next
  have emp: "empty_slot cs_b (10, 1)" by (simp add: empty_slot_def cs_b_def)
  show "∃s1. bad_rebadge_op cs_b (10, 0) (10, 1) {Read} (Some 7) = Some s1
        ∧ caps s1 (10, 1) = EndpointCap 30 7 {Read} ∧ ¬ inv_mono s1"
    using emp by (auto simp: bad_rebadge_op_def cs_b_def inv_mono_def edge_ok_def)
qed

section ‹Plant 13: a delete that orphans the children instead of re-parenting them›

definition bad_delete_op :: "kstate ⇒ slot ⇒ kstate option" where
  "bad_delete_op s sl ≡
     if valid_slot s sl ∧ caps s sl ≠ NullCap then
       Some (s⦇ caps := (caps s)(sl := NullCap),
                cdt := (λx. if x = sl then None else if cdt s x = Some sl then None else cdt s x) ⦈)
     else None"

lemma no_edges_no_descendants: "(⋀x. cdt s x = None) ⟹ descendants s a = {}"
proof (rule equals0I)
  fix c assume h: "⋀x. cdt s x = None" and "c ∈ descendants s a"
  then have "(c, a) ∈ (cdt_rel s)^+" by (simp add: descendants_def)
  from tranclD[OF this] obtain z where "(c, z) ∈ cdt_rel s" by blast
  with h show False by (simp add: cdt_rel_def)
qed

lemma revoke_noop:
  assumes "⋀x. cdt s x = None" and "valid_slot s sl"
  shows "cap_revoke_op s sl = Some s"
proof -
  have d: "descendants s sl = {}" by (rule no_edges_no_descendants[OF assms(1)])
  have "cdt s = (λ_. None)" using assms(1) by (rule ext)
  with d assms(2) show ?thesis by (simp add: cap_revoke_op_def)
qed

lemma bad_delete_op_Some:
  "valid_slot s sl ⟹ caps s sl ≠ NullCap ⟹ bad_delete_op s sl =
     Some (s⦇ caps := (caps s)(sl := NullCap),
              cdt := (λx. if x = sl then None else if cdt s x = Some sl then None else cdt s x) ⦈)"
  by (simp add: bad_delete_op_def)

lemma plant_delete_convicted:
  "(∃s1. bad_delete_op cs_chain (10, 1) = Some s1
       ∧ ((10, 2), (10, 0)) ∈ (cdt_rel cs_chain)^+
       ∧ ((10, 2), (10, 0)) ∉ (cdt_rel s1)^+
       ∧ (∃s2. cap_revoke_op s1 (10, 0) = Some s2 ∧ caps s2 (10, 2) ≠ NullCap))"
proof -
  let ?s1 = "cs_chain⦇ caps := (caps cs_chain)((10, 1) := NullCap),
                cdt := (λx. if x = (10, 1) then None else if cdt cs_chain x = Some (10, 1) then None else cdt cs_chain x) ⦈"
  have op: "bad_delete_op cs_chain (10, 1) = Some ?s1"
  proof -
    have vs: "valid_slot cs_chain (10, 1)" by simp
    have nn: "caps cs_chain (10, 1) ≠ NullCap" by (simp add: cs_chain_def)
    from bad_delete_op_Some[OF vs nn] show ?thesis .
  qed
  have cd1: "⋀x. cdt ?s1 x = None" by (simp add: cs_chain_def)
  have t0: "((10, 2), (10, 0)) ∈ (cdt_rel cs_chain)^+"
  proof -
    have e1: "((10, 2), (10, 1)) ∈ cdt_rel cs_chain" by (simp add: cdt_rel_def cs_chain_def)
    have e2: "((10, 1), (10, 0)) ∈ cdt_rel cs_chain" by (simp add: cdt_rel_def cs_chain_def)
    from e1 e2 show ?thesis by (blast intro: trancl_into_trancl r_into_trancl)
  qed
  have t1: "((10, 2), (10, 0)) ∉ (cdt_rel ?s1)^+"
  proof
    assume "((10, 2), (10, 0)) ∈ (cdt_rel ?s1)^+"
    from tranclD[OF this] obtain z where "((10, 2), z) ∈ cdt_rel ?s1" by blast
    with cd1 show False by (simp add: cdt_rel_def)
  qed
  have rv: "cap_revoke_op ?s1 (10, 0) = Some ?s1"
    by (rule revoke_noop[OF cd1]) simp
  have "caps ?s1 (10, 2) ≠ NullCap" by (simp add: cs_chain_def)
  with op t0 t1 rv show ?thesis by blast
qed

section ‹Plant 14: a revoke that only removes the direct children (not the whole subtree)›

definition bad_revoke_op :: "kstate ⇒ slot ⇒ kstate option" where
  "bad_revoke_op s sl ≡
     if valid_slot s sl then
       Some (s⦇ caps := (λx. if cdt s x = Some sl then NullCap else caps s x),
                cdt := (λx. if cdt s x = Some sl then None else cdt s x) ⦈)
     else None"

lemma plant_revoke_convicted:
  "∃s1. bad_revoke_op cs_chain (10, 0) = Some s1 ∧ (10, 2) ∈ descendants cs_chain (10, 0)
        ∧ caps s1 (10, 2) ≠ NullCap"
proof -
  have e1: "((10, 2), (10, 1)) ∈ cdt_rel cs_chain" by (simp add: cdt_rel_def cs_chain_def)
  have e2: "((10, 1), (10, 0)) ∈ cdt_rel cs_chain" by (simp add: cdt_rel_def cs_chain_def)
  have "((10, 2), (10, 0)) ∈ (cdt_rel cs_chain)^+" using e1 e2 by (blast intro: trancl_into_trancl r_into_trancl)
  then show ?thesis by (auto simp: bad_revoke_op_def descendants_def cs_chain_def)
qed

section ‹Plant 15: a move that leaves the children pointing at the vacated source slot›

definition bad_move_op :: "kstate ⇒ slot ⇒ slot ⇒ kstate option" where
  "bad_move_op s src dst ≡
     if valid_slot s src ∧ empty_slot s dst ∧ caps s src ≠ NullCap then
       Some (s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None else if x = dst then cdt s src else cdt s x) ⦈)
     else None"

lemma bad_move_op_Some:
  "valid_slot s src ⟹ empty_slot s dst ⟹ caps s src ≠ NullCap ⟹ bad_move_op s src dst =
     Some (s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
              cdt := (λx. if x = src then None else if x = dst then cdt s src else cdt s x) ⦈)"
  by (simp add: bad_move_op_def)

lemma plant_move_convicted:
  "∃s1. bad_move_op cs_chain (10, 1) (10, 3) = Some s1
       ∧ ((10, 2), (10, 0)) ∈ (cdt_rel cs_chain)^+
       ∧ ((10, 2), (10, 0)) ∉ (cdt_rel s1)^+"
proof -
  have vs: "valid_slot cs_chain (10, 1)" by simp
  have em: "empty_slot cs_chain (10, 3)" by (simp add: empty_slot_def cs_chain_def)
  have nn: "caps cs_chain (10, 1) ≠ NullCap" by (simp add: cs_chain_def)
  note op = bad_move_op_Some[OF vs em nn]
  let ?s1 = "cs_chain⦇ caps := (caps cs_chain)((10, 3) := caps cs_chain (10, 1), (10, 1) := NullCap),
              cdt := (λx. if x = (10, 1) then None else if x = (10, 3) then cdt cs_chain (10, 1) else cdt cs_chain x) ⦈"
  have t0: "((10, 2), (10, 0)) ∈ (cdt_rel cs_chain)^+"
  proof -
    have e1: "((10, 2), (10, 1)) ∈ cdt_rel cs_chain" by (simp add: cdt_rel_def cs_chain_def)
    have e2: "((10, 1), (10, 0)) ∈ cdt_rel cs_chain" by (simp add: cdt_rel_def cs_chain_def)
    from e1 e2 show ?thesis by (blast intro: trancl_into_trancl r_into_trancl)
  qed
  have c2: "cdt ?s1 (10, 2) = Some (10, 1)" by (simp add: cs_chain_def)
  have c1: "cdt ?s1 (10, 1) = None" by simp
  have reach: "⋀y. ((10, 2), y) ∈ (cdt_rel ?s1)^+ ⟹ y = (10, 1)"
  proof -
    fix y assume "((10, 2), y) ∈ (cdt_rel ?s1)^+"
    then show "y = (10, 1)"
    proof (induction rule: trancl_induct)
      case (base y) then show ?case using c2 by (simp add: cdt_rel_def)
    next
      case (step y z)
      from step.hyps(2) step.IH c1 show ?case by (simp add: cdt_rel_def)
    qed
  qed
  have t1: "((10, 2), (10, 0)) ∉ (cdt_rel ?s1)^+"
  proof
    assume "((10, 2), (10, 0)) ∈ (cdt_rel ?s1)^+"
    from reach[OF this] show False by simp
  qed
  from op t0 t1 show ?thesis by blast
qed

section ‹Plant 16: a pointer resolver that skips the guard check›

definition bad_resolve :: "ccfg ⇒ oid ⇒ bool list ⇒ lookup_res" where
  "bad_resolve c n bs ≡
     (case c n of (gb, g, r) ⇒
        if gb + r = 0 ∨ length bs < gb + r then LDepth
        else if drop (gb + r) bs = [] then LFound (n, num (take r (drop gb bs))) else LDepth)"

lemma plant_resolve_convicted:
  "bad_resolve (λ_. (1, 1, 1)) 10 [False, True] = LFound (10, 1)
   ∧ num (take 1 [False, True]) ≠ 1
   ∧ resolve cs_a (λ_. (1, 1, 1)) 10 [False, True] = LGuard"
proof -
  have n0: "num (take 1 [False, True]) = 0" by (simp add: num_def)
  have "resolve cs_a (λ_. (1, 1, 1)) 10 [False, True] = LGuard"
    by (rule fl_guard[of "λ_. (1, 1, 1)" 10 1 1 1]) (simp_all add: n0 num_def)
  then show ?thesis using n0 by (simp add: bad_resolve_def num_def)
qed

section ‹Plants 17-18: IPC capability transfer without the Grant check, and with escalated rights›

definition cs_x :: kstate where
  "cs_x ≡ (init_state d_ex)⦇
     caps := (λ_. NullCap)((10, 0) := EndpointCap 30 0 {Read},
                            (10, 1) := EndpointCap 31 0 {Read}),
     cdt := (λ_. None) ⦈"

lemma cs_x_valid [simp]: "valid_slot cs_x (10, k) = (k < 4)"
  by (simp add: cs_x_def valid_slot_def init_state_def d_ex_def)

text ‹Plant 17: the endpoint capability has no Grant right, the transfer goes through anyway.›
definition bad_transfer_nogrant :: "kstate ⇒ slot ⇒ slot ⇒ slot ⇒ kstate option" where
  "bad_transfer_nogrant s epslot src dst ≡
     (case caps s epslot of
        EndpointCap _ _ r ⇒ cap_derive_op s src dst (cap_rights (caps s src)) None
      | _ ⇒ None)"

lemma plant_transfer_nogrant_convicted:
  "cap_transfer_op cs_x (10, 0) (10, 1) (10, 2) = None
   ∧ (∃s1. bad_transfer_nogrant cs_x (10, 0) (10, 1) (10, 2) = Some s1)"
proof
  show "cap_transfer_op cs_x (10, 0) (10, 1) (10, 2) = None"
    by (simp add: cap_transfer_op_def cs_x_def)
next
  have emp: "empty_slot cs_x (10, 2)" by (simp add: empty_slot_def cs_x_def)
  show "∃s1. bad_transfer_nogrant cs_x (10, 0) (10, 1) (10, 2) = Some s1"
    using emp by (auto simp: bad_transfer_nogrant_def cap_derive_op_def cs_x_def derive_cap_def cap_rights_def)
qed

text ‹Plant 18: the transfer hands the receiver every right, not the source capability's.›
definition bad_transfer_escalate :: "kstate ⇒ slot ⇒ slot ⇒ slot ⇒ kstate option" where
  "bad_transfer_escalate s epslot src dst ≡
     (case caps s epslot of
        EndpointCap _ _ r ⇒
          if Grant ∈ r then
            (if valid_slot s src ∧ empty_slot s dst then
               (case caps s src of
                  EndpointCap p bd _ ⇒ Some (s⦇ caps := (caps s)(dst := EndpointCap p bd {Read, Write, Grant}),
                                              cdt := (cdt s)(dst := Some src) ⦈)
                | _ ⇒ None)
             else None)
          else None
      | _ ⇒ None)"

definition cs_y :: kstate where
  "cs_y ≡ (init_state d_ex)⦇
     caps := (λ_. NullCap)((10, 0) := EndpointCap 30 0 {Read, Grant},
                            (10, 1) := EndpointCap 31 0 {Read}),
     cdt := (λ_. None) ⦈"

lemma cs_y_valid [simp]: "valid_slot cs_y (10, k) = (k < 4)"
  by (simp add: cs_y_def valid_slot_def init_state_def d_ex_def)

lemma plant_transfer_escalate_convicted:
  "inv_mono cs_y ∧ (∃s1. bad_transfer_escalate cs_y (10, 0) (10, 1) (10, 2) = Some s1 ∧ ¬ inv_mono s1)"
proof
  show "inv_mono cs_y" by (simp add: inv_mono_def cs_y_def)
next
  have emp: "empty_slot cs_y (10, 2)" by (simp add: empty_slot_def cs_y_def)
  show "∃s1. bad_transfer_escalate cs_y (10, 0) (10, 1) (10, 2) = Some s1 ∧ ¬ inv_mono s1"
    using emp by (auto simp: bad_transfer_escalate_def cs_y_def inv_mono_def edge_ok_def)
qed

section ‹Plants 19-20: finalising an object that capabilities still name; resetting an untyped with a live object›

definition bad_finalise :: "kstate ⇒ oid ⇒ kstate" where
  "bad_finalise s a ≡ s⦇ cnodes := (cnodes s)(a := None), tcbs := (tcbs s)(a := None),
                eps := (eps s)(a := None), ntfns := (ntfns s)(a := None), vcpus := (vcpus s)(a := None) ⦈"

lemma plant_finalise_convicted:
  "inv_caps (init_state d_ex) ∧ finalise_obj (init_state d_ex) 11 = None
   ∧ ¬ inv_caps (bad_finalise (init_state d_ex) 11)"
proof (intro conjI)
  show "inv_caps (init_state d_ex)" using boot_example by blast
next
  have c: "caps (init_state d_ex) (10, 1) = ThreadCap 11" by (simp add: init_state_def d_ex_def)
  have n: "names_obj (caps (init_state d_ex) (10, 1)) 11" by (subst c) (simp add: names_obj_def)
  have "¬ finalise_ok (init_state d_ex) 11" using n unfolding finalise_ok_def by blast
  then show "finalise_obj (init_state d_ex) 11 = None" by (simp add: finalise_obj_def)
next
  show "¬ inv_caps (bad_finalise (init_state d_ex) 11)"
  proof
    assume inv: "inv_caps (bad_finalise (init_state d_ex) 11)"
    have c: "caps (bad_finalise (init_state d_ex) 11) (10, 1) = ThreadCap 11"
      by (simp add: bad_finalise_def init_state_def d_ex_def)
    from inv_capsD(4)[OF inv, of "(10, 1)"] c show False by (simp add: bad_finalise_def)
  qed
qed

definition bad_reset_op :: "kstate ⇒ slot ⇒ kstate option" where
  "bad_reset_op s us ≡ (case caps s us of UntypedCap b sz fr ⇒ Some (s⦇ caps := (caps s)(us := UntypedCap b sz 0) ⦈)
                        | _ ⇒ None)"

definition cs_u :: kstate where
  "cs_u ≡ (init_state d_ex)⦇
     caps := (λ_. NullCap)((10, 0) := UntypedCap 100 4 2),
     tcbs := (tcbs (init_state d_ex))(100 ↦ default_tcb), cdt := (λ_. None) ⦈"

lemma plant_reset_convicted:
  "reset_untyped cs_u (10, 0) = None
   ∧ (∃s1. bad_reset_op cs_u (10, 0) = Some s1 ∧ ¬ inv_caps s1)"
proof (intro conjI)
  have "¬ reset_ok cs_u (10, 0)"
    by (auto simp: reset_ok_def cs_u_def obj_exists_def intro: exI[of _ 100])
  then show "reset_untyped cs_u (10, 0) = None" by (simp add: reset_untyped_def cs_u_def)
next
  let ?s1 = "cs_u⦇ caps := (caps cs_u)((10, 0) := UntypedCap 100 4 0) ⦈"
  have op: "bad_reset_op cs_u (10, 0) = Some ?s1" by (simp add: bad_reset_op_def cs_u_def)
  have "¬ inv_caps ?s1"
  proof
    assume inv: "inv_caps ?s1"
    have c: "caps ?s1 (10, 0) = UntypedCap 100 4 0" by simp
    have a: "100 ∈ free_range 100 4 0" by (simp add: free_range_def)
    have ob: "obj_exists ?s1 100" by (simp add: obj_exists_def cs_u_def)
    from inv_capsD(5)[OF inv c a] ob show False by blast
  qed
  with op show "∃s1. bad_reset_op cs_u (10, 0) = Some s1 ∧ ¬ inv_caps s1" by blast
qed

section ‹Plant 21: a CNode clear that skips the last slot (the finalise guard would not hold)›

definition bad_clear_cnode :: "kstate ⇒ oid ⇒ nat ⇒ kstate" where
  "bad_clear_cnode s a n ≡ clear_slots s (map (λi. (a, i)) [0 ..< n - 1])"

lemma plant_clear_convicted:
  "inv_caps (init_state d_ex) ∧ cnodes (init_state d_ex) 10 = Some 4
   ∧ (∀i. caps (clear_cnode (init_state d_ex) 10 4) (10, i) = NullCap)
   ∧ caps (bad_clear_cnode (init_state d_ex) 10 3) (10, 2) ≠ NullCap"
proof (intro conjI)
  show "inv_caps (init_state d_ex)" using boot_example by blast
  show "cnodes (init_state d_ex) 10 = Some 4" by (simp add: init_state_def d_ex_def)
  show "∀i. caps (clear_cnode (init_state d_ex) 10 4) (10, i) = NullCap"
    using clear_cnode_ready[OF boot_example[THEN conjunct1]] by (simp add: init_state_def d_ex_def)
  have inv: "inv_caps (init_state d_ex)" using boot_example by blast
  have cp: "caps (bad_clear_cnode (init_state d_ex) 10 3) =
            (λx. if x ∈ set (map (λi. (10::nat, i)) [0 ..< 3 - 1]) then NullCap else caps (init_state d_ex) x)"
    unfolding bad_clear_cnode_def by (rule clear_slots_caps[OF inv])
  have c2: "caps (init_state d_ex) (10, 2) = CNodeCap 10" by (simp add: init_state_def d_ex_def)
  show "caps (bad_clear_cnode (init_state d_ex) 10 3) (10, 2) ≠ NullCap" using cp c2 by (auto simp: image_iff)
qed

end

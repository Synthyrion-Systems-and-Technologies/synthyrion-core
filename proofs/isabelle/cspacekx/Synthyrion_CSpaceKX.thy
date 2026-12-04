(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: the SCHED-STATE fixes F10, F11, F13 in the kernel-faithful capability model (PROOF-CSPACE).
   Written against the stack branch stack4 (tip 9d766e0b2) of crates/microkernel/src/cspace/{framenodes,capheal,linktree}.rs.
   F10  a stale-stamp reference is never the live record: the id of a capability carries its slot AND a stamp; a capability that is
        moved or re-created takes a NEW stamp, so a reference made earlier is dead even when the slot is filled again (remove_unchecked
        and heal compare the id of the record at the place).
   F11  a record slot at or past 2^radix reaches nothing (slot_addr bounds the slot): a slot outside its CNode holds nothing and no
        capability operation reads or writes it.
   F13  contain (the repair of a damaged record) rebuilds the sibling ring of each surviving parent in the SURVIVORS' OWN ORDER, not in
        slot order.
   F12 (a new CNode starts empty) is in Synthyrion_CSpaceRetype (retype_apply_cnode_starts_empty), where the CNode is created.
   The sibling ring is a LIST per parent: creation order, oldest first (linktree.rs).  Delete puts the deleted capability's children in
   its place in the ring of its parent (replace_with_children); a move keeps the place (rekey); a revoke removes a leaf.
   NOT MODELLED: the in-memory words (next/prev/first), the check that a stale reference reads as absent rather than damaged, the counted
   walk bounds, the repair of a record whose OWN children are damaged (contain is modelled for leaf records). *)
theory Synthyrion_CSpaceKX
  imports SYNTHYRION_CSpaceK.Synthyrion_CSpaceK
begin

section \<open>F11: a slot outside its CNode reaches nothing\<close>

lemma slot_outside_is_empty: "inv_k s ==> ~ valid_slot s sl ==> caps s sl = None"
  using inv_kD(3) by blast

lemma derive_dest_in_range: "derive_k s d src m b = Done s' ==> valid_slot s d"
  by (erule derive_k_shape) (simp add: empty_slot_def)

lemma derive_src_in_range: "inv_k s ==> derive_k s d src m b = Done s' ==> valid_slot s src"
  by (erule derive_k_shape) (use inv_kD(3) in blast)

lemma mutate_dest_in_range: "mutate_k s d src m b = Done s' ==> valid_slot s d"
  by (erule mutate_k_shape) (simp add: empty_slot_def)

lemma mutate_src_in_range: "inv_k s ==> mutate_k s d src m b = Done s' ==> valid_slot s src"
  by (erule mutate_k_shape) (use inv_kD(3) in blast)

lemma out_of_range_source_refused:
  "inv_k s ==> ~ valid_slot s src ==> derive_k s d src m b = Refused"
  using slot_outside_is_empty unfolding derive_k_def by simp

lemma out_of_range_dest_refused:
  "~ valid_slot s d ==> derive_k s d src m b = Refused"
  unfolding derive_k_def empty_slot_def by (simp split: option.splits)

section \<open>F10: stamps\<close>

record xstate =
  xs    :: cstate
  ring  :: "slot => slot list"
  stamp :: "slot => nat"
  nxt   :: nat

(* a reference to a capability: its slot and the stamp it had *)
definition live_ref :: "xstate => slot * nat => bool" where
  "live_ref x r == (caps (xs x) (fst r) ~= None & stamp x (fst r) = snd r)"

definition stamp_ok :: "xstate => bool" where
  "stamp_ok x == (ALL sl. caps (xs x) sl ~= None --> stamp x sl < nxt x)"

definition x_derive :: "xstate => slot => slot => right set => nat option => xstate res" where
  "x_derive x d src m b == (case derive_k (xs x) d src m b of
       Done s' => Done (x(| xs := s', ring := (ring x)(src := ring x src @ [d]),
                            stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |))
     | Refused => Refused | Denied => Denied)"

definition x_mutate :: "xstate => slot => slot => right set => nat option => xstate res" where
  "x_mutate x d src m b == (case mutate_k (xs x) d src m b of
       Done s' => Done (x(| xs := s',
                            ring := (%p. if p = src then []
                                         else if p = d then ring x src
                                         else map (%c. if c = src then d else c) (ring x p)),
                            stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |))
     | Refused => Refused | Denied => Denied)"

definition splice :: "slot list => slot => slot list => slot list" where
  "splice zs a ys == concat (map (%c. if c = a then ys else [c]) zs)"

definition x_delete :: "xstate => slot => xstate res" where
  "x_delete x sl == (case delete_k (xs x) sl of
       Done s' => Done (x(| xs := s',
                            ring := (%p. if p = sl then []
                                         else if par (xs x) sl = Some p then splice (ring x p) sl (ring x sl)
                                         else ring x p) |))
     | Refused => Refused | Denied => Denied)"

definition x_revoke_leaf :: "xstate => slot => slot => xstate res" where
  "x_revoke_leaf x sl l == (case revoke_leaf (xs x) sl l of
       Done s' => Done (x(| xs := s',
                            ring := (%p. if par (xs x) l = Some p then remove1 l (ring x p) else ring x p) |))
     | Refused => Refused | Denied => Denied)"

(* removal by REFERENCE (remove_unchecked / heal by id): the record is touched only when the reference is the live one *)
definition x_remove_ref :: "xstate => slot * nat => xstate res" where
  "x_remove_ref x r == (if live_ref x r then x_delete x (fst r) else Refused)"

lemma stamp_ok_derive: "stamp_ok x ==> x_derive x d src m b = Done x' ==> stamp_ok x'"
proof -
  assume ok: "stamp_ok x" and op: "x_derive x d src m b = Done x'"
  from op obtain s' where s': "derive_k (xs x) d src m b = Done s'"
    and x': "x' = x(| xs := s', ring := (ring x)(src := ring x src @ [d]), stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |)"
    unfolding x_derive_def by (auto split: res.splits)
  obtain n where sn: "caps (xs x) src = Some n" and emp: "empty_slot (xs x) d"
    and sh: "s' = (xs x)(| caps := (caps (xs x))(d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some y => y) |))),
                          par := (par (xs x))(d := Some src) |)"
    using derive_k_shape[OF s'] by blast
  show "stamp_ok x'"
    unfolding stamp_ok_def x'
  proof (intro allI impI)
    fix sl assume h: "caps (xs (x(| xs := s', ring := (ring x)(src := ring x src @ [d]), stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |))) sl ~= None"
    then have h1: "caps s' sl ~= None" by simp
    show "stamp (x(| xs := s', ring := (ring x)(src := ring x src @ [d]), stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |)) sl
          < nxt (x(| xs := s', ring := (ring x)(src := ring x src @ [d]), stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |))"
    proof (cases "sl = d")
      case True then show ?thesis by simp
    next
      case False
      with h1 sh have "caps (xs x) sl ~= None" by simp
      with ok have "stamp x sl < nxt x" unfolding stamp_ok_def by blast
      with False show ?thesis by simp
    qed
  qed
qed

(* a reference that was live after an operation was live before it: stamps are never reused, so a stale reference cannot be revived by
   filling its slot again.  [snd r < nxt x]: the reference was issued before (stamps come from the counter). *)
lemma derive_no_revival:
  assumes ok: "stamp_ok x" and op: "x_derive x d src m b = Done x'" and issued: "snd r < nxt x" and live: "live_ref x' r"
  shows "live_ref x r"
proof -
  from op obtain s' where s': "derive_k (xs x) d src m b = Done s'"
    and x': "x' = x(| xs := s', ring := (ring x)(src := ring x src @ [d]), stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |)"
    unfolding x_derive_def by (auto split: res.splits)
  obtain n where sh: "s' = (xs x)(| caps := (caps (xs x))(d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some y => y) |))),
                          par := (par (xs x))(d := Some src) |)" and emp: "empty_slot (xs x) d"
    using derive_k_shape[OF s'] by blast
  show ?thesis
  proof (cases "fst r = d")
    case True
    with live x' have "stamp x' (fst r) = nxt x" by (simp add: live_ref_def)
    with live issued x' True show ?thesis by (simp add: live_ref_def)
  next
    case False
    with live x' sh show ?thesis by (simp add: live_ref_def)
  qed
qed


section \<open>F10 continued: no operation revives a stale reference\<close>

lemma mutate_shape_x:
  assumes "x_mutate x d src m b = Done x'"
  obtains s' where "mutate_k (xs x) d src m b = Done s'"
    "x' = x(| xs := s',
              ring := (%p. if p = src then [] else if p = d then ring x src else map (%c. if c = src then d else c) (ring x p)),
              stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |)"
  using assms unfolding x_mutate_def by (auto split: res.splits)

lemma stamp_ok_mutate: "stamp_ok x ==> x_mutate x d src m b = Done x' ==> stamp_ok x'"
proof -
  assume ok: "stamp_ok x" and op: "x_mutate x d src m b = Done x'"
  from mutate_shape_x[OF op] obtain s' where s': "mutate_k (xs x) d src m b = Done s'" and x': "x' = x(| xs := s',
              ring := (%p. if p = src then [] else if p = d then ring x src else map (%c. if c = src then d else c) (ring x p)),
              stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |)" by blast
  obtain n where sh: "s' = (xs x)(| caps := (caps (xs x))(src := None, d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some y => y) |))),
        par := (%z. if z = src then None else map_option (%y. if y = src then d else y) (if z = d then par (xs x) src else par (xs x) z)) |)"
    using mutate_k_shape[OF s'] by blast
  show "stamp_ok x'" unfolding stamp_ok_def
  proof (intro allI impI)
    fix sl assume h: "caps (xs x') sl ~= None"
    have h1: "caps s' sl ~= None" using h x' by simp
    show "stamp x' sl < nxt x'"
    proof (cases "sl = d")
      case True then show ?thesis using x' by simp
    next
      case False
      with h1 sh have "caps (xs x) sl ~= None" by (cases "sl = src") simp_all
      with ok have "stamp x sl < nxt x" unfolding stamp_ok_def by blast
      with False x' show ?thesis by simp
    qed
  qed
qed

lemma mutate_no_revival:
  assumes op: "x_mutate x d src m b = Done x'" and issued: "snd r < nxt x" and live: "live_ref x' r"
  shows "live_ref x r"
proof -
  from mutate_shape_x[OF op] obtain s' where s': "mutate_k (xs x) d src m b = Done s'" and x': "x' = x(| xs := s',
              ring := (%p. if p = src then [] else if p = d then ring x src else map (%c. if c = src then d else c) (ring x p)),
              stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |)" by blast
  obtain n where sh: "s' = (xs x)(| caps := (caps (xs x))(src := None, d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some y => y) |))),
        par := (%z. if z = src then None else map_option (%y. if y = src then d else y) (if z = d then par (xs x) src else par (xs x) z)) |)"
    using mutate_k_shape[OF s'] by blast
  show ?thesis
  proof (cases "fst r = d")
    case True
    with live x' have "stamp x' (fst r) = nxt x" by (simp add: live_ref_def)
    with live issued x' True show ?thesis by (simp add: live_ref_def)
  next
    case dn: False
    show ?thesis
    proof (cases "fst r = src")
      case True with live x' sh dn show ?thesis by (simp add: live_ref_def)
    next
      case False with live x' sh dn show ?thesis by (simp add: live_ref_def)
    qed
  qed
qed

lemma delete_shape_x:
  assumes "x_delete x sl = Done x'"
  obtains s' where "delete_k (xs x) sl = Done s'"
    "x' = x(| xs := s', ring := (%p. if p = sl then [] else if par (xs x) sl = Some p then splice (ring x p) sl (ring x sl) else ring x p) |)"
  using assms unfolding x_delete_def by (auto split: res.splits)

lemma delete_no_revival:
  assumes op: "x_delete x sl = Done x'" and live: "live_ref x' r"
  shows "live_ref x r"
proof -
  from delete_shape_x[OF op] obtain s' where s': "delete_k (xs x) sl = Done s'" and x': "x' = x(| xs := s',
        ring := (%p. if p = sl then [] else if par (xs x) sl = Some p then splice (ring x p) sl (ring x sl) else ring x p) |)" by blast
  have cs: "!!z. caps s' z = (if z = sl then None else caps (xs x) z)"
    using s' unfolding delete_k_def by (auto split: option.splits if_splits)
  from live x' cs show ?thesis by (auto simp: live_ref_def split: if_splits)
qed

lemma revoke_shape_x:
  assumes "x_revoke_leaf x sl l = Done x'"
  obtains s' where "revoke_leaf (xs x) sl l = Done s'"
    "x' = x(| xs := s', ring := (%p. if par (xs x) l = Some p then remove1 l (ring x p) else ring x p) |)"
  using assms unfolding x_revoke_leaf_def by (auto split: res.splits)

lemma revoke_no_revival:
  assumes op: "x_revoke_leaf x sl l = Done x'" and live: "live_ref x' r"
  shows "live_ref x r"
proof -
  from revoke_shape_x[OF op] obtain s' where s': "revoke_leaf (xs x) sl l = Done s'" and x': "x' = x(| xs := s',
        ring := (%p. if par (xs x) l = Some p then remove1 l (ring x p) else ring x p) |)" by blast
  have cs: "!!z. caps s' z = (if z = l then None else caps (xs x) z)"
    using s' unfolding revoke_leaf_def by (auto split: if_splits)
  from live x' cs show ?thesis by (auto simp: live_ref_def split: if_splits)
qed

(* removal by reference: a stale reference touches nothing, even if its slot has been filled again *)
theorem stale_removal_is_a_no_op: "~ live_ref x r ==> x_remove_ref x r = Refused"
  unfolding x_remove_ref_def by simp

theorem live_removal_is_the_delete: "live_ref x r ==> x_remove_ref x r = x_delete x (fst r)"
  unfolding x_remove_ref_def by simp


section \<open>F13: the sibling ring keeps its order\<close>

definition ring_ok :: "xstate => bool" where
  "ring_ok x == (ALL p. distinct (ring x p) & set (ring x p) = {c. par (xs x) c = Some p})"

lemma ring_mem: "ring_ok x ==> (c : set (ring x p)) = (par (xs x) c = Some p)"
proof -
  assume h: "ring_ok x"
  have h2: "ALL p. distinct (ring x p) & set (ring x p) = {c. par (xs x) c = Some p}" using h unfolding ring_ok_def .
  from spec[OF h2, of p] show ?thesis by simp
qed

lemma ring_distinct: "ring_ok x ==> distinct (ring x p)"
proof -
  assume h: "ring_ok x"
  have h2: "ALL p. distinct (ring x p) & set (ring x p) = {c. par (xs x) c = Some p}" using h unfolding ring_ok_def .
  from spec[OF h2, of p] show ?thesis by simp
qed

lemma set_splice_sub: "set (splice zs a ys) <= set zs Un set ys"
  unfolding splice_def by (induct zs) auto

lemma splice_no: "a ~: set zs ==> splice zs a ys = zs"
  unfolding splice_def by (induct zs) auto

lemma set_splice: "distinct zs ==> a : set zs ==> set (splice zs a ys) = (set zs - {a}) Un set ys"
  unfolding splice_def by (induct zs) auto

lemma distinct_splice:
  "distinct zs ==> distinct ys ==> set ys Int set zs = {} ==> distinct (splice zs a ys)"
proof (induct zs)
  case Nil then show ?case unfolding splice_def by simp
next
  case (Cons c zs)
  have rest: "distinct (splice zs a ys)" using Cons by simp
  show ?case
  proof (cases "c = a")
    case True
    with Cons(2) have "a ~: set zs" by simp
    then have "splice zs a ys = zs" by (rule splice_no)
    with True Cons show ?thesis unfolding splice_def by auto
  next
    case False
    have "c ~: set (splice zs a ys)"
    proof
      assume "c : set (splice zs a ys)"
      then have "c : set zs | c : set ys" using set_splice_sub[of zs a ys] by blast
      with Cons(2) Cons(4) show False by auto
    qed
    with False rest show ?thesis unfolding splice_def by simp
  qed
qed

(* contain: the repair of damaged records.  The withdrawn records R are leaves; each parent that lost children has its ring rebuilt from the
   survivors IN THEIR OWN ORDER (capheal.rs ring_order, finding 13) *)
definition x_contain :: "xstate => slot set => xstate res" where
  "x_contain x R == (if (ALL l:R. caps (xs x) l ~= None & ~ has_kid (xs x) l)
      then Done (x(| xs := (xs x)(| caps := (%sl. if sl : R then None else caps (xs x) sl),
                                    par := (%sl. if sl : R then None else par (xs x) sl) |),
                     ring := (%p. if p : R then [] else filter (%c. c ~: R) (ring x p)) |))
      else Refused)"

lemma contain_shape:
  assumes "x_contain x R = Done x'"
  shows "ALL l:R. caps (xs x) l ~= None & ~ has_kid (xs x) l"
    and "x' = x(| xs := (xs x)(| caps := (%sl. if sl : R then None else caps (xs x) sl),
                                 par := (%sl. if sl : R then None else par (xs x) sl) |),
                  ring := (%p. if p : R then [] else filter (%c. c ~: R) (ring x p)) |)"
  using assms unfolding x_contain_def by (auto split: if_splits)

lemma contain_inv:
  assumes inv: "inv_k (xs x)" and op: "x_contain x R = Done x'"
  shows "inv_k (xs x')"
proof -
  note leaves = contain_shape(1)[OF op]
  note x' = contain_shape(2)[OF op]
  from inv_kD(1)[OF inv] obtain rk :: "slot => nat" where rk: "ALL c p. par (xs x) c = Some p --> rk p < rk c" by blast
  have nokid: "!!l c. l : R ==> par (xs x) c ~= Some l" using leaves unfolding has_kid_def by blast
  have pc: "!!z. par (xs x') z = (if z : R then None else par (xs x) z)" using x' by simp
  have cc: "!!z. caps (xs x') z = (if z : R then None else caps (xs x) z)" using x' by simp
  have cn: "cnodes (xs x') = cnodes (xs x)" and ut: "is_ut (xs x') = is_ut (xs x)" using x' by simp_all
  show ?thesis unfolding inv_k_def
  proof (intro conjI)
    show "EX rk'::slot => nat. ALL c p. par (xs x') c = Some p --> rk' p < rk' c"
    proof (rule exI[where x=rk], intro allI impI)
      fix c p assume h: "par (xs x') c = Some p"
      then have h0: "par (xs x) c = Some p" using pc by (auto split: if_splits)
      show "rk p < rk c" using rk h0 by blast
    qed
    show "ALL c p. par (xs x') c = Some p --> caps (xs x') c ~= None & caps (xs x') p ~= None"
    proof (intro allI impI)
      fix c p assume h: "par (xs x') c = Some p"
      then have h0: "par (xs x) c = Some p" and cn0: "c ~: R" using pc by (auto split: if_splits)
      have pn: "p ~: R" using nokid h0 by blast
      from inv_kD(2)[OF inv h0] have "caps (xs x) c ~= None" "caps (xs x) p ~= None" by simp_all
      with cn0 pn cc show "caps (xs x') c ~= None & caps (xs x') p ~= None" by simp
    qed
    show "ALL sl. caps (xs x') sl ~= None --> valid_slot (xs x') sl"
    proof (intro allI impI)
      fix sl assume h: "caps (xs x') sl ~= None"
      then have "caps (xs x) sl ~= None" using cc by (auto split: if_splits)
      from inv_kD(3)[OF inv this] show "valid_slot (xs x') sl" using cn unfolding valid_slot_def by simp
    qed
    show "ALL c p nc np. par (xs x') c = Some p --> caps (xs x') c = Some nc --> caps (xs x') p = Some np --> edge_inv (xs x') nc np"
    proof (intro allI impI)
      fix c p nc np assume h: "par (xs x') c = Some p" and hc: "caps (xs x') c = Some nc" and hp: "caps (xs x') p = Some np"
      then have h0: "par (xs x) c = Some p" and cn0: "c ~: R" using pc by (auto split: if_splits)
      have pn: "p ~: R" using nokid h0 by blast
      from hc cn0 cc have hc0: "caps (xs x) c = Some nc" by simp
      from hp pn cc have hp0: "caps (xs x) p = Some np" by simp
      from inv_kD(4)[OF inv h0 hc0 hp0] show "edge_inv (xs x') nc np" unfolding edge_inv_def using ut by simp
    qed
    show "ALL c p nc np. par (xs x') c = Some p --> caps (xs x') c = Some nc --> caps (xs x') p = Some np --> nrts nc <= nrts np"
    proof (intro allI impI)
      fix c p nc np assume h: "par (xs x') c = Some p" and hc: "caps (xs x') c = Some nc" and hp: "caps (xs x') p = Some np"
      then have h0: "par (xs x) c = Some p" and cn0: "c ~: R" using pc by (auto split: if_splits)
      have pn: "p ~: R" using nokid h0 by blast
      from hc cn0 cc have hc0: "caps (xs x) c = Some nc" by simp
      from hp pn cc have hp0: "caps (xs x) p = Some np" by simp
      show "nrts nc <= nrts np" by (rule inv_kD(5)[OF inv h0 hc0 hp0])
    qed
  qed
qed

section \<open>The ring is exactly the children, in order, through every operation\<close>

lemma par_empty_none: "inv_k s ==> caps s z = None ==> par s z = None"
  using inv_kD(2) by (cases "par s z") auto

lemma ring_ok_derive:
  assumes inv: "inv_k (xs x)" and rk: "ring_ok x" and op: "x_derive x d src m b = Done x'"
  shows "ring_ok x'"
proof -
  from op obtain s' where s': "derive_k (xs x) d src m b = Done s'"
    and x': "x' = x(| xs := s', ring := (ring x)(src := ring x src @ [d]), stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |)"
    unfolding x_derive_def by (auto split: res.splits)
  obtain n where emp: "empty_slot (xs x) d" and sh: "s' = (xs x)(| caps := (caps (xs x))(d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some y => y) |))),
                          par := (par (xs x))(d := Some src) |)"
    using derive_k_shape[OF s'] by blast
  have pd: "par (xs x) d = None" using par_empty_none[OF inv] emp unfolding empty_slot_def by blast
  have pn: "!!c. par s' c = (if c = d then Some src else par (xs x) c)" using sh by simp
  show ?thesis unfolding ring_ok_def
  proof (intro allI conjI)
    fix p
    show "distinct (ring x' p)"
    proof (cases "p = src")
      case True
      have "d ~: set (ring x src)" using ring_mem[OF rk, of d src] pd by simp
      with True x' ring_distinct[OF rk, of src] show ?thesis by simp
    next
      case False with x' ring_distinct[OF rk, of p] show ?thesis by simp
    qed
    show "set (ring x' p) = {c. par (xs x') c = Some p}"
    proof (rule set_eqI)
      fix c
      have rn: "(c : set (ring x p)) = (par (xs x) c = Some p)" by (rule ring_mem[OF rk])
      show "(c : set (ring x' p)) = (c : {c. par (xs x') c = Some p})"
      proof (cases "p = src")
        case True
        with x' have "set (ring x' p) = insert d (set (ring x src))" by simp
        moreover have "par (xs x') c = (if c = d then Some src else par (xs x) c)" using x' pn by simp
        ultimately show ?thesis using True ring_mem[OF rk, of c src] by (cases "c = d") auto
      next
        case False
        with x' have "ring x' p = ring x p" by simp
        moreover have "par (xs x') c = (if c = d then Some src else par (xs x) c)" using x' pn by simp
        ultimately show ?thesis using False rn pd by (cases "c = d") auto
      qed
    qed
  qed
qed

lemma ring_ok_revoke:
  assumes inv: "inv_k (xs x)" and rk: "ring_ok x" and op: "x_revoke_leaf x sl l = Done x'"
  shows "ring_ok x'"
proof -
  from revoke_shape_x[OF op] obtain s' where s': "revoke_leaf (xs x) sl l = Done s'"
    and x': "x' = x(| xs := s', ring := (%p. if par (xs x) l = Some p then remove1 l (ring x p) else ring x p) |)" by blast
  have ld: "l : desc (xs x) sl" and lf: "~ has_kid (xs x) l"
    and sh: "s' = (xs x)(| caps := (caps (xs x))(l := None), par := (par (xs x))(l := None) |)"
    using s' unfolding revoke_leaf_def by (auto split: if_splits)
  from ld have "(l, sl) : (cdt_rel (xs x))^+" by (simp add: desc_def)
  from tranclD[OF this] obtain q where q: "par (xs x) l = Some q" by (auto simp: cdt_rel_def)
  have pn: "!!c. par s' c = (if c = l then None else par (xs x) c)" using sh by simp
  show ?thesis unfolding ring_ok_def
  proof (intro allI conjI)
    fix p
    show "distinct (ring x' p)" using x' ring_distinct[OF rk, of p] by (simp add: distinct_remove1)
    show "set (ring x' p) = {c. par (xs x') c = Some p}"
    proof (rule set_eqI)
      fix c
      have rn: "(c : set (ring x p)) = (par (xs x) c = Some p)" by (rule ring_mem[OF rk])
      have pc: "par (xs x') c = (if c = l then None else par (xs x) c)" using x' pn by simp
      show "(c : set (ring x' p)) = (c : {c. par (xs x') c = Some p})"
      proof (cases "p = q")
        case True
        with x' q have "ring x' p = remove1 l (ring x p)" by simp
        moreover have "set (remove1 l (ring x p)) = set (ring x p) - {l}" using ring_distinct[OF rk, of p] by (simp add: set_remove1_eq)
        ultimately show ?thesis using rn pc by (cases "c = l") auto
      next
        case False
        with x' q have "ring x' p = ring x p" by simp
        moreover have "l ~: set (ring x p)" using ring_mem[OF rk, of l p] q False by simp
        ultimately show ?thesis using rn pc q False by (cases "c = l") auto
      qed
    qed
  qed
qed

lemma ring_ok_contain:
  assumes inv: "inv_k (xs x)" and rk: "ring_ok x" and op: "x_contain x R = Done x'"
  shows "ring_ok x'"
proof -
  note leaves = contain_shape(1)[OF op]
  note x' = contain_shape(2)[OF op]
  have nokid: "!!l c. l : R ==> par (xs x) c ~= Some l" using leaves unfolding has_kid_def by blast
  have pc: "!!z. par (xs x') z = (if z : R then None else par (xs x) z)" using x' by simp
  show ?thesis unfolding ring_ok_def
  proof (intro allI conjI)
    fix p
    show "distinct (ring x' p)" using x' ring_distinct[OF rk, of p] by simp
    show "set (ring x' p) = {c. par (xs x') c = Some p}"
    proof (rule set_eqI)
      fix c
      have rn: "(c : set (ring x p)) = (par (xs x) c = Some p)" by (rule ring_mem[OF rk])
      show "(c : set (ring x' p)) = (c : {c. par (xs x') c = Some p})"
      proof (cases "p : R")
        case True
        with x' have "ring x' p = []" by simp
        moreover have "par (xs x') c ~= Some p" using pc nokid True by (cases "c : R") auto
        ultimately show ?thesis by simp
      next
        case False
        with x' have "ring x' p = filter (%c. c ~: R) (ring x p)" by simp
        then show ?thesis using rn pc by (cases "c : R") auto
      qed
    qed
  qed
qed

(* THE ORDER (finding 13): contain leaves the survivors in the order they had *)
theorem contain_keeps_the_survivors_order:
  assumes op: "x_contain x R = Done x'" and "p ~: R"
  shows "ring x' p = filter (%c. c ~: R) (ring x p)"
proof -
  note x' = contain_shape(2)[OF op]
  show ?thesis using x' assms(2) by simp
qed


lemma delete_par_char:
  assumes sh: "!!z. par s' z = (if z = sl then None else (case par s z of None => None | Some p0 => if p0 = sl then par s sl else Some p0))"
  shows "(par s' c = Some p) = (c ~= sl & ((par s c = Some sl & par s sl = Some p) | (par s c = Some p & p ~= sl)))"
proof (cases "c = sl")
  case True then show ?thesis using sh by simp
next
  case False
  show ?thesis
  proof (cases "par s c")
    case None then show ?thesis using sh False by simp
  next
    case (Some p0)
    show ?thesis
    proof (cases "p0 = sl")
      case True
      have e: "par s' c = par s sl" using sh False Some True by simp
      have pcs: "par s c = Some sl" using Some True by simp
      have l: "(par s' c = Some p) = (par s sl = Some p)" using e by simp
      have r: "(c ~= sl & ((par s c = Some sl & par s sl = Some p) | (par s c = Some p & p ~= sl))) = (par s sl = Some p)"
        using pcs False by (auto simp: pcs False)
      show ?thesis using l r by simp
    next
      case nz: False
      have e: "par s' c = Some p0" using sh False Some nz by simp
      show ?thesis using e Some False nz by auto
    qed
  qed
qed

lemma ring_ok_delete:
  assumes inv: "inv_k (xs x)" and rk: "ring_ok x" and op: "x_delete x sl = Done x'"
  shows "ring_ok x'"
proof -
  from delete_shape_x[OF op] obtain s' where s': "delete_k (xs x) sl = Done s'"
    and x': "x' = x(| xs := s', ring := (%p. if p = sl then [] else if par (xs x) sl = Some p then splice (ring x p) sl (ring x sl) else ring x p) |)" by blast
  have pn: "!!z. par s' z = (if z = sl then None else (case par (xs x) z of None => None | Some p0 => if p0 = sl then par (xs x) sl else Some p0))"
    using s' unfolding delete_k_def by (auto split: option.splits if_splits)
  from inv_kD(1)[OF inv] obtain rkk :: "slot => nat" where rkk: "ALL c p. par (xs x) c = Some p --> rkk p < rkk c" by blast
  have psl: "!!q. par (xs x) sl = Some q ==> q ~= sl" using par_not_self[OF rkk] by blast
  show ?thesis unfolding ring_ok_def
  proof (intro allI conjI)
    fix p
    have mem: "!!c. (c : set (ring x p)) = (par (xs x) c = Some p)" by (rule ring_mem[OF rk])
    have dp: "distinct (ring x p)" by (rule ring_distinct[OF rk])
    show "distinct (ring x' p)"
    proof (cases "p = sl")
      case True with x' show ?thesis by simp
    next
      case nsl: False
      show ?thesis
      proof (cases "par (xs x) sl = Some p")
        case True
        have disj: "set (ring x sl) Int set (ring x p) = {}"
        proof (rule equalityI)
          show "set (ring x sl) Int set (ring x p) <= {}"
          proof
            fix c assume "c : set (ring x sl) Int set (ring x p)"
            then have "par (xs x) c = Some sl" "par (xs x) c = Some p" using ring_mem[OF rk] by auto
            then show "c : {}" using nsl by simp
          qed
        qed simp
        have "distinct (splice (ring x p) sl (ring x sl))"
          by (rule distinct_splice[OF dp ring_distinct[OF rk] disj])
        with x' True nsl show ?thesis by simp
      next
        case False with x' nsl dp show ?thesis by simp
      qed
    qed
    show "set (ring x' p) = {c. par (xs x') c = Some p}"
    proof (rule set_eqI)
      fix c
      have ch: "(par (xs x') c = Some p) = (c ~= sl & ((par (xs x) c = Some sl & par (xs x) sl = Some p) | (par (xs x) c = Some p & p ~= sl)))"
        by (rule delete_par_char[where s' = "xs x'" and s = "xs x" and sl = sl]) (use pn x' in simp)
      show "(c : set (ring x' p)) = (c : {c. par (xs x') c = Some p})"
      proof (cases "p = sl")
        case True
        with x' have "ring x' p = []" by simp
        moreover have "~ (par (xs x') c = Some p)"
        proof
          assume "par (xs x') c = Some p"
          with ch True have "(par (xs x) c = Some sl & par (xs x) sl = Some sl)" by auto
          with psl show False by blast
        qed
        ultimately show ?thesis by simp
      next
        case nsl: False
        show ?thesis
        proof (cases "par (xs x) sl = Some p")
          case True
          have slin: "sl : set (ring x p)" using mem True by simp
          have "set (ring x' p) = (set (ring x p) - {sl}) Un set (ring x sl)"
            using x' nsl True set_splice[OF dp slin] by simp
          moreover have "(c : (set (ring x p) - {sl}) Un set (ring x sl)) = (c ~= sl & ((par (xs x) c = Some sl & par (xs x) sl = Some p) | (par (xs x) c = Some p & p ~= sl)))"
          proof -
            have "c ~= sl ==> (c : set (ring x sl)) = (par (xs x) c = Some sl)" using ring_mem[OF rk] by blast
            moreover have "(c : set (ring x sl)) ==> c ~= sl" using ring_mem[OF rk] psl True by auto
            ultimately show ?thesis using mem True nsl by auto
          qed
          ultimately show ?thesis using ch by auto
        next
          case False
          with x' nsl have "ring x' p = ring x p" by simp
          then show ?thesis using ch mem False nsl by auto
        qed
      qed
    qed
  qed
qed

lemma ring_ok_mutate:
  assumes inv: "inv_k (xs x)" and rk: "ring_ok x" and op: "x_mutate x d src m b = Done x'"
  shows "ring_ok x'"
proof -
  from mutate_shape_x[OF op] obtain s' where s': "mutate_k (xs x) d src m b = Done s'" and x': "x' = x(| xs := s',
              ring := (%p. if p = src then [] else if p = d then ring x src else map (%c. if c = src then d else c) (ring x p)),
              stamp := (stamp x)(d := nxt x), nxt := Suc (nxt x) |)" by blast
  obtain n where sn: "caps (xs x) src = Some n" and emp: "empty_slot (xs x) d"
    and sh: "s' = (xs x)(| caps := (caps (xs x))(src := None, d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some y => y) |))),
        par := (%z. if z = src then None else map_option (%y. if y = src then d else y) (if z = d then par (xs x) src else par (xs x) z)) |)"
    using mutate_k_shape[OF s'] by blast
  from inv_kD(1)[OF inv] obtain rkk :: "slot => nat" where rkk: "ALL c p. par (xs x) c = Some p --> rkk p < rkk c" by blast
  have dnull: "caps (xs x) d = None" using emp unfolding empty_slot_def by blast
  have sne: "src ~= d" using sn dnull by auto
  have pd: "par (xs x) d = None" by (rule par_empty_none[OF inv dnull])
  have nokid: "!!c. par (xs x) c ~= Some d"
  proof
    fix c assume "par (xs x) c = Some d"
    from conjunct2[OF inv_kD(2)[OF inv this]] dnull show False by simp
  qed
  have srcnot: "par (xs x) src ~= Some src"
  proof
    assume h: "par (xs x) src = Some src"
    from par_not_self[OF rkk h] show False by simp
  qed
  define g where "g = (%y. if y = src then d else y)"
  have pn: "!!z. par (xs x') z = (if z = src then None else map_option g (if z = d then par (xs x) src else par (xs x) z))"
    using x' sh g_def by simp
  have mem: "!!c p. (c : set (ring x p)) = (par (xs x) c = Some p)" by (rule ring_mem[OF rk])
  show ?thesis unfolding ring_ok_def
  proof (intro allI conjI)
    fix p
    show "distinct (ring x' p)"
    proof (cases "p = src")
      case True with x' show ?thesis by simp
    next
      case nsrc: False
      show ?thesis
      proof (cases "p = d")
        case True with x' nsrc ring_distinct[OF rk, of src] show ?thesis by simp
      next
        case nd: False
        have inj: "inj_on (%c. if c = src then d else c) (set (ring x p))"
        proof (rule inj_onI)
          fix a b assume a: "a : set (ring x p)" and b: "b : set (ring x p)" and e: "(if a = src then d else a) = (if b = src then d else b)"
          have an: "a ~= d" using a mem pd by auto
          have bn: "b ~= d" using b mem pd by auto
          show "a = b" using e an bn by (auto split: if_splits)
        qed
        have "distinct (map (%c. if c = src then d else c) (ring x p))" by (rule distinct_map[THEN iffD2]) (use inj ring_distinct[OF rk, of p] in simp)
        with x' nsrc nd show ?thesis by simp
      qed
    qed
    show "set (ring x' p) = {c. par (xs x') c = Some p}"
    proof (rule set_eqI)
      fix c
      show "(c : set (ring x' p)) = (c : {c. par (xs x') c = Some p})"
      proof (cases "p = src")
        case True
        have "par (xs x') c ~= Some src"
        proof
          assume h: "par (xs x') c = Some src"
          then have cs: "c ~= src" using pn by auto
          from h pn cs obtain y where "g y = src" by (auto split: if_splits option.splits)
          then show False using g_def sne by (auto split: if_splits)
        qed
        with True x' show ?thesis by simp
      next
        case nsrc: False
        show ?thesis
        proof (cases "p = d")
          case True
          have "(par (xs x') c = Some d) = (par (xs x) c = Some src)"
          proof
            assume h: "par (xs x') c = Some d"
            then have cs: "c ~= src" using pn by auto
            show "par (xs x) c = Some src"
            proof (cases "c = d")
              case cd: True
              with h pn cs obtain y where y: "par (xs x) src = Some y" and "g y = d" by (auto split: option.splits)
              then have "y = src | y = d" using g_def by (auto split: if_splits)
              then have False
              proof
                assume "y = src" then show False using y srcnot by simp
              next
                assume "y = d" then show False using y nokid[of src] by simp
              qed
              then show ?thesis by simp
            next
              case cd: False
              with h pn cs obtain y where y: "par (xs x) c = Some y" and "g y = d" by (auto split: option.splits)
              then have "y = src | y = d" using g_def by (auto split: if_splits)
              then show ?thesis
              proof
                assume "y = src" then show ?thesis using y by simp
              next
                assume "y = d" then have False using y nokid[of c] by simp
                then show ?thesis by simp
              qed
            qed
          next
            assume h: "par (xs x) c = Some src"
            have cs: "c ~= src" using h srcnot by auto
            have cd: "c ~= d" using h pd by auto
            show "par (xs x') c = Some d" using pn cs cd h g_def by simp
          qed
          with True x' nsrc show ?thesis using mem by simp
        next
          case nd: False
          have "(c : set (map (%c. if c = src then d else c) (ring x p))) = (par (xs x') c = Some p)"
          proof
            assume h0: "c : set (map (%c. if c = src then d else c) (ring x p))"
            then have himg: "c : (%c. if c = src then d else c) ` set (ring x p)" by (simp only: set_map)
            then have "EX c0:set (ring x p). c = (if c0 = src then d else c0)" by (simp only: image_iff)
            then obtain c0 where c0: "c0 : set (ring x p)" and cc: "c = (if c0 = src then d else c0)" by (rule bexE)
            have pc0: "par (xs x) c0 = Some p" using c0 mem by simp
            show "par (xs x') c = Some p"
            proof (cases "c0 = src")
              case True
              with cc have "c = d" by simp
              with pn True pc0 show ?thesis using nsrc g_def by (simp add: sne[symmetric])
            next
              case False
              with cc have "c = c0" by simp
              moreover have "c0 ~= d" using pc0 pd by auto
              ultimately show ?thesis using pn False pc0 nsrc g_def by simp
            qed
          next
            assume h: "par (xs x') c = Some p"
            then have cs: "c ~= src" using pn by auto
            show "c : set (map (%c. if c = src then d else c) (ring x p))"
            proof (cases "c = d")
              case True
              with h pn cs obtain y where y: "par (xs x) src = Some y" and "g y = p" by (auto split: option.splits)
              then have "y = p" using g_def nd nsrc by (auto split: if_splits)
              with y have srcin: "src : set (ring x p)" using mem by simp
              have "c : (%c. if c = src then d else c) ` set (ring x p)"
                by (rule image_eqI[where x = src]) (use True srcin in simp_all)
              then show ?thesis by (simp only: set_map)
            next
              case False
              with h pn cs obtain y where y: "par (xs x) c = Some y" and "g y = p" by (auto split: option.splits)
              then have "y = p" using g_def nd nsrc by (auto split: if_splits)
              with y have cin: "c : set (ring x p)" using mem by simp
              have "c : (%c. if c = src then d else c) ` set (ring x p)"
                by (rule image_eqI[where x = c]) (use cs cin in simp_all)
              then show ?thesis by (simp only: set_map)
            qed
          qed
          with x' nsrc nd show ?thesis by simp
        qed
      qed
    qed
  qed
qed

end

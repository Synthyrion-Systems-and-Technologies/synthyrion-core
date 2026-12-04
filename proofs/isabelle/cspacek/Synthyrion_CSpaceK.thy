(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: the capability space AS THE KERNEL IS ON MAIN (PROOF-CSPACE, SCALE-TONIGHT-1,
   SPEC-FOLLOWS-KERNEL-1).  Written from the kernel source (crates/microkernel/src/cspace.rs: derive_ids,
   mutate_ids, delete_ids, revoke_ids, resolve_cptr_r, cs_resolve_need, cs_copy/cs_mint/cs_move/cs_mutate/
   cs_delete/cs_revoke_step), not from seL4's text.  Self-contained (imports Main only) so it does not
   depend on the older Synthyrion_Cap model, whose capabilities carry no rights on CNodes.

   WHAT IS MODELLED (and the kernel line each piece mirrors)
   * every capability record has a kind, an object, a rights SET and a badge (CapNode, cspace.rs);
   * the derivation tree is the parent function [par]; the kernel's first/next/prev ring (sibling ORDER) is
     NOT modelled (F13 of SCHED-STATE: ring order after contain; model it after that fix lands);
   * the rights of the CNode capability on the pointer path are an INPUT of each by-pointer call (the value
     resolve_cptr_r returns as [via]); the call is Denied before anything else when the rights are missing
     (cs_resolve_need, cspace.rs:1150-1160);
   * an untyped region is two oracle predicates [is_ut], [kids] (live children), changed only by retype,
     which this theory does not model; the capability operations leave them alone.
   WHAT IS NOT MODELLED: the packed locator, the node-table room refusal (node_room), the object-memory
   refusals (nd_put / append_child returning false: they only ADD refusals, so the model is more permissive
   there, sound for the properties below), queued destruction (drain) and the budget accounting of revoke
   (the budget bounds the work of one call; the final state is what is modelled).  The capabilities that
   name an untyped region are the Memory-kind ones (caps_to). *)
theory Synthyrion_CSpaceK
  imports Main
begin

section \<open>State\<close>

datatype right = Rd | Wr | Ex | Mp | Gr | Sg | Dc
datatype kind = KMem | KEp | KNtfn | KTask | KDev

type_synonym slot = "nat * nat"

record node =
  nkind :: kind
  nobj  :: nat
  nrts  :: "right set"
  nbdg  :: nat

record cstate =
  caps   :: "slot => node option"
  par    :: "slot => slot option"
  cnodes :: "nat => nat option"
  is_ut  :: "nat => bool"
  kids   :: "nat => bool"

datatype 'a res = Denied | Refused | Done 'a

definition valid_slot :: "cstate => slot => bool" where
  "valid_slot s sl == (EX n. cnodes s (fst sl) = Some n & snd sl < n)"

definition empty_slot :: "cstate => slot => bool" where
  "empty_slot s sl == valid_slot s sl & caps s sl = None"

definition cdt_rel :: "cstate => (slot * slot) set" where
  "cdt_rel s == {(c, p). par s c = Some p}"

definition desc :: "cstate => slot => slot set" where
  "desc s sl == {c. (c, sl) : (cdt_rel s)^+}"

section \<open>Derive (copy and mint), mutate (move), delete, revoke\<close>

definition ut_with_kids :: "cstate => node => bool" where
  "ut_with_kids s n == (nkind n = KMem & is_ut s (nobj n) & kids s (nobj n))"

definition badge_ok :: "node => nat option => bool" where
  "badge_ok n b == (case b of None => True | Some x => x ~= 0 & nbdg n = 0 & nkind n : {KEp, KNtfn})"

definition derive_k :: "cstate => slot => slot => right set => nat option => cstate res" where
  "derive_k s d src m b == (case caps s src of
      None => Refused
    | Some n =>
        if ~ empty_slot s d then Refused
        else if ut_with_kids s n then Refused
        else if ~ badge_ok n b then Refused
        else Done (s(| caps := (caps s)(d := Some (n(| nrts := nrts n Int m,
                                                         nbdg := (case b of None => nbdg n | Some x => x) |))),
                       par := (par s)(d := Some src) |)))"

definition has_kid :: "cstate => slot => bool" where
  "has_kid s sl == (EX c. par s c = Some sl)"

definition mutate_k :: "cstate => slot => slot => right set => nat option => cstate res" where
  "mutate_k s d src m b == (case caps s src of
      None => Refused
    | Some n =>
        if ~ empty_slot s d then Refused
        else if (nrts n Int m ~= nrts n | b ~= None) & has_kid s src then Refused
        else if ~ badge_ok n b then Refused
        else Done (s(| caps := (caps s)(src := None, d := Some (n(| nrts := nrts n Int m,
                                                                 nbdg := (case b of None => nbdg n | Some x => x) |))),
                       par := (%x. if x = src then None
                                   else map_option (%y. if y = src then d else y)
                                          (if x = d then par s src else par s x)) |)))"

definition caps_to :: "cstate => nat => slot set" where
  "caps_to s rg == {sl. EX n. caps s sl = Some n & nobj n = rg & nkind n = KMem}"

definition delete_k :: "cstate => slot => cstate res" where
  "delete_k s sl == (case caps s sl of
      None => Refused
    | Some n =>
        if is_ut s (nobj n) & kids s (nobj n) & caps_to s (nobj n) = {sl} then Refused
        else Done (s(| caps := (caps s)(sl := None),
                       par := (%x. if x = sl then None
                                   else (case par s x of None => None
                                         | Some p => if p = sl then par s sl else Some p)) |)))"

definition revoke_leaf :: "cstate => slot => slot => cstate res" where
  "revoke_leaf s sl l == (if l : desc s sl & ~ has_kid s l
      then Done (s(| caps := (caps s)(l := None), par := (par s)(l := None) |)) else Refused)"

section \<open>The by-pointer calls: rights on the path come first\<close>

definition cs_copy :: "cstate => slot => right set => slot => right set => right set => cstate res" where
  "cs_copy s d vd src vs m == (if Wr : vd & Rd : vs then derive_k s d src m None else Denied)"

definition cs_mint :: "cstate => slot => right set => slot => right set => right set => nat => cstate res" where
  "cs_mint s d vd src vs m b == (if Wr : vd & Rd : vs then derive_k s d src m (Some b) else Denied)"

definition cs_move :: "cstate => slot => right set => slot => right set => cstate res" where
  "cs_move s d vd src vs == (if Wr : vd & Wr : vs then mutate_k s d src UNIV None else Denied)"

definition cs_mutate :: "cstate => slot => right set => slot => right set => right set => nat option => cstate res" where
  "cs_mutate s d vd src vs m b == (if Wr : vd & Wr : vs then mutate_k s d src m b else Denied)"

definition cs_delete :: "cstate => slot => right set => cstate res" where
  "cs_delete s sl v == (if Wr : v then delete_k s sl else Denied)"

definition cs_revoke_unit :: "cstate => slot => right set => slot => cstate res" where
  "cs_revoke_unit s sl v l == (if Wr : v then revoke_leaf s sl l else Denied)"

section \<open>Rights on the path: a missing right is Denied and changes nothing\<close>

lemma copy_needs_path_rights:
  "(Wr ~: vd | Rd ~: vs) ==> cs_copy s d vd src vs m = Denied"
  unfolding cs_copy_def by auto

lemma mint_needs_path_rights:
  "(Wr ~: vd | Rd ~: vs) ==> cs_mint s d vd src vs m b = Denied"
  unfolding cs_mint_def by auto

lemma move_needs_path_rights:
  "(Wr ~: vd | Wr ~: vs) ==> cs_move s d vd src vs = Denied"
  unfolding cs_move_def by auto

lemma mutate_needs_path_rights:
  "(Wr ~: vd | Wr ~: vs) ==> cs_mutate s d vd src vs m b = Denied"
  unfolding cs_mutate_def by auto

lemma delete_needs_path_rights:
  "Wr ~: v ==> cs_delete s sl v = Denied"
  unfolding cs_delete_def by auto

lemma revoke_needs_path_rights:
  "Wr ~: v ==> cs_revoke_unit s sl v l = Denied"
  unfolding cs_revoke_unit_def by auto

lemma copy_with_rights:
  "Wr : vd ==> Rd : vs ==> cs_copy s d vd src vs m = derive_k s d src m None"
  unfolding cs_copy_def by auto

section \<open>The structural invariant\<close>

definition edge_ok :: "node => node => bool" where
  "edge_ok c p == (nkind c = nkind p & nobj c = nobj p & nrts c <= nrts p & (nbdg p = 0 | nbdg c = nbdg p))"

(* an edge of the derivation tree is either a DERIVED one (copy, mint, move: same object, rights only shrink) or a CREATION edge:
   a retype installs the new object's capability as a child of the untyped capability it was made from (cspace.rs cs_retype_core:
   append_child(snid, nid)), with the rights the kernel gives that kind of object and a DIFFERENT object.  Nothing is claimed about a child
   whose parent is an untyped Memory capability, except through the chain results below. *)
definition edge_inv :: "cstate => node => node => bool" where
  "edge_inv s c p == edge_ok c p | (nkind p = KMem & is_ut s (nobj p))"

lemma edge_inv_ok: "edge_inv s c p ==> ~ (nkind p = KMem & is_ut s (nobj p)) ==> edge_ok c p"
  unfolding edge_inv_def by blast

definition inv_k :: "cstate => bool" where
  "inv_k s ==
      (EX rk::slot => nat. ALL c p. par s c = Some p --> rk p < rk c)
    & (ALL c p. par s c = Some p --> caps s c ~= None & caps s p ~= None)
    & (ALL sl. caps s sl ~= None --> valid_slot s sl)
    & (ALL c p nc np. par s c = Some p --> caps s c = Some nc --> caps s p = Some np --> edge_inv s nc np)
    & (ALL c p nc np. par s c = Some p --> caps s c = Some nc --> caps s p = Some np --> nrts nc <= nrts np)"

lemma inv_kD:
  assumes "inv_k s"
  shows "EX rk::slot => nat. ALL c p. par s c = Some p --> rk p < rk c"
    and "!!c p. par s c = Some p ==> caps s c ~= None & caps s p ~= None"
    and "!!sl. caps s sl ~= None ==> valid_slot s sl"
    and "!!c p nc np. par s c = Some p ==> caps s c = Some nc ==> caps s p = Some np ==> edge_inv s nc np"
    and "!!c p nc np. par s c = Some p ==> caps s c = Some nc ==> caps s p = Some np ==> nrts nc <= nrts np"
  using assms unfolding inv_k_def by blast+

section \<open>Derive preserves the invariant; a child never has more rights than its parent\<close>

lemma derive_k_shape:
  assumes "derive_k s d src m b = Done s'"
  obtains n where "caps s src = Some n" "empty_slot s d" "~ ut_with_kids s n" "badge_ok n b"
    "s' = s(| caps := (caps s)(d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some x => x) |))),
              par := (par s)(d := Some src) |)"
proof -
  from assms obtain n where sn: "caps s src = Some n"
    unfolding derive_k_def by (auto split: option.splits)
  with assms show ?thesis
    by (rule_tac that[of n]) (auto simp: derive_k_def split: if_splits)
qed

lemma derive_k_rights_shrink:
  assumes "derive_k s d src m b = Done s'"
  shows "EX n c. caps s src = Some n & caps s' d = Some c & nrts c <= nrts n & par s' d = Some src"
proof -
  from derive_k_shape[OF assms] obtain n where "caps s src = Some n" "empty_slot s d"
    and "s' = s(| caps := (caps s)(d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some x => x) |))),
              par := (par s)(d := Some src) |)" by blast
  then show ?thesis by auto
qed

lemma derive_k_inv:
  assumes inv: "inv_k s" and op: "derive_k s d src m b = Done s'"
  shows "inv_k s'"
proof -
  obtain n where sn: "caps s src = Some n" and emp: "empty_slot s d" and bo: "badge_ok n b"
    and s': "s' = s(| caps := (caps s)(d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some x => x) |))),
                      par := (par s)(d := Some src) |)"
    using derive_k_shape[OF op] by blast
  let ?c = "n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some x => x) |)"
  have dnull: "caps s d = None" and dvalid: "valid_slot s d" using emp unfolding empty_slot_def by auto
  have ne: "src ~= d" using sn dnull by auto
  from inv_kD(1)[OF inv] obtain rk :: "slot => nat" where rk: "ALL c p. par s c = Some p --> rk p < rk c" by blast
  have nokid: "ALL c. par s c ~= Some d" using inv_kD(2)[OF inv] dnull by blast
  have badge_edge: "nbdg n = 0 | nbdg ?c = nbdg n"
    using bo by (cases b) (auto simp: badge_ok_def)
  have edge: "edge_ok ?c n" using badge_edge by (simp add: edge_ok_def)
  show ?thesis
    unfolding inv_k_def
  proof (intro conjI)
    show "EX rk'::slot => nat. ALL c p. par s' c = Some p --> rk' p < rk' c"
      apply (rule exI[where x="rk(d := rk src + 1)"])
      using s' rk ne dnull nokid inv_kD(2)[OF inv] by (auto simp: fun_upd_def)
    show "ALL c p. par s' c = Some p --> caps s' c ~= None & caps s' p ~= None"
      using s' sn dnull inv_kD(2)[OF inv] by (auto simp: fun_upd_def)
    show "ALL sl. caps s' sl ~= None --> valid_slot s' sl"
      using s' dvalid inv_kD(3)[OF inv] by (auto simp: fun_upd_def valid_slot_def)
    have isut': "is_ut s' = is_ut s" using s' by simp
    show "ALL c p nc np. par s' c = Some p --> caps s' c = Some nc --> caps s' p = Some np --> edge_inv s' nc np"
    proof (intro allI impI)
      fix c p nc np
      assume pc: "par s' c = Some p" and cc: "caps s' c = Some nc" and pp: "caps s' p = Some np"
      show "edge_inv s' nc np"
      proof (cases "c = d")
        case True
        with pc s' have "p = src" by simp
        with pp s' ne sn have "np = n" by simp
        with True cc s' have "nc = ?c" by simp
        with edge `np = n` show ?thesis by (simp add: edge_inv_def)
      next
        case False
        with pc s' have pc0: "par s c = Some p" by simp
        moreover from False cc s' have "caps s c = Some nc" by simp
        moreover from pp s' dnull inv_kD(2)[OF inv pc0] have "caps s p = Some np"
          by (cases "p = d") (auto simp: fun_upd_def)
        ultimately have "edge_inv s nc np" using inv_kD(4)[OF inv] by blast
        then show ?thesis by (simp add: edge_inv_def isut')
      qed
    qed
    show "ALL c p nc np. par s' c = Some p --> caps s' c = Some nc --> caps s' p = Some np --> nrts nc <= nrts np"
    proof (intro allI impI)
      fix c p nc np
      assume pc: "par s' c = Some p" and cc: "caps s' c = Some nc" and pp: "caps s' p = Some np"
      show "nrts nc <= nrts np"
      proof (cases "c = d")
        case True
        with pc s' have "p = src" by simp
        with pp s' ne sn have "np = n" by simp
        with True cc s' have "nc = ?c" by simp
        then show ?thesis using `np = n` by simp
      next
        case False
        with pc s' have pc0: "par s c = Some p" by simp
        moreover from False cc s' have "caps s c = Some nc" by simp
        moreover from pp s' dnull inv_kD(2)[OF inv pc0] have "caps s p = Some np"
          by (cases "p = d") (auto simp: fun_upd_def)
        ultimately show ?thesis using inv_kD(5)[OF inv] by blast
      qed
    qed
  qed
qed

section \<open>Rights only shrink down the whole tree: every descendant, not only children\<close>

lemma tr_rank:
  fixes rk :: "slot => nat"
  assumes "ALL c p. par s c = Some p --> rk p < rk c" and "(x, y) : (cdt_rel s)^+"
  shows "rk y < rk x"
  using assms(2)
proof (induct rule: trancl_induct)
  case (base y)
  then have "par s x = Some y" by (simp add: cdt_rel_def)
  then show ?case using assms(1) by blast
next
  case (step y z)
  then have "par s y = Some z" by (simp add: cdt_rel_def)
  then have "rk z < rk y" using assms(1) by blast
  with step(3) show ?case by simp
qed

lemma desc_rights:
  assumes inv: "inv_k s"
    and nout: "ALL sl n. caps s sl = Some n --> ~ (nkind n = KMem & is_ut s (nobj n))"
    and "(x, a) : (cdt_rel s)^+" and "caps s x = Some nx" and "caps s a = Some na"
  shows "nrts nx <= nrts na & nobj nx = nobj na & nkind nx = nkind na"
  using assms(3,4,5)
proof (induct arbitrary: nx na rule: trancl_induct)
  case (base y)
  then have py: "par s x = Some y" by (auto simp: cdt_rel_def)
  have "edge_ok nx na"
    by (rule edge_inv_ok[OF inv_kD(4)[OF inv py base(2) base(3)]]) (use nout base(3) in blast)
  then show ?case by (auto simp: edge_ok_def)
next
  case (step y z)
  from step(2) have py: "par s y = Some z" by (auto simp: cdt_rel_def)
  from inv_kD(2)[OF inv py] obtain ny where cy: "caps s y = Some ny" by auto
  from step(3)[OF step(4) cy] have a: "nrts nx <= nrts ny & nobj nx = nobj ny & nkind nx = nkind ny" by simp
  have "edge_ok ny na"
    by (rule edge_inv_ok[OF inv_kD(4)[OF inv py cy step(5)]]) (use nout step(5) in blast)
  then have b: "nrts ny <= nrts na & nobj ny = nobj na & nkind ny = nkind na" by (auto simp: edge_ok_def)
  from a b show ?case by auto
qed

lemma desc_rights_mono:
  assumes inv: "inv_k s" and "(x, a) : (cdt_rel s)^+" and "caps s x = Some nx" and "caps s a = Some na"
  shows "nrts nx <= nrts na"
  using assms(2,3,4)
proof (induct arbitrary: nx na rule: trancl_induct)
  case (base y)
  then have py: "par s x = Some y" by (auto simp: cdt_rel_def)
  from inv_kD(5)[OF inv py base(2) base(3)] show ?case .
next
  case (step y z)
  from step(2) have py: "par s y = Some z" by (auto simp: cdt_rel_def)
  from inv_kD(2)[OF inv py] obtain ny where cy: "caps s y = Some ny" by auto
  from step(3)[OF step(4) cy] have a: "nrts nx <= nrts ny" by simp
  from inv_kD(5)[OF inv py cy step(5)] have b: "nrts ny <= nrts na" .
  from a b show ?case by simp
qed

(* RETYPE-RIGHTS-CEILING-1: with the ceiling on retype, creation edges shrink rights too, so NO premise about untyped regions is needed: every descendant, by any
   chain of copy, mint, move and retype edges, has at most the rights of every ancestor *)
lemma descendant_has_no_more_rights:
  assumes "inv_k s" and "x : desc s a" and "caps s x = Some nx" and "caps s a = Some na"
  shows "nrts nx <= nrts na"
  using desc_rights_mono[OF assms(1) _ assms(3,4)] assms(2) unfolding desc_def by blast

section \<open>The untyped refusal: no second capability to a region that has children\<close>

lemma derive_untyped_with_kids_refused:
  "caps s src = Some n ==> ut_with_kids s n ==> derive_k s d src m b = Refused"
  unfolding derive_k_def by auto

lemma copy_untyped_with_kids_refused:
  "caps s src = Some n ==> ut_with_kids s n ==> Wr : vd ==> Rd : vs ==> cs_copy s d vd src vs m = Refused"
  unfolding cs_copy_def using derive_untyped_with_kids_refused by auto

lemma mint_untyped_with_kids_refused:
  "caps s src = Some n ==> ut_with_kids s n ==> Wr : vd ==> Rd : vs ==> cs_mint s d vd src vs m b = Refused"
  unfolding cs_mint_def using derive_untyped_with_kids_refused by auto

lemma derive_keeps_region_holders:
  assumes op: "derive_k s d src m b = Done s'" and ut: "is_ut s rg" and ks: "kids s rg"
  shows "caps_to s' rg = caps_to s rg"
proof -
  obtain n where sn: "caps s src = Some n" and emp: "empty_slot s d" and nk: "~ ut_with_kids s n"
    and s': "s' = s(| caps := (caps s)(d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some x => x) |))),
                      par := (par s)(d := Some src) |)"
    using derive_k_shape[OF op] by blast
  show ?thesis
  proof (cases "nobj n = rg & nkind n = KMem")
    case True
    with ut ks nk show ?thesis by (simp add: ut_with_kids_def)
  next
    case False
    have dnull: "caps s d = None" using emp unfolding empty_slot_def by auto
    with False s' show ?thesis unfolding caps_to_def by (auto simp: fun_upd_def)
  qed
qed

section \<open>Mutate (move) preserves the invariant\<close>

lemma mutate_k_shape:
  assumes "mutate_k s d src m b = Done s'"
  obtains n where "caps s src = Some n" "empty_slot s d" "badge_ok n b"
    "nrts n Int m = nrts n & b = None | ~ has_kid s src"
    "s' = s(| caps := (caps s)(src := None, d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some x => x) |))),
              par := (%x. if x = src then None
                          else map_option (%y. if y = src then d else y)
                                 (if x = d then par s src else par s x)) |)"
proof -
  from assms obtain n where sn: "caps s src = Some n"
    unfolding mutate_k_def by (auto split: option.splits)
  with assms show ?thesis
    by (rule_tac that[of n]) (auto simp: mutate_k_def split: if_splits)
qed

lemma par_not_self:
  fixes rk :: "slot => nat"
  assumes "ALL c p. par s c = Some p --> rk p < rk c" and "par s x = Some y"
  shows "y ~= x"
proof
  assume "y = x"
  with assms(2) have "par s x = Some x" by simp
  then have "rk x < rk x" using assms(1) by blast
  then show False by simp
qed

lemma mutate_k_inv:
  assumes inv: "inv_k s" and op: "mutate_k s d src m b = Done s'"
  shows "inv_k s'"
proof -
  obtain n where sn: "caps s src = Some n" and emp: "empty_slot s d" and bo: "badge_ok n b"
    and nar: "nrts n Int m = nrts n & b = None | ~ has_kid s src"
    and s': "s' = s(| caps := (caps s)(src := None, d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some x => x) |))),
                      par := (%x. if x = src then None
                                  else map_option (%y. if y = src then d else y)
                                         (if x = d then par s src else par s x)) |)"
    using mutate_k_shape[OF op] by blast
  let ?c = "n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some x => x) |)"
  have dnull: "caps s d = None" and dvalid: "valid_slot s d" using emp unfolding empty_slot_def by auto
  have ne: "src ~= d" using sn dnull by auto
  from inv_kD(1)[OF inv] obtain rk :: "slot => nat" where rk: "ALL c p. par s c = Some p --> rk p < rk c" by blast
  (* the new node takes the source's rank, so ancestors and descendants keep theirs *)
  have dpar: "par s d = None" using dnull inv_kD(2)[OF inv] by (cases "par s d") auto
  have srcpar_ne_d: "par s src ~= Some d" using dnull inv_kD(2)[OF inv, of src d] by auto
  have nodes_c: "!!x. x ~= src ==> x ~= d ==> caps s' x = caps s x" using s' by simp
  have capd: "caps s' d = Some ?c" using s' ne by simp
  have caps_src: "caps s' src = None" using s' ne by simp
  have parf: "ALL x. par s' x = (if x = src then None
                                  else map_option (%y. if y = src then d else y) (if x = d then par s src else par s x))"
    using s' by simp
  have pc: "!!x. par s' x = (if x = src then None
                                  else map_option (%y. if y = src then d else y) (if x = d then par s src else par s x))"
    using s' by simp
  let ?rk = "rk(d := rk src)"
  show ?thesis
    unfolding inv_k_def
  proof (intro conjI)
    show "EX rk'::slot => nat. ALL c p. par s' c = Some p --> rk' p < rk' c"
    proof (rule exI[where x="?rk"], intro allI impI)
      fix c p assume h: "par s' c = Some p"
      from h pc have hh: "c ~= src" by auto
      show "?rk p < ?rk c"
      proof (cases "c = d")
        case True
        with h pc obtain q where q: "par s src = Some q" and p: "p = (if q = src then d else q)" by (auto split: option.splits simp: ne[symmetric])
        have "q ~= src" by (rule par_not_self[OF rk q])
        then have pq: "p = q" using p by simp
        have qd: "q ~= d" using q srcpar_ne_d by auto
        have "rk q < rk src" using rk q by blast
        then show ?thesis using True pq qd ne by simp
      next
        case False
        note cnd = False
        with h pc hh obtain q where q: "par s c = Some q" and p: "p = (if q = src then d else q)"
          by (auto split: option.splits simp: ne[symmetric])
        show ?thesis
        proof (cases "q = src")
          case True
          with p have "p = d" by simp
          from q True have qs: "par s c = Some src" by simp
          have "rk src < rk c" using rk qs by blast
          then show ?thesis using cnd `p = d` ne by (simp add: fun_upd_def)
        next
          case qn: False
          with p have pq: "p = q" by simp
          have qd: "q ~= d" using conjunct2[OF inv_kD(2)[OF inv q]] dnull by blast
          have "rk q < rk c" using rk q by blast
          then show ?thesis using pq cnd qd by (simp add: fun_upd_def)
        qed
      qed
    qed
    show "ALL c p. par s' c = Some p --> caps s' c ~= None & caps s' p ~= None"
    proof (intro allI impI)
      fix c p assume h: "par s' c = Some p"
      from h pc have hh: "c ~= src" by auto
      show "caps s' c ~= None & caps s' p ~= None"
      proof (cases "c = d")
        case True
        with h pc obtain q where q: "par s src = Some q" and p: "p = (if q = src then d else q)" by (auto split: option.splits simp: ne[symmetric])
        have "q ~= src" by (rule par_not_self[OF rk q])
        with p have pq: "p = q" by simp
        have "q ~= d" using q srcpar_ne_d by auto
        from inv_kD(2)[OF inv q] have "caps s q ~= None" by simp
        with True pq `q ~= src` `q ~= d` capd nodes_c show ?thesis by simp
      next
        case False
        with h pc hh obtain q where q: "par s c = Some q" and p: "p = (if q = src then d else q)"
          by (auto split: option.splits simp: ne[symmetric])
        have cc: "caps s c ~= None" using inv_kD(2)[OF inv q] by simp
        have "c ~= d" using False .
        with hh nodes_c cc have c_ok: "caps s' c ~= None" by simp
        show ?thesis
        proof (cases "q = src")
          case True
          with p capd show ?thesis using c_ok by simp
        next
          case False
          with p have pq: "p = q" by simp
          have "q ~= d" using conjunct2[OF inv_kD(2)[OF inv q]] dnull by blast
          have "caps s q ~= None" using inv_kD(2)[OF inv q] by simp
          with False `q ~= d` nodes_c pq c_ok show ?thesis by simp
        qed
      qed
    qed
    show "ALL sl. caps s' sl ~= None --> valid_slot s' sl"
      using s' dvalid inv_kD(3)[OF inv] by (auto simp: fun_upd_def valid_slot_def)
    have isut': "is_ut s' = is_ut s" using s' by simp
    show "ALL c p nc np. par s' c = Some p --> caps s' c = Some nc --> caps s' p = Some np --> edge_inv s' nc np"
    proof (intro allI impI)
      fix c p nc np
      assume h: "par s' c = Some p" and cc: "caps s' c = Some nc" and pp: "caps s' p = Some np"
      from h pc have hh: "c ~= src" by auto
      show "edge_inv s' nc np"
      proof (cases "c = d")
        case True
        with cc capd have ncc: "nc = ?c" by simp
        from h pc True obtain q where q: "par s src = Some q" and p: "p = (if q = src then d else q)"
          by (auto split: option.splits simp: ne[symmetric])
        have "q ~= src" by (rule par_not_self[OF rk q])
        with p have pq: "p = q" by simp
        have "q ~= d" using q srcpar_ne_d by auto
        from pp pq `q ~= src` `q ~= d` nodes_c have cq: "caps s q = Some np" by simp
        from inv_kD(4)[OF inv q sn cq] have e0: "edge_inv s n np" .
        show ?thesis
        proof (cases "edge_ok n np")
          case e1: True
          have "nrts ?c <= nrts n" by simp
          moreover have "nbdg np = 0 | nbdg ?c = nbdg np"
          proof (cases b)
            case None with e1 ncc show ?thesis by (auto simp: edge_ok_def)
          next
            case (Some x)
            with bo have "nbdg n = 0" by (simp add: badge_ok_def)
            with e1 have "nbdg np = 0" by (auto simp: edge_ok_def)
            then show ?thesis by simp
          qed
          ultimately have "edge_ok nc np" using e1 ncc by (auto simp: edge_ok_def)
          then show ?thesis by (simp add: edge_inv_def)
        next
          case False
          with e0 have "nkind np = KMem & is_ut s (nobj np)" by (simp add: edge_inv_def)
          then show ?thesis by (simp add: edge_inv_def isut')
        qed
      next
        case False
        with h pc hh obtain q where q: "par s c = Some q" and p: "p = (if q = src then d else q)"
          by (auto split: option.splits simp: ne[symmetric])
        have c_old: "caps s c = Some nc" using cc False hh nodes_c by simp
        show ?thesis
        proof (cases "q = src")
          case True
          with p have pd: "p = d" by simp
          with pp capd have npc: "np = ?c" by simp
          from inv_kD(4)[OF inv q c_old] True sn have e1: "edge_inv s nc n" by auto
          (* a child exists, so the source was neither narrowed nor badged *)
          have haskid: "has_kid s src"
          proof -
            from q True have "par s c = Some src" by simp
            then show ?thesis unfolding has_kid_def by (rule exI)
          qed
          with nar have "nrts n Int m = nrts n & b = None" by auto
          then have "?c = n" by (cases b) auto
          with npc e1 show ?thesis by (simp add: edge_inv_def isut')
        next
          case False
          with p have pq: "p = q" by simp
          have "q ~= d" using conjunct2[OF inv_kD(2)[OF inv q]] dnull by blast
          with pp pq False nodes_c have "caps s q = Some np" by simp
          then have "edge_inv s nc np" using inv_kD(4)[OF inv q c_old] by blast
          then show ?thesis by (simp add: edge_inv_def isut')
        qed
      qed
    qed
    show "ALL c p nc np. par s' c = Some p --> caps s' c = Some nc --> caps s' p = Some np --> nrts nc <= nrts np"
    proof (intro allI impI)
      fix c p nc np
      assume h: "par s' c = Some p" and cc: "caps s' c = Some nc" and pp: "caps s' p = Some np"
      from h pc have hh: "c ~= src" by auto
      show "nrts nc <= nrts np"
      proof (cases "c = d")
        case cd: True
        with cc capd have ncc: "nc = ?c" by simp
        from h pc cd obtain q where q: "par s src = Some q" and p: "p = (if q = src then d else q)"
          by (auto split: option.splits simp: ne[symmetric])
        have "q ~= src" by (rule par_not_self[OF rk q])
        with p have pq: "p = q" by simp
        have "q ~= d" using q srcpar_ne_d by auto
        from pp pq `q ~= src` `q ~= d` nodes_c have cq: "caps s q = Some np" by simp
        from inv_kD(5)[OF inv q sn cq] have "nrts n <= nrts np" .
        moreover have "nrts nc = nrts n Int m" using ncc by simp
        ultimately show ?thesis by blast
      next
        case cn: False
        with h pc hh obtain q where q: "par s c = Some q" and p: "p = (if q = src then d else q)"
          by (auto split: option.splits simp: ne[symmetric])
        have c_old: "caps s c = Some nc" using cc cn hh nodes_c by simp
        show ?thesis
        proof (cases "q = src")
          case qs: True
          with p have pd: "p = d" by simp
          with pp capd have npc: "np = ?c" by simp
          have haskid: "has_kid s src"
          proof -
            from q qs have "par s c = Some src" by simp
            then show ?thesis unfolding has_kid_def by (rule exI)
          qed
          with nar have "nrts n Int m = nrts n & b = None" by auto
          then have "?c = n" by (cases b) auto
          moreover from inv_kD(5)[OF inv q c_old] qs sn have "nrts nc <= nrts n" by auto
          ultimately show ?thesis using npc by simp
        next
          case qn: False
          with p have pq: "p = q" by simp
          have "q ~= d" using conjunct2[OF inv_kD(2)[OF inv q]] dnull by blast
          with pp pq qn nodes_c have "caps s q = Some np" by simp
          then show ?thesis using inv_kD(5)[OF inv q c_old] by blast
        qed
      qed
    qed
  qed
qed

section \<open>Delete preserves the invariant\<close>

lemma par_after_delete:
  assumes "(case par s c of None => None | Some p0 => if p0 = sl then par s sl else Some p0) = Some p"
  shows "EX q. par s c = Some q & (q = sl --> par s sl = Some p) & (q ~= sl --> p = q)"
  using assms by (cases "par s c") (auto split: if_splits)

lemma delete_k_inv:
  assumes inv: "inv_k s" and op: "delete_k s sl = Done s'"
  shows "inv_k s'"
proof -
  obtain n where sn: "caps s sl = Some n"
    using op unfolding delete_k_def by (auto split: option.splits)
  have s': "s' = s(| caps := (caps s)(sl := None),
                     par := (%x. if x = sl then None
                                 else (case par s x of None => None
                                       | Some p => if p = sl then par s sl else Some p)) |)"
    using op sn unfolding delete_k_def by (auto split: if_splits)
  from inv_kD(1)[OF inv] obtain rk :: "slot => nat" where rk: "ALL c p. par s c = Some p --> rk p < rk c" by blast
  have parf: "ALL x. par s' x = (if x = sl then None
                                 else (case par s x of None => None | Some p => if p = sl then par s sl else Some p))"
    using s' by simp
  have capf: "ALL x. caps s' x = (if x = sl then None else caps s x)" using s' by simp
  show ?thesis
    unfolding inv_k_def
  proof (intro conjI)
    show "EX rk'::slot => nat. ALL c p. par s' c = Some p --> rk' p < rk' c"
    proof (rule exI[where x=rk], intro allI impI)
      fix c p assume h: "par s' c = Some p"
      from h parf have hh: "c ~= sl" by auto
      from h parf hh have h2: "(case par s c of None => None | Some p0 => if p0 = sl then par s sl else Some p0) = Some p" by simp
      from par_after_delete[OF h2] obtain q where q: "par s c = Some q" and pp: "q = sl --> par s sl = Some p" and p: "q ~= sl --> p = q" by auto
      show "rk p < rk c"
      proof (cases "q = sl")
        case True
        with pp have ps: "par s sl = Some p" by simp
        from rk ps have "rk p < rk sl" by blast
        moreover from rk q True have "rk sl < rk c" by blast
        ultimately show ?thesis by simp
      next
        case False
        with p have "p = q" by simp
        with q rk show ?thesis by blast
      qed
    qed
    show "ALL c p. par s' c = Some p --> caps s' c ~= None & caps s' p ~= None"
    proof (intro allI impI)
      fix c p assume h: "par s' c = Some p"
      from h parf have hh: "c ~= sl" by auto
      from h parf hh have h2: "(case par s c of None => None | Some p0 => if p0 = sl then par s sl else Some p0) = Some p" by simp
      from par_after_delete[OF h2] obtain q where q: "par s c = Some q" and pp: "q = sl --> par s sl = Some p" and p2: "q ~= sl --> p = q" by auto
      have cc: "caps s c ~= None" using inv_kD(2)[OF inv q] by simp
      show "caps s' c ~= None & caps s' p ~= None"
      proof (cases "q = sl")
        case True
        with pp have ps: "par s sl = Some p" by simp
        have "rk p < rk sl" using rk ps by blast
        then have pn: "p ~= sl" by auto
        have a2: "caps s p ~= None" using inv_kD(2)[OF inv ps] by simp
        have e1: "caps s' c = caps s c" using spec[OF capf, of c] hh by simp
        have e2: "caps s' p = caps s p" using spec[OF capf, of p] pn by simp
        show ?thesis using e1 e2 cc a2 by simp
      next
        case False
        have pq: "p = q" using p2 False by simp
        have a2: "caps s q ~= None" using inv_kD(2)[OF inv q] by simp
        have e1: "caps s' c = caps s c" using spec[OF capf, of c] hh by simp
        have e2: "caps s' q = caps s q" using spec[OF capf, of q] False by simp
        show ?thesis using e1 e2 cc a2 pq by simp
      qed
    qed
    show "ALL x. caps s' x ~= None --> valid_slot s' x"
      using capf inv_kD(3)[OF inv] s' by (auto simp: valid_slot_def)
    have isut': "is_ut s' = is_ut s" using s' by simp
    show "ALL c p nc np. par s' c = Some p --> caps s' c = Some nc --> caps s' p = Some np --> edge_inv s' nc np"
    proof (intro allI impI)
      fix c p nc np
      assume h: "par s' c = Some p" and cc: "caps s' c = Some nc" and pp: "caps s' p = Some np"
      from h parf have hh: "c ~= sl" by auto
      from h parf hh have h2: "(case par s c of None => None | Some p0 => if p0 = sl then par s sl else Some p0) = Some p" by simp
      from par_after_delete[OF h2] obtain q where q: "par s c = Some q" and a: "q = sl --> par s sl = Some p" and b: "q ~= sl --> p = q" by auto
      have c_old: "caps s c = Some nc" using cc capf hh by simp
      have p_old: "caps s p = Some np" using pp capf by (cases "p = sl") auto
      show "edge_inv s' nc np"
      proof (cases "q = sl")
        case True
        with a have ps: "par s sl = Some p" by simp
        from True q sn have e1: "edge_inv s nc n" using inv_kD(4)[OF inv q c_old] by simp
        from inv_kD(4)[OF inv ps sn p_old] have e2: "edge_inv s n np" .
        have "edge_inv s nc np"
        proof (cases "nkind np = KMem & is_ut s (nobj np)")
          case True then show ?thesis by (simp add: edge_inv_def)
        next
          case npn: False
          with e2 have e2': "edge_ok n np" by (simp add: edge_inv_def)
          show ?thesis
          proof (cases "edge_ok nc n")
            case True with e2' show ?thesis by (auto simp: edge_inv_def edge_ok_def)
          next
            case False
            with e1 have "nkind n = KMem & is_ut s (nobj n)" by (simp add: edge_inv_def)
            with e2' have "nkind np = KMem & is_ut s (nobj np)" by (simp add: edge_ok_def)
            with npn show ?thesis by blast
          qed
        qed
        then show ?thesis by (simp add: edge_inv_def isut')
      next
        case False
        with b have "p = q" by simp
        with q p_old have "edge_inv s nc np" using inv_kD(4)[OF inv q c_old] by simp
        then show ?thesis by (simp add: edge_inv_def isut')
      qed
    qed
    show "ALL c p nc np. par s' c = Some p --> caps s' c = Some nc --> caps s' p = Some np --> nrts nc <= nrts np"
    proof (intro allI impI)
      fix c p nc np
      assume h: "par s' c = Some p" and cc: "caps s' c = Some nc" and pp: "caps s' p = Some np"
      from h parf have hh: "c ~= sl" by auto
      from h parf hh have h2: "(case par s c of None => None | Some p0 => if p0 = sl then par s sl else Some p0) = Some p" by simp
      from par_after_delete[OF h2] obtain q where q: "par s c = Some q" and a: "q = sl --> par s sl = Some p" and b: "q ~= sl --> p = q" by auto
      have c_old: "caps s c = Some nc" using cc capf hh by simp
      have p_old: "caps s p = Some np" using pp capf by (cases "p = sl") auto
      show "nrts nc <= nrts np"
      proof (cases "q = sl")
        case True
        with a have ps: "par s sl = Some p" by simp
        from True q sn have e1: "nrts nc <= nrts n" using inv_kD(5)[OF inv q c_old] by simp
        from inv_kD(5)[OF inv ps sn p_old] have "nrts n <= nrts np" .
        with e1 show ?thesis by simp
      next
        case qn: False
        with b have "p = q" by simp
        with q p_old show ?thesis using inv_kD(5)[OF inv q c_old] by simp
      qed
    qed
  qed
qed

section \<open>Revoke reaches every descendant\<close>

lemma has_kid_rel:
  assumes "(x, y) : (cdt_rel s)^+" shows "EX c. par s c = Some y"
  using assms
proof (induct rule: trancl_induct)
  case (base y) then show ?case by (rule_tac x=x in exI) (simp add: cdt_rel_def)
next
  case (step y z) then show ?case by (rule_tac x=y in exI) (simp add: cdt_rel_def)
qed

lemma desc_leaf_removed:
  assumes leaf: "ALL c. par s c ~= Some l" and p1: "par s1 = (par s)(l := None)"
  shows "desc s1 sl = desc s sl - {l}"
proof -
  have sub: "cdt_rel s1 <= cdt_rel s" using p1 by (auto simp: cdt_rel_def split: if_splits)
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix x assume "x : desc s1 sl"
    then have x1: "(x, sl) : (cdt_rel s1)^+" by (simp add: desc_def)
    have "(x, sl) : (cdt_rel s)^+" by (rule trancl_mono[OF x1 sub])
    moreover have "x ~= l"
    proof
      assume xl: "x = l"
      with x1 obtain z where "(l, z) : cdt_rel s1" using tranclD[of l sl "cdt_rel s1"] by auto
      with p1 show False by (auto simp: cdt_rel_def)
    qed
    ultimately show "x : desc s sl - {l}" by (simp add: desc_def)
  next
    fix x assume "x : desc s sl - {l}"
    then have xs: "(x, sl) : (cdt_rel s)^+" and xl: "x ~= l" by (simp_all add: desc_def)
    from xs xl show "x : desc s1 sl" unfolding desc_def
    proof (induct rule: trancl_induct)
      case (base y)
      then show ?case using p1 by (auto simp: cdt_rel_def intro: r_into_trancl)
    next
      case (step y z)
      have xy: "(x, y) : (cdt_rel s1)^+" using step(3)[OF step(4)] by simp
      from has_kid_rel[OF xy] obtain c where c1: "par s1 c = Some y" by blast
      then have "c ~= l" using p1 by (auto split: if_splits)
      with c1 p1 have "par s c = Some y" by simp
      have yl: "y ~= l"
      proof
        assume "y = l"
        then have "par s c = Some l" using `par s c = Some y` by simp
        then show False using leaf by blast
      qed
      with step(2) p1 have "(y, z) : cdt_rel s1" by (auto simp: cdt_rel_def)
      with xy show ?case by (simp add: trancl_into_trancl)
    qed
  qed
qed

lemma revoke_leaf_inv:
  assumes inv: "inv_k s" and op: "revoke_leaf s sl l = Done s'"
  shows "inv_k s'"
proof -
  from op have ld: "l : desc s sl" and leaf: "~ has_kid s l"
    and s': "s' = s(| caps := (caps s)(l := None), par := (par s)(l := None) |)"
    unfolding revoke_leaf_def by (auto split: if_splits)
  from leaf have nokid: "ALL c. par s c ~= Some l" by (auto simp: has_kid_def)
  from inv_kD(1)[OF inv] obtain rk :: "slot => nat" where rk: "ALL c p. par s c = Some p --> rk p < rk c" by blast
  show ?thesis
    unfolding inv_k_def
  proof (intro conjI)
    show "EX rk'::slot => nat. ALL c p. par s' c = Some p --> rk' p < rk' c"
      apply (rule exI[where x=rk]) using s' rk by (auto simp: fun_upd_def split: if_splits)
    show "ALL c p. par s' c = Some p --> caps s' c ~= None & caps s' p ~= None"
      using s' nokid inv_kD(2)[OF inv] by (auto simp: fun_upd_def split: if_splits)
    show "ALL sl. caps s' sl ~= None --> valid_slot s' sl"
      using s' inv_kD(3)[OF inv] by (auto simp: fun_upd_def valid_slot_def split: if_splits)
    show "ALL c p nc np. par s' c = Some p --> caps s' c = Some nc --> caps s' p = Some np --> edge_inv s' nc np"
      using s' nokid inv_kD(4)[OF inv] by (auto simp: fun_upd_def edge_inv_def split: if_splits)
    show "ALL c p nc np. par s' c = Some p --> caps s' c = Some nc --> caps s' p = Some np --> nrts nc <= nrts np"
      using s' nokid inv_kD(5)[OF inv] by (auto simp: fun_upd_def split: if_splits)
  qed
qed

lemma revoke_leaf_desc:
  assumes "revoke_leaf s sl l = Done s'"
  shows "desc s' sl = desc s sl - {l}"
proof -
  from assms have leaf: "~ has_kid s l"
    and s': "s' = s(| caps := (caps s)(l := None), par := (par s)(l := None) |)"
    unfolding revoke_leaf_def by (auto split: if_splits)
  from leaf have nokid: "ALL c. par s c ~= Some l" by (auto simp: has_kid_def)
  show ?thesis by (rule desc_leaf_removed[OF nokid]) (simp add: s')
qed

inductive rev_steps :: "slot => cstate => cstate => bool" for sl where
  rev_refl: "rev_steps sl s s"
| rev_step: "revoke_leaf s sl l = Done s1 ==> rev_steps sl s1 s2 ==> rev_steps sl s s2"

lemma leaf_exists:
  assumes inv: "inv_k s" and fin: "finite {x. caps s x ~= None}" and ne: "desc s sl ~= {}"
  shows "EX l. l : desc s sl & ~ has_kid s l"
proof -
  from inv_kD(1)[OF inv] obtain rk :: "slot => nat" where rk: "ALL c p. par s c = Some p --> rk p < rk c" by blast
  have dsub: "desc s sl <= {x. caps s x ~= None}"
  proof
    fix x assume "x : desc s sl"
    then have "(x, sl) : (cdt_rel s)^+" by (simp add: desc_def)
    from tranclD[OF this] obtain z where "(x, z) : cdt_rel s" by blast
    then have "par s x = Some z" by (simp add: cdt_rel_def)
    with inv_kD(2)[OF inv this] show "x : {x. caps s x ~= None}" by simp
  qed
  have fd: "finite (desc s sl)" by (rule finite_subset[OF dsub fin])
  let ?A = "rk ` desc s sl"
  have fA: "finite ?A" and neA: "?A ~= {}" using fd ne by auto
  have mem: "Max ?A : ?A" by (rule Max_in[OF fA neA])
  then have "EX l:desc s sl. Max ?A = rk l" by (simp only: image_iff)
  then obtain l where ld: "l : desc s sl" and rl0: "Max ?A = rk l" by (rule bexE)
  then have rl: "rk l = Max ?A" by simp
  have mx: "ALL y : desc s sl. rk y <= rk l"
  proof
    fix y assume "y : desc s sl"
    then have "rk y : ?A" by (rule imageI)
    then have "rk y <= Max ?A" by (rule Max_ge[OF fA])
    with rl show "rk y <= rk l" by simp
  qed
  have "~ has_kid s l"
  proof
    assume "has_kid s l"
    then obtain c where c: "par s c = Some l" by (auto simp: has_kid_def)
    have "c : desc s sl" using ld c by (auto simp: desc_def cdt_rel_def trancl_into_trancl2)
    with mx have "rk c <= rk l" by blast
    moreover from rk c have "rk l < rk c" by blast
    ultimately show False by simp
  qed
  with ld show ?thesis by blast
qed

theorem revoke_reaches_every_descendant:
  assumes inv: "inv_k s" and fin: "finite {x. caps s x ~= None}"
  shows "EX s'. rev_steps sl s s' & desc s' sl = {} & inv_k s' & caps s' sl = caps s sl
            & (ALL x. x ~: desc s sl --> caps s' x = caps s x & par s' x = par s x)"
proof -
  have prem: "!!n s. card (desc s sl) = n ==> inv_k s ==> finite {x. caps s x ~= None} ==>
      EX s'. rev_steps sl s s' & desc s' sl = {} & inv_k s' & caps s' sl = caps s sl
            & (ALL x. x ~: desc s sl --> caps s' x = caps s x & par s' x = par s x)"
  proof -
    fix n
    show "!!s. card (desc s sl) = n ==> inv_k s ==> finite {x. caps s x ~= None} ==>
      EX s'. rev_steps sl s s' & desc s' sl = {} & inv_k s' & caps s' sl = caps s sl
            & (ALL x. x ~: desc s sl --> caps s' x = caps s x & par s' x = par s x)"
    proof (induct n)
      case 0
      from 0(3) 0(2) have dsub_fin: "finite (desc s sl)"
      proof -
        have "desc s sl <= {x. caps s x ~= None}"
        proof
          fix x assume "x : desc s sl"
          then have "(x, sl) : (cdt_rel s)^+" by (simp add: desc_def)
          from tranclD[OF this] obtain z where "(x, z) : cdt_rel s" by blast
          then have "par s x = Some z" by (simp add: cdt_rel_def)
          with inv_kD(2)[OF 0(2) this] show "x : {x. caps s x ~= None}" by simp
        qed
        then show ?thesis by (rule finite_subset[OF _ 0(3)])
      qed
      with 0(1) have "desc s sl = {}" by simp
      then show ?case using 0(2) rev_refl by (intro exI[of _ s]) auto
    next
      case (Suc n)
      from Suc(2) have ne: "desc s sl ~= {}" by auto
      from leaf_exists[OF Suc(3) Suc(4) ne] obtain l where ld: "l : desc s sl" and lf: "~ has_kid s l" by blast
      let ?s1 = "s(| caps := (caps s)(l := None), par := (par s)(l := None) |)"
      have op: "revoke_leaf s sl l = Done ?s1" using ld lf unfolding revoke_leaf_def by simp
      have inv1: "inv_k ?s1" using revoke_leaf_inv[OF Suc(3) op] .
      have d1: "desc ?s1 sl = desc s sl - {l}" using revoke_leaf_desc[OF op] .
      have fin1: "finite {x. caps ?s1 x ~= None}"
        using Suc(4) by (rule finite_subset[rotated]) (auto simp: fun_upd_def)
      have dfin: "finite (desc s sl)"
      proof -
        have "desc s sl <= {x. caps s x ~= None}"
        proof
          fix x assume "x : desc s sl"
          then have "(x, sl) : (cdt_rel s)^+" by (simp add: desc_def)
          from tranclD[OF this] obtain z where "(x, z) : cdt_rel s" by blast
          then have "par s x = Some z" by (simp add: cdt_rel_def)
          with inv_kD(2)[OF Suc(3) this] show "x : {x. caps s x ~= None}" by simp
        qed
        then show ?thesis by (rule finite_subset[OF _ Suc(4)])
      qed
      have card1: "card (desc ?s1 sl) = n" using d1 ld dfin Suc(2) by (simp add: card_Diff_singleton)
      from Suc(1)[OF card1 inv1 fin1] obtain s' where
        st: "rev_steps sl ?s1 s'" and dz: "desc s' sl = {}" and iv: "inv_k s'" and cs: "caps s' sl = caps ?s1 sl"
        and rest: "ALL x. x ~: desc ?s1 sl --> caps s' x = caps ?s1 x & par s' x = par ?s1 x" by blast
      from inv_kD(1)[OF Suc(3)] obtain rk :: "slot => nat" where rk: "ALL c p. par s c = Some p --> rk p < rk c" by blast
      have sl_nd: "sl ~: desc s sl"
      proof
        assume "sl : desc s sl"
        then have "(sl, sl) : (cdt_rel s)^+" by (simp add: desc_def)
        then have "rk sl < rk sl" by (rule tr_rank[OF rk])
        then show False by simp
      qed
      have sl_ne: "sl ~= l" using sl_nd ld by auto
      show ?case
      proof (rule exI[of _ s'], intro conjI)
        show "rev_steps sl s s'" by (rule rev_step[OF op st])
        show "desc s' sl = {}" by (rule dz)
        show "inv_k s'" by (rule iv)
        show "caps s' sl = caps s sl" using cs sl_ne by simp
        show "ALL x. x ~: desc s sl --> caps s' x = caps s x & par s' x = par s x"
        proof (intro allI impI)
          fix x assume xn: "x ~: desc s sl"
          then have "x ~: desc ?s1 sl" using d1 by auto
          with rest have r: "caps s' x = caps ?s1 x & par s' x = par ?s1 x" by blast
          have "x ~= l" using xn ld by auto
          with r show "caps s' x = caps s x & par s' x = par s x" by simp
        qed
      qed
    qed
  qed
  show ?thesis using prem[OF refl inv fin] .
qed

section \<open>Non-vacuity: a concrete state, a copy that succeeds, an untyped copy that is refused\<close>

definition s0 :: cstate where
  "s0 == (| caps = (%sl. if sl = (0, 0) then Some (| nkind = KEp, nobj = 7, nrts = {Rd, Wr, Gr}, nbdg = 0 |)
                         else if sl = (0, 2) then Some (| nkind = KMem, nobj = 9, nrts = {Rd, Wr}, nbdg = 0 |)
                         else None),
            par = (%sl. None), cnodes = (%c. if c = 0 then Some 4 else None),
            is_ut = (%rg. rg = 9), kids = (%rg. rg = 9) |)"

lemma s0_inv: "inv_k s0"
  unfolding inv_k_def s0_def valid_slot_def by (auto intro: exI[of _ "%x. 0"])

lemma copy_works:
  "EX s1. cs_copy s0 (0, 1) {Wr} (0, 0) {Rd} {Rd, Wr} = Done s1 & inv_k s1 & par s1 (0, 1) = Some (0, 0)"
proof -
  have "cs_copy s0 (0, 1) {Wr} (0, 0) {Rd} {Rd, Wr} = derive_k s0 (0, 1) (0, 0) {Rd, Wr} None"
    by (rule copy_with_rights) auto
  moreover have "EX s1. derive_k s0 (0, 1) (0, 0) {Rd, Wr} None = Done s1"
    unfolding derive_k_def s0_def empty_slot_def valid_slot_def ut_with_kids_def badge_ok_def by simp
  ultimately show ?thesis using derive_k_inv[OF s0_inv] derive_k_rights_shrink by metis
qed

lemma untyped_copy_refused: "cs_copy s0 (0, 3) {Wr} (0, 2) {Rd} {Rd, Wr} = Refused"
  unfolding cs_copy_def derive_k_def s0_def empty_slot_def valid_slot_def ut_with_kids_def by simp

lemma copy_without_write_denied: "cs_copy s0 (0, 1) {Rd} (0, 0) {Rd} {Rd} = Denied"
  by (rule copy_needs_path_rights) simp

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: RETYPE on top of the kernel-faithful capability model (PROOF-CSPACE, owner item "remove an oracle").
   In Synthyrion_CSpaceK an untyped region is two oracle predicates [is_ut] and [kids].  Here they are DERIVED from a real object table:
   [cview] overwrites the two fields of the capability state by predicates of the object table, so a capability operation can no longer
   assume a region is childless: the table says so.  Written from cspace.rs cs_retype_core and objects.rs retype_in_for:
   the source is a Memory capability with WRITE naming a live untyped object; the destination is an EMPTY slot of a CNode capability with
   WRITE; the new object takes the next frames of the region (its watermark [omark] rises by the frames charged, never falls); the new
   capability is installed as a CDT CHILD of the untyped capability (creation edge); a new CNode starts with every slot empty (F12).
   NOT MODELLED: destruction of objects (odead is never set; the last-capability rule and the queued teardown), the per-domain colour
   padding, device regions, the revoking flag, EPT/IO kinds, the frame count of a CNode (a CNode takes [n] frames and 2^bits slots as
   given), the rights the kernel gives each kind (new_rts is one fixed set; nothing below depends on its value, and the new capability carries new_rts INTERSECTED with the rights of the untyped capability, RETYPE-RIGHTS-CEILING-1), count > 1 (one object a call). *)
theory Synthyrion_CSpaceRetype
  imports SYNTHYRION_CSpaceK.Synthyrion_CSpaceK
begin

datatype otype = OFrame | OUntyped | OCNode nat | OTask | ONtfn

record obj =
  otp     :: otype
  opar    :: "nat option"       (* the untyped object it was retyped from *)
  ofirst  :: nat                (* first frame *)
  oframes :: nat
  omark   :: nat                (* untyped only: frames of the region already handed out *)
  odead   :: bool

record rstate =
  rcs    :: cstate
  objs   :: "nat => obj option"
  nextid :: nat

section \<open>The oracle is gone: is_ut and kids are read off the object table\<close>

definition ut_pred :: "(nat => obj option) => nat => bool" where
  "ut_pred os r == (EX ob. os r = Some ob & otp ob = OUntyped & ~ odead ob)"

definition kid_pred :: "(nat => obj option) => nat => bool" where
  "kid_pred os r == (EX c ob. os c = Some ob & opar ob = Some r & ~ odead ob)"

definition cview :: "rstate => cstate" where
  "cview rs == (rcs rs)(| is_ut := ut_pred (objs rs), kids := kid_pred (objs rs) |)"

(* every capability operation of Synthyrion_CSpaceK, run on the view *)
definition lift :: "rstate => cstate res => rstate res" where
  "lift rs r == (case r of Denied => Denied | Refused => Refused | Done c => Done (rs(| rcs := c |)))"

definition r_derive :: "rstate => slot => slot => right set => nat option => rstate res" where
  "r_derive rs d src m b == lift rs (derive_k (cview rs) d src m b)"

definition r_mutate :: "rstate => slot => slot => right set => nat option => rstate res" where
  "r_mutate rs d src m b == lift rs (mutate_k (cview rs) d src m b)"

definition r_delete :: "rstate => slot => rstate res" where
  "r_delete rs sl == lift rs (delete_k (cview rs) sl)"

definition r_revoke_leaf :: "rstate => slot => slot => rstate res" where
  "r_revoke_leaf rs sl l == lift rs (revoke_leaf (cview rs) sl l)"

section \<open>Retype\<close>

fun kind_of :: "otype => kind" where
  "kind_of OFrame = KMem" | "kind_of OUntyped = KMem" | "kind_of (OCNode _) = KMem"
| "kind_of OTask = KTask" | "kind_of ONtfn = KNtfn"

definition new_rts :: "otype => right set" where
  "new_rts ty == {Rd, Wr, Mp, Gr}"

fun cnode_ok :: "otype => bool" where
  "cnode_ok (OCNode bits) = (1 <= bits)" | "cnode_ok _ = True"

fun cn_size :: "otype => nat option => nat option" where
  "cn_size (OCNode bits) old = Some (2 ^ bits)" | "cn_size OFrame old = old" | "cn_size OUntyped old = old" | "cn_size OTask old = old" | "cn_size ONtfn old = old"

(* the CNode's slots at the id of a new object are wiped whatever they held: a new CNode starts EMPTY (F12, framenodes.rs register_cnode) *)
definition retype_apply :: "rstate => slot => slot => node => obj => otype => nat => rstate" where
  "retype_apply rs us d cu ou ty n ==
     rs(| rcs := (rcs rs)(| caps := (%sl. if fst sl = nextid rs then None
                                          else if sl = d then Some (| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty Int nrts cu, nbdg = 0 |)
                                          else caps (rcs rs) sl),
                            par := (%sl. if fst sl = nextid rs then None
                                         else if sl = d then Some us else par (rcs rs) sl),
                            cnodes := (%i. if i = nextid rs then cn_size ty None else cnodes (rcs rs) i) |),
          objs := (objs rs)(nobj cu := Some (ou(| omark := omark ou + n |)),
                            nextid rs := Some (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou,
                                                 oframes = n, omark = 0, odead = False |)),
          nextid := Suc (nextid rs) |)"

(* [vd] = the rights of the CNode capability on the destination path (resolve_cptr_r) *)
definition r_retype :: "rstate => slot => right set => otype => nat => slot => rstate res" where
  "r_retype rs us vd ty n d == (if Wr ~: vd then Denied else
     case caps (rcs rs) us of
       None => Refused
     | Some cu =>
         if nkind cu ~= KMem | Wr ~: nrts cu then Denied
         else (case objs rs (nobj cu) of
                 None => Denied
               | Some ou =>
                   if otp ou ~= OUntyped | odead ou then Denied
                   else if n = 0 | ~ empty_slot (rcs rs) d | ~ cnode_ok ty | oframes ou < omark ou + n then Refused
                   else Done (retype_apply rs us d cu ou ty n)))"

lemma r_retype_shape:
  assumes "r_retype rs us vd ty n d = Done rs'"
  obtains cu ou where "Wr : vd" "caps (rcs rs) us = Some cu" "nkind cu = KMem" "Wr : nrts cu"
    "objs rs (nobj cu) = Some ou" "otp ou = OUntyped" "~ odead ou" "0 < n" "empty_slot (rcs rs) d"
    "cnode_ok ty" "omark ou + n <= oframes ou" "rs' = retype_apply rs us d cu ou ty n"
proof -
  from assms have w: "Wr : vd" unfolding r_retype_def by (auto split: if_splits)
  from assms obtain cu where cu: "caps (rcs rs) us = Some cu" unfolding r_retype_def by (auto split: if_splits option.splits)
  from assms cu have k: "nkind cu = KMem" "Wr : nrts cu" unfolding r_retype_def by (auto split: if_splits option.splits)
  from assms cu obtain ou where ou: "objs rs (nobj cu) = Some ou" unfolding r_retype_def by (auto split: if_splits option.splits)
  from assms cu ou have o2: "otp ou = OUntyped" "~ odead ou" unfolding r_retype_def by (auto split: if_splits option.splits)
  from assms cu ou have o3: "0 < n" "empty_slot (rcs rs) d" "cnode_ok ty" "omark ou + n <= oframes ou"
    unfolding r_retype_def by (auto split: if_splits option.splits)
  from assms cu ou have o4: "rs' = retype_apply rs us d cu ou ty n" unfolding r_retype_def by (auto split: if_splits option.splits)
  show ?thesis by (rule that[OF w cu k(1) k(2) ou o2(1) o2(2) o3(1) o3(2) o3(3) o3(4) o4])
qed

section \<open>Invariant\<close>

definition fresh_ok :: "rstate => bool" where
  "fresh_ok rs == (ALL i. nextid rs <= i --> objs rs i = None & cnodes (rcs rs) i = None)"

(* the region tiling: children lie in the handed-out part of their region, and never overlap each other *)
definition tile_objs :: "(nat => obj option) => bool" where
  "tile_objs os ==
      (ALL u ou. os u = Some ou & otp ou = OUntyped --> omark ou <= oframes ou)
    & (ALL c oc u. os c = Some oc --> opar oc = Some u --> ~ odead oc -->
         (EX ou. os u = Some ou & ofirst ou <= ofirst oc & ofirst oc + oframes oc <= ofirst ou + omark ou))
    & (ALL c oc. os c = Some oc --> opar oc ~= Some c)
    & (ALL c1 c2 oc1 oc2 u. c1 ~= c2 --> os c1 = Some oc1 --> os c2 = Some oc2 -->
         opar oc1 = Some u --> opar oc2 = Some u --> ~ odead oc1 --> ~ odead oc2 -->
         ofirst oc1 + oframes oc1 <= ofirst oc2 | ofirst oc2 + oframes oc2 <= ofirst oc1)"

definition tile_ok :: "rstate => bool" where
  "tile_ok rs == tile_objs (objs rs)"

definition inv_rs :: "rstate => bool" where
  "inv_rs rs == inv_k (cview rs) & fresh_ok rs & tile_ok rs"

section \<open>The capability operations keep the invariant with the real table underneath\<close>

lemma cview_fields: "is_ut (cview rs) = ut_pred (objs rs)" "kids (cview rs) = kid_pred (objs rs)"
  unfolding cview_def by simp_all

lemma cview_lift:
  assumes "is_ut c = is_ut (cview rs)" and "kids c = kids (cview rs)"
  shows "cview (rs(| rcs := c |)) = c"
  using assms unfolding cview_def by (cases c) (auto simp: cview_fields)

lemma derive_fields: "derive_k s d src m b = Done s' ==> is_ut s' = is_ut s & kids s' = kids s"
  by (erule derive_k_shape) simp

lemma mutate_fields: "mutate_k s d src m b = Done s' ==> is_ut s' = is_ut s & kids s' = kids s"
  by (erule mutate_k_shape) simp

lemma delete_fields: "delete_k s sl = Done s' ==> is_ut s' = is_ut s & kids s' = kids s"
  unfolding delete_k_def by (auto split: option.splits if_splits)

lemma revoke_fields: "revoke_leaf s sl l = Done s' ==> is_ut s' = is_ut s & kids s' = kids s"
  unfolding revoke_leaf_def by (auto split: if_splits)

lemma objs_lift: "objs (rs(| rcs := c |)) = objs rs" "nextid (rs(| rcs := c |)) = nextid rs"
  by simp_all

lemma cnodes_derive: "derive_k s d src m b = Done s' ==> cnodes s' = cnodes s"
  by (erule derive_k_shape) simp

lemma cnodes_mutate: "mutate_k s d src m b = Done s' ==> cnodes s' = cnodes s"
  by (erule mutate_k_shape) simp

lemma cnodes_delete: "delete_k s sl = Done s' ==> cnodes s' = cnodes s"
  unfolding delete_k_def by (auto split: option.splits if_splits)

lemma cnodes_revoke: "revoke_leaf s sl l = Done s' ==> cnodes s' = cnodes s"
  unfolding revoke_leaf_def by (auto split: if_splits)

lemma lift_Done: "lift rs r = Done rs' ==> EX c. r = Done c & rs' = rs(| rcs := c |)"
  unfolding lift_def by (cases r) auto

lemma fresh_ok_lift: "fresh_ok rs ==> cnodes c = cnodes (rcs rs) ==> fresh_ok (rs(| rcs := c |))"
  unfolding fresh_ok_def by simp

lemma tile_ok_lift: "tile_ok rs ==> tile_ok (rs(| rcs := c |))"
  unfolding tile_ok_def by simp

lemma inv_rs_from:
  assumes inv: "inv_rs rs" and ik: "inv_k c" and f1: "is_ut c = is_ut (cview rs)" and f2: "kids c = kids (cview rs)"
    and cn: "cnodes c = cnodes (rcs rs)"
  shows "inv_rs (rs(| rcs := c |))"
proof -
  have v: "cview (rs(| rcs := c |)) = c" by (rule cview_lift[OF f1 f2])
  have fr: "fresh_ok rs" and ti: "tile_ok rs" using inv unfolding inv_rs_def by simp_all
  have "fresh_ok (rs(| rcs := c |))" by (rule fresh_ok_lift[OF fr cn])
  moreover have "tile_ok (rs(| rcs := c |))" by (rule tile_ok_lift[OF ti])
  ultimately show ?thesis unfolding inv_rs_def using v ik by simp
qed

lemma r_derive_inv: "inv_rs rs ==> r_derive rs d src m b = Done rs' ==> inv_rs rs'"
proof -
  assume inv: "inv_rs rs" and op: "r_derive rs d src m b = Done rs'"
  from op obtain c where c: "derive_k (cview rs) d src m b = Done c" and rs': "rs' = rs(| rcs := c |)"
    unfolding r_derive_def using lift_Done by blast
  from derive_fields[OF c] cview_fields have f: "is_ut c = is_ut (cview rs)" "kids c = kids (cview rs)" by simp_all
  have ikc: "inv_k c" by (rule derive_k_inv[OF _ c]) (use inv in "simp add: inv_rs_def")
  have cn: "cnodes c = cnodes (rcs rs)" using cnodes_derive[OF c] by (simp add: cview_def)
  show "inv_rs rs'" unfolding rs' by (rule inv_rs_from[OF inv ikc f(1) f(2) cn])
qed

lemma r_mutate_inv: "inv_rs rs ==> r_mutate rs d src m b = Done rs' ==> inv_rs rs'"
proof -
  assume inv: "inv_rs rs" and op: "r_mutate rs d src m b = Done rs'"
  from op obtain c where c: "mutate_k (cview rs) d src m b = Done c" and rs': "rs' = rs(| rcs := c |)"
    unfolding r_mutate_def using lift_Done by blast
  from mutate_fields[OF c] cview_fields have f: "is_ut c = is_ut (cview rs)" "kids c = kids (cview rs)" by simp_all
  have ikc: "inv_k c" by (rule mutate_k_inv[OF _ c]) (use inv in "simp add: inv_rs_def")
  have cn: "cnodes c = cnodes (rcs rs)" using cnodes_mutate[OF c] by (simp add: cview_def)
  show "inv_rs rs'" unfolding rs' by (rule inv_rs_from[OF inv ikc f(1) f(2) cn])
qed

lemma r_delete_inv: "inv_rs rs ==> r_delete rs sl = Done rs' ==> inv_rs rs'"
proof -
  assume inv: "inv_rs rs" and op: "r_delete rs sl = Done rs'"
  from op obtain c where c: "delete_k (cview rs) sl = Done c" and rs': "rs' = rs(| rcs := c |)"
    unfolding r_delete_def using lift_Done by blast
  from delete_fields[OF c] cview_fields have f: "is_ut c = is_ut (cview rs)" "kids c = kids (cview rs)" by simp_all
  have ikc: "inv_k c" by (rule delete_k_inv[OF _ c]) (use inv in "simp add: inv_rs_def")
  have cn: "cnodes c = cnodes (rcs rs)" using cnodes_delete[OF c] by (simp add: cview_def)
  show "inv_rs rs'" unfolding rs' by (rule inv_rs_from[OF inv ikc f(1) f(2) cn])
qed

lemma r_revoke_inv: "inv_rs rs ==> r_revoke_leaf rs sl l = Done rs' ==> inv_rs rs'"
proof -
  assume inv: "inv_rs rs" and op: "r_revoke_leaf rs sl l = Done rs'"
  from op obtain c where c: "revoke_leaf (cview rs) sl l = Done c" and rs': "rs' = rs(| rcs := c |)"
    unfolding r_revoke_leaf_def using lift_Done by blast
  from revoke_fields[OF c] cview_fields have f: "is_ut c = is_ut (cview rs)" "kids c = kids (cview rs)" by simp_all
  have ikc: "inv_k c" by (rule revoke_leaf_inv[OF _ c]) (use inv in "simp add: inv_rs_def")
  have cn: "cnodes c = cnodes (rcs rs)" using cnodes_revoke[OF c] by (simp add: cview_def)
  show "inv_rs rs'" unfolding rs' by (rule inv_rs_from[OF inv ikc f(1) f(2) cn])
qed

section \<open>Retype keeps the invariant\<close>

(* under the invariant a fresh id owns no slot, so wiping its slots changes nothing in a clean state *)
lemma wipe_noop:
  assumes "inv_k s" and "cnodes s i = None"
  shows "(%sl. if fst sl = i then None else caps s sl) = caps s"
    and "(%sl. if fst sl = i then None else par s sl) = par s"
proof -
  have nocap: "!!sl::slot. fst sl = i ==> caps s sl = None"
  proof -
    fix sl :: slot assume "fst sl = i"
    show "caps s sl = None"
    proof (rule ccontr)
      assume "caps s sl ~= None"
      then have "valid_slot s sl" by (rule inv_kD(3)[OF assms(1)])
      with `fst sl = i` assms(2) show False by (auto simp: valid_slot_def)
    qed
  qed
  show "(%sl. if fst sl = i then None else caps s sl) = caps s"
    by (rule ext) (simp add: nocap)
  show "(%sl. if fst sl = i then None else par s sl) = par s"
  proof (rule ext)
    fix sl
    show "(if fst sl = i then None else par s sl) = par s sl"
    proof (cases "fst sl = i")
      case True
      have "par s sl = None"
      proof (rule ccontr)
        assume "par s sl ~= None"
        then obtain p where "par s sl = Some p" by auto
        with inv_kD(2)[OF assms(1)] have "caps s sl ~= None" by blast
        with nocap True show False by simp
      qed
      with True show ?thesis by simp
    next
      case False then show ?thesis by simp
    qed
  qed
qed

lemma retype_cview_fields:
  assumes inv: "inv_rs rs" and esd: "empty_slot (rcs rs) d" and ap: "retype_apply rs us d cu ou ty n = rs'"
  shows "caps (cview rs') = (caps (cview rs))(d := Some (| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty Int nrts cu, nbdg = 0 |))"
    and "par (cview rs') = (par (cview rs))(d := Some us)"
    and "cnodes (cview rs') = (%i. if i = nextid rs then cn_size ty None else cnodes (cview rs) i)"
    and "is_ut (cview rs') = ut_pred (objs rs')"
proof -
  have ik: "inv_k (cview rs)" and fr: "fresh_ok rs" using inv unfolding inv_rs_def by simp_all
  have cn: "cnodes (cview rs) (nextid rs) = None" using fr unfolding fresh_ok_def cview_def by auto
  note w = wipe_noop[OF ik cn]
  have cc: "caps (cview rs) = caps (rcs rs)" and pp: "par (cview rs) = par (rcs rs)" and nn: "cnodes (cview rs) = cnodes (rcs rs)"
    unfolding cview_def by simp_all
  have fd: "fst d ~= nextid rs" using esd cn nn unfolding empty_slot_def valid_slot_def by auto
  have nc: "!!sl. fst sl = nextid rs ==> caps (cview rs) sl = None"
  proof -
    fix sl :: slot assume h: "fst sl = nextid rs"
    from fun_cong[OF w(1), of sl] show "caps (cview rs) sl = None" by (simp add: h)
  qed
  have np: "!!sl. fst sl = nextid rs ==> par (cview rs) sl = None"
  proof -
    fix sl :: slot assume h: "fst sl = nextid rs"
    from fun_cong[OF w(2), of sl] show "par (cview rs) sl = None" by (simp add: h)
  qed
  have e1: "caps (cview rs') = (%sl. if fst sl = nextid rs then None
                                    else if sl = d then Some (| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty Int nrts cu, nbdg = 0 |)
                                    else caps (rcs rs) sl)"
    by (simp add: ap[symmetric] cview_def retype_apply_def)
  have e2: "par (cview rs') = (%sl. if fst sl = nextid rs then None else if sl = d then Some us else par (rcs rs) sl)"
    by (simp add: ap[symmetric] cview_def retype_apply_def)
  show "caps (cview rs') = (caps (cview rs))(d := Some (| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty Int nrts cu, nbdg = 0 |))"
  proof (rule ext)
    fix sl :: slot
    show "caps (cview rs') sl = ((caps (cview rs))(d := Some (| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty Int nrts cu, nbdg = 0 |))) sl"
    proof (cases "fst sl = nextid rs")
      case True
      with fd have "sl ~= d" by auto
      with True e1 nc show ?thesis by simp
    next
      case False
      with e1 cc show ?thesis by (cases "sl = d") simp_all
    qed
  qed
  show "par (cview rs') = (par (cview rs))(d := Some us)"
  proof (rule ext)
    fix sl :: slot
    show "par (cview rs') sl = ((par (cview rs))(d := Some us)) sl"
    proof (cases "fst sl = nextid rs")
      case True
      with fd have "sl ~= d" by auto
      with True e2 np show ?thesis by simp
    next
      case False
      with e2 pp show ?thesis by (cases "sl = d") simp_all
    qed
  qed
  show "cnodes (cview rs') = (%i. if i = nextid rs then cn_size ty None else cnodes (cview rs) i)"
  proof -
    have x: "cnodes (cview rs') = (%i. if i = nextid rs then cn_size ty None else cnodes (rcs rs) i)"
      by (simp add: ap[symmetric] cview_def retype_apply_def)
    have nn2: "!!i. cnodes (cview rs) i = cnodes (rcs rs) i" using fun_cong[OF nn] by blast
    show ?thesis by (rule ext) (simp add: x nn2)
  qed
  show "is_ut (cview rs') = ut_pred (objs rs')" by (rule cview_fields(1))
qed

lemma retype_facts:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd ty n d = Done rs'"
  obtains cu ou where "Wr : vd" "caps (rcs rs) us = Some cu" "nkind cu = KMem" "Wr : nrts cu"
    "objs rs (nobj cu) = Some ou" "otp ou = OUntyped" "~ odead ou" "0 < n" "empty_slot (rcs rs) d"
    "omark ou + n <= oframes ou" "rs' = retype_apply rs us d cu ou ty n"
    "nobj cu < nextid rs" "objs rs (nextid rs) = None" "cnodes (rcs rs) (nextid rs) = None"
proof -
  from r_retype_shape[OF op] obtain cu ou where sh: "Wr : vd" "caps (rcs rs) us = Some cu" "nkind cu = KMem" "Wr : nrts cu"
    "objs rs (nobj cu) = Some ou" "otp ou = OUntyped" "~ odead ou" "0 < n" "empty_slot (rcs rs) d"
    "cnode_ok ty" "omark ou + n <= oframes ou" "rs' = retype_apply rs us d cu ou ty n" by blast
  from inv have fr: "fresh_ok rs" unfolding inv_rs_def by simp
  have g: "!!i. nextid rs <= i ==> objs rs i = None" using fr unfolding fresh_ok_def by blast
  have lt: "nobj cu < nextid rs"
  proof (rule ccontr)
    assume "~ nobj cu < nextid rs"
    then have "objs rs (nobj cu) = None" by (intro g) simp
    with sh(5) show False by simp
  qed
  have on: "objs rs (nextid rs) = None" by (rule g) simp
  have cn: "cnodes (rcs rs) (nextid rs) = None" using fr unfolding fresh_ok_def by blast
  show ?thesis by (rule that[OF sh(1) sh(2) sh(3) sh(4) sh(5) sh(6) sh(7) sh(8) sh(9) sh(11) sh(12) lt on cn])
qed

lemma retype_objs:
  assumes "rs' = retype_apply rs us d cu ou ty n" and "nobj cu ~= nextid rs"
  shows "objs rs' r = (if r = nobj cu then Some (ou(| omark := omark ou + n |))
          else if r = nextid rs then Some (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)
          else objs rs r)"
  using assms by (simp add: retype_apply_def)

lemma retype_nextid: "rs' = retype_apply rs us d cu ou ty n ==> nextid rs' = Suc (nextid rs)"
  by (simp add: retype_apply_def)

lemma retype_tile:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd ty n d = Done rs'"
  shows "tile_ok rs'"
proof -
  from retype_facts[OF inv op] obtain cu ou where
    cu: "caps (rcs rs) us = Some cu" and ou: "objs rs (nobj cu) = Some ou" and ou_ut: "otp ou = OUntyped"
    and fit: "omark ou + n <= oframes ou" and rs': "rs' = retype_apply rs us d cu ou ty n"
    and lt: "nobj cu < nextid rs" and on: "objs rs (nextid rs) = None" by blast
  have ne: "nobj cu ~= nextid rs" using lt by simp
  have O: "!!r. objs rs' r = (if r = nobj cu then Some (ou(| omark := omark ou + n |))
          else if r = nextid rs then Some (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)
          else objs rs r)" using retype_objs[OF rs' ne] by blast
  from inv have T: "tile_ok rs" unfolding inv_rs_def by simp
  have T1: "!!u ou2. objs rs u = Some ou2 ==> otp ou2 = OUntyped ==> omark ou2 <= oframes ou2" using T unfolding tile_ok_def tile_objs_def by blast
  have T2: "!!c oc u. objs rs c = Some oc ==> opar oc = Some u ==> ~ odead oc ==>
      (EX ou2. objs rs u = Some ou2 & ofirst ou2 <= ofirst oc & ofirst oc + oframes oc <= ofirst ou2 + omark ou2)"
    using T unfolding tile_ok_def tile_objs_def by blast
  have T3: "!!c oc. objs rs c = Some oc ==> opar oc ~= Some c" using T unfolding tile_ok_def tile_objs_def by blast
  have T4: "!!c1 c2 oc1 oc2 u. c1 ~= c2 ==> objs rs c1 = Some oc1 ==> objs rs c2 = Some oc2 ==>
         opar oc1 = Some u ==> opar oc2 = Some u ==> ~ odead oc1 ==> ~ odead oc2 ==>
         ofirst oc1 + oframes oc1 <= ofirst oc2 | ofirst oc2 + oframes oc2 <= ofirst oc1" using T unfolding tile_ok_def tile_objs_def by blast
  have old_of: "!!c oc. objs rs' c = Some oc ==> c ~= nextid rs ==>
      EX oc0. objs rs c = Some oc0 & opar oc0 = opar oc & ofirst oc0 = ofirst oc & oframes oc0 = oframes oc & odead oc0 = odead oc"
  proof -
    fix c oc assume h: "objs rs' c = Some oc" and cn: "c ~= nextid rs"
    show "EX oc0. objs rs c = Some oc0 & opar oc0 = opar oc & ofirst oc0 = ofirst oc & oframes oc0 = oframes oc & odead oc0 = odead oc"
    proof (cases "c = nobj cu")
      case True
      with h O cn have "oc = ou(| omark := omark ou + n |)" by simp
      with True ou show ?thesis by (intro exI[of _ ou]) simp
    next
      case False
      with h O cn show ?thesis by (intro exI[of _ oc]) simp
    qed
  qed
  have up_of: "!!u o3. objs rs u = Some o3 ==>
      EX o4. objs rs' u = Some o4 & ofirst o4 = ofirst o3 & oframes o4 = oframes o3 & omark o3 <= omark o4 & otp o4 = otp o3"
  proof -
    fix u o3 assume h: "objs rs u = Some o3"
    have un: "u ~= nextid rs" using h on by auto
    show "EX o4. objs rs' u = Some o4 & ofirst o4 = ofirst o3 & oframes o4 = oframes o3 & omark o3 <= omark o4 & otp o4 = otp o3"
    proof (cases "u = nobj cu")
      case True
      with h ou have "o3 = ou" by simp
      with True O show ?thesis by (intro exI[of _ "ou(| omark := omark ou + n |)"]) simp
    next
      case False
      with h O un show ?thesis by (intro exI[of _ o3]) simp
    qed
  qed
  show ?thesis unfolding tile_ok_def tile_objs_def
  proof (intro conjI allI impI)
    fix u o2 assume "objs rs' u = Some o2 & otp o2 = OUntyped"
    then have h: "objs rs' u = Some o2" and ut: "otp o2 = OUntyped" by simp_all
    show "omark o2 <= oframes o2"
    proof (cases "u = nobj cu")
      case True
      with h O have "o2 = ou(| omark := omark ou + n |)" by simp
      with fit show ?thesis by simp
    next
      case nc: False
      show ?thesis
      proof (cases "u = nextid rs")
        case True
        with h O nc have "o2 = (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)" by simp
        then show ?thesis by simp
      next
        case nu: False
        with h O nc have "objs rs u = Some o2" by simp
        from T1[OF this ut] show ?thesis .
      qed
    qed
  next
    fix c oc u assume h: "objs rs' c = Some oc" and pu: "opar oc = Some u" and nd: "~ odead oc"
    show "EX ou2. objs rs' u = Some ou2 & ofirst ou2 <= ofirst oc & ofirst oc + oframes oc <= ofirst ou2 + omark ou2"
    proof (cases "c = nextid rs")
      case True
      with h O ne have oc': "oc = (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)"
        by (simp split: if_splits)
      with pu have "u = nobj cu" by simp
      with O ou show ?thesis using oc' by (intro exI[of _ "ou(| omark := omark ou + n |)"]) simp
    next
      case cn: False
      from old_of[OF h cn] obtain oc0 where oc0: "objs rs c = Some oc0" "opar oc0 = opar oc" "ofirst oc0 = ofirst oc"
        "oframes oc0 = oframes oc" "odead oc0 = odead oc" by blast
      from T2[OF oc0(1)] pu oc0 nd obtain o3 where o3: "objs rs u = Some o3" "ofirst o3 <= ofirst oc" "ofirst oc + oframes oc <= ofirst o3 + omark o3"
        by metis
      from up_of[OF o3(1)] obtain o4 where "objs rs' u = Some o4" "ofirst o4 = ofirst o3" "omark o3 <= omark o4" by blast
      with o3 show ?thesis by (intro exI[of _ o4]) simp
    qed
  next
    fix c oc assume h: "objs rs' c = Some oc"
    show "opar oc ~= Some c"
    proof (cases "c = nextid rs")
      case True
      with h O ne have "oc = (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)"
        by (simp split: if_splits)
      with True lt show ?thesis by simp
    next
      case cn: False
      from old_of[OF h cn] obtain oc0 where "objs rs c = Some oc0" "opar oc0 = opar oc" by blast
      with T3 show ?thesis by metis
    qed
  next
    fix c1 c2 oc1 oc2 u
    assume dne: "c1 ~= c2" and h1: "objs rs' c1 = Some oc1" and h2: "objs rs' c2 = Some oc2"
      and p1: "opar oc1 = Some u" and p2: "opar oc2 = Some u" and n1: "~ odead oc1" and n2: "~ odead oc2"
    have newo: "!!oc. objs rs' (nextid rs) = Some oc ==> oc = (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)"
      using O ne by (simp split: if_splits)
    have cover: "!!c oc. objs rs' c = Some oc ==> c ~= nextid rs ==> opar oc = Some (nobj cu) ==> ~ odead oc ==>
        ofirst oc + oframes oc <= ofirst ou + omark ou"
    proof -
      fix c oc assume h: "objs rs' c = Some oc" and cn: "c ~= nextid rs" and pc: "opar oc = Some (nobj cu)" and nd: "~ odead oc"
      from old_of[OF h cn] obtain oc0 where oc0: "objs rs c = Some oc0" "opar oc0 = opar oc" "ofirst oc0 = ofirst oc"
        "oframes oc0 = oframes oc" "odead oc0 = odead oc" by blast
      from T2[OF oc0(1)] pc oc0 nd obtain o3 where "objs rs (nobj cu) = Some o3" "ofirst oc + oframes oc <= ofirst o3 + omark o3"
        by metis
      with ou show "ofirst oc + oframes oc <= ofirst ou + omark ou" by simp
    qed
    show "ofirst oc1 + oframes oc1 <= ofirst oc2 | ofirst oc2 + oframes oc2 <= ofirst oc1"
    proof (cases "c1 = nextid rs")
      case True
      with h1 have o1: "oc1 = (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)"
        using newo by blast
      from True dne have c2n: "c2 ~= nextid rs" by simp
      from o1 p1 have "u = nobj cu" by simp
      with p2 have "opar oc2 = Some (nobj cu)" by simp
      from cover[OF h2 c2n this n2] o1 show ?thesis by simp
    next
      case c1n: False
      show ?thesis
      proof (cases "c2 = nextid rs")
        case True
        with h2 have o2: "oc2 = (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)"
          using newo by blast
        from o2 p2 have "u = nobj cu" by simp
        with p1 have "opar oc1 = Some (nobj cu)" by simp
        from cover[OF h1 c1n this n1] o2 show ?thesis by simp
      next
        case c2n: False
        from old_of[OF h1 c1n] obtain a1 where a1: "objs rs c1 = Some a1" "opar a1 = opar oc1" "ofirst a1 = ofirst oc1"
          "oframes a1 = oframes oc1" "odead a1 = odead oc1" by blast
        from old_of[OF h2 c2n] obtain a2 where a2: "objs rs c2 = Some a2" "opar a2 = opar oc2" "ofirst a2 = ofirst oc2"
          "oframes a2 = oframes oc2" "odead a2 = odead oc2" by blast
        from T4[OF dne a1(1) a2(1)] p1 p2 n1 n2 a1 a2 show ?thesis by metis
      qed
    qed
  qed
qed


lemma retype_fresh:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd ty n d = Done rs'"
  shows "fresh_ok rs'"
proof -
  from retype_facts[OF inv op] obtain cu ou where rs': "rs' = retype_apply rs us d cu ou ty n"
    and lt: "nobj cu < nextid rs" and ou: "objs rs (nobj cu) = Some ou" by blast
  have ne: "nobj cu ~= nextid rs" using lt by simp
  have O: "!!r. objs rs' r = (if r = nobj cu then Some (ou(| omark := omark ou + n |))
          else if r = nextid rs then Some (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)
          else objs rs r)" using retype_objs[OF rs' ne] by blast
  have nid: "nextid rs' = Suc (nextid rs)" using retype_nextid[OF rs'] .
  have cn: "!!i. cnodes (rcs rs') i = (if i = nextid rs then cn_size ty None else cnodes (rcs rs) i)"
    using rs' by (simp add: retype_apply_def)
  from inv have fr: "fresh_ok rs" unfolding inv_rs_def by simp
  have g1: "!!i. nextid rs <= i ==> objs rs i = None" using fr unfolding fresh_ok_def by blast
  have g2: "!!i. nextid rs <= i ==> cnodes (rcs rs) i = None" using fr unfolding fresh_ok_def by blast
  show ?thesis unfolding fresh_ok_def nid
  proof (intro allI impI conjI)
    fix i assume h: "Suc (nextid rs) <= i"
    then have i1: "i ~= nobj cu" and i2: "i ~= nextid rs" using lt by auto
    have "objs rs i = None" by (rule g1) (use h in simp)
    with O i1 i2 show "objs rs' i = None" by simp
    have "cnodes (rcs rs) i = None" by (rule g2) (use h in simp)
    with cn i2 show "cnodes (rcs rs') i = None" by simp
  qed
qed

lemma retype_ut_mono:
  assumes rs': "rs' = retype_apply rs us d cu ou ty n" and ne: "nobj cu ~= nextid rs"
    and ou: "objs rs (nobj cu) = Some ou" and on: "objs rs (nextid rs) = None"
    and ut: "otp ou = OUntyped" and nd: "~ odead ou"
  shows "ut_pred (objs rs) r ==> ut_pred (objs rs') r"
    and "ut_pred (objs rs') (nobj cu)"
proof -
  have O: "!!r. objs rs' r = (if r = nobj cu then Some (ou(| omark := omark ou + n |))
          else if r = nextid rs then Some (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)
          else objs rs r)" using retype_objs[OF rs' ne] by blast
  show "ut_pred (objs rs') (nobj cu)" using O ut nd unfolding ut_pred_def by simp
  assume h: "ut_pred (objs rs) r"
  then obtain ob where ob: "objs rs r = Some ob" "otp ob = OUntyped" "~ odead ob" unfolding ut_pred_def by blast
  show "ut_pred (objs rs') r"
  proof (cases "r = nobj cu")
    case True
    then show ?thesis using O ut nd unfolding ut_pred_def by simp
  next
    case nc: False
    show ?thesis
    proof (cases "r = nextid rs")
      case True
      with ob on show ?thesis by simp
    next
      case nr: False
      from O nc nr ob show ?thesis unfolding ut_pred_def by simp
    qed
  qed
qed

lemma retype_invk:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd ty n d = Done rs'"
  shows "inv_k (cview rs')"
proof -
  from retype_facts[OF inv op] obtain cu ou where
    cu: "caps (rcs rs) us = Some cu" and kmem: "nkind cu = KMem" and esd: "empty_slot (rcs rs) d"
    and ou: "objs rs (nobj cu) = Some ou" and ut: "otp ou = OUntyped" and nd: "~ odead ou"
    and rs': "rs' = retype_apply rs us d cu ou ty n"
    and lt: "nobj cu < nextid rs" and on: "objs rs (nextid rs) = None" and cn0: "cnodes (rcs rs) (nextid rs) = None" by blast
  have ne: "nobj cu ~= nextid rs" using lt by simp
  note F = retype_cview_fields[OF inv esd rs'[symmetric]]
  note UM = retype_ut_mono[OF rs' ne ou on ut nd]
  let ?nn = "(| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty Int nrts cu, nbdg = 0 |)"
  have ik: "inv_k (cview rs)" using inv unfolding inv_rs_def by simp
  have cc: "caps (cview rs) = caps (rcs rs)" and pp: "par (cview rs) = par (rcs rs)" and nn: "cnodes (cview rs) = cnodes (rcs rs)"
    unfolding cview_def by simp_all
  have dnull: "caps (cview rs) d = None" and dvalid: "valid_slot (cview rs) d"
    using esd cc nn unfolding empty_slot_def valid_slot_def by simp_all
  have usocc: "caps (cview rs) us = Some cu" using cu cc by simp
  have ne2: "us ~= d" using usocc dnull by auto
  have nokid: "!!c. par (cview rs) c ~= Some d"
  proof
    fix c assume "par (cview rs) c = Some d"
    from conjunct2[OF inv_kD(2)[OF ik this]] dnull show False by simp
  qed
  obtain rk :: "slot => nat" where rk: "ALL c p. par (cview rs) c = Some p --> rk p < rk c" using inv_kD(1)[OF ik] by blast
  have isut': "is_ut (cview rs) r ==> is_ut (cview rs') r" for r
    using UM(1)[of r] F(4) cview_fields(1) by simp
  have utnew: "is_ut (cview rs') (nobj cu)" using UM(2) F(4) by simp
  show ?thesis unfolding inv_k_def
  proof (intro conjI)
    show "EX rk'::slot => nat. ALL c p. par (cview rs') c = Some p --> rk' p < rk' c"
    proof (rule exI[where x="rk(d := rk us + 1)"], intro allI impI)
      fix c p assume h: "par (cview rs') c = Some p"
      show "(rk(d := rk us + 1)) p < (rk(d := rk us + 1)) c"
      proof (cases "c = d")
        case True
        with h F(2) have "p = us" by simp
        with True ne2 show ?thesis by simp
      next
        case False
        with h F(2) have h0: "par (cview rs) c = Some p" by simp
        have "p ~= d" using nokid h0 by blast
        moreover have "rk p < rk c" using rk h0 by blast
        ultimately show ?thesis using False by simp
      qed
    qed
    show "ALL c p. par (cview rs') c = Some p --> caps (cview rs') c ~= None & caps (cview rs') p ~= None"
    proof (intro allI impI)
      fix c p assume h: "par (cview rs') c = Some p"
      show "caps (cview rs') c ~= None & caps (cview rs') p ~= None"
      proof (cases "c = d")
        case True
        with h F(2) have pu: "p = us" by simp
        with True F(1) usocc ne2 show ?thesis by simp
      next
        case False
        with h F(2) have h0: "par (cview rs) c = Some p" by simp
        have pd: "p ~= d" using nokid h0 by blast
        from inv_kD(2)[OF ik h0] have "caps (cview rs) c ~= None" "caps (cview rs) p ~= None" by simp_all
        with False pd F(1) show ?thesis by simp
      qed
    qed
    show "ALL sl. caps (cview rs') sl ~= None --> valid_slot (cview rs') sl"
    proof (intro allI impI)
      fix sl assume h: "caps (cview rs') sl ~= None"
      from dvalid obtain k where kd: "cnodes (cview rs) (fst d) = Some k" "snd d < k" unfolding valid_slot_def by blast
      have fdn: "fst d ~= nextid rs" using kd nn cn0 by auto
      show "valid_slot (cview rs') sl"
      proof (cases "sl = d")
        case True
        with kd fdn F(3) show ?thesis unfolding valid_slot_def by auto
      next
        case False
        with h F(1) have h0: "caps (cview rs) sl ~= None" by simp
        from inv_kD(3)[OF ik h0] obtain k2 where k2: "cnodes (cview rs) (fst sl) = Some k2" "snd sl < k2" unfolding valid_slot_def by blast
        have "fst sl ~= nextid rs" using k2 nn cn0 by auto
        with k2 F(3) show ?thesis unfolding valid_slot_def by auto
      qed
    qed
    show "ALL c p nc np. par (cview rs') c = Some p --> caps (cview rs') c = Some nc --> caps (cview rs') p = Some np --> edge_inv (cview rs') nc np"
    proof (intro allI impI)
      fix c p nc np
      assume h: "par (cview rs') c = Some p" and hc: "caps (cview rs') c = Some nc" and hp: "caps (cview rs') p = Some np"
      show "edge_inv (cview rs') nc np"
      proof (cases "c = d")
        case True
        with h F(2) have pu: "p = us" by simp
        with hp F(1) usocc ne2 have npc: "np = cu" by simp
        with kmem utnew show ?thesis unfolding edge_inv_def by simp
      next
        case False
        with h F(2) have h0: "par (cview rs) c = Some p" by simp
        have pd: "p ~= d" using nokid h0 by blast
        from hc False F(1) have hc0: "caps (cview rs) c = Some nc" by simp
        from hp pd F(1) have hp0: "caps (cview rs) p = Some np" by simp
        from inv_kD(4)[OF ik h0 hc0 hp0] have "edge_inv (cview rs) nc np" .
        then show ?thesis unfolding edge_inv_def using isut' by blast
      qed
    qed
    show "ALL c p nc np. par (cview rs') c = Some p --> caps (cview rs') c = Some nc --> caps (cview rs') p = Some np --> nrts nc <= nrts np"
    proof (intro allI impI)
      fix c p nc np
      assume h: "par (cview rs') c = Some p" and hc: "caps (cview rs') c = Some nc" and hp: "caps (cview rs') p = Some np"
      show "nrts nc <= nrts np"
      proof (cases "c = d")
        case True
        with h F(2) have pu: "p = us" by simp
        with hp F(1) usocc ne2 have npc: "np = cu" by simp
        from True hc F(1) have "nc = ?nn" by simp
        then show ?thesis using npc by (simp add: Int_lower2)
      next
        case False
        with h F(2) have h0: "par (cview rs) c = Some p" by simp
        have pd: "p ~= d" using nokid h0 by blast
        from hc False F(1) have hc0: "caps (cview rs) c = Some nc" by simp
        from hp pd F(1) have hp0: "caps (cview rs) p = Some np" by simp
        show ?thesis by (rule inv_kD(5)[OF ik h0 hc0 hp0])
      qed
    qed
  qed
qed

theorem retype_inv:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd ty n d = Done rs'"
  shows "inv_rs rs'"
  unfolding inv_rs_def using retype_invk[OF inv op] retype_fresh[OF inv op] retype_tile[OF inv op]
  unfolding tile_ok_def by blast

section \<open>What retype guarantees\<close>

(* 1. retype makes CHILDREN of the untyped: a new live object whose parent is the region, its capability a CDT child of the untyped capability *)
theorem retype_makes_a_child:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd ty n d = Done rs'"
  shows "EX cu nid ob nn. caps (rcs rs) us = Some cu & nid = nextid rs
      & objs rs' nid = Some ob & opar ob = Some (nobj cu) & ~ odead ob & oframes ob = n
      & kid_pred (objs rs') (nobj cu) & ut_pred (objs rs') (nobj cu)
      & caps (rcs rs') d = Some nn & nobj nn = nid & par (rcs rs') d = Some us & nrts nn <= nrts cu"
proof -
  from retype_facts[OF inv op] obtain cu ou where
    cu: "caps (rcs rs) us = Some cu" and ou: "objs rs (nobj cu) = Some ou" and ut: "otp ou = OUntyped" and nd: "~ odead ou"
    and esd: "empty_slot (rcs rs) d"
    and rs': "rs' = retype_apply rs us d cu ou ty n" and lt: "nobj cu < nextid rs" and on: "objs rs (nextid rs) = None" by blast
  have ne: "nobj cu ~= nextid rs" using lt by simp
  have O: "!!r. objs rs' r = (if r = nobj cu then Some (ou(| omark := omark ou + n |))
          else if r = nextid rs then Some (| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)
          else objs rs r)" using retype_objs[OF rs' ne] by blast
  let ?ob = "(| otp = ty, opar = Some (nobj cu), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)"
  have onew: "objs rs' (nextid rs) = Some ?ob" using O ne by simp
  have kp: "kid_pred (objs rs') (nobj cu)" unfolding kid_pred_def using onew by (intro exI[of _ "nextid rs"] exI[of _ ?ob]) simp
  have up: "ut_pred (objs rs') (nobj cu)" using retype_ut_mono(2)[OF rs' ne ou on ut nd] .
  have cd: "caps (rcs rs') d = Some (| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty Int nrts cu, nbdg = 0 |)"
    and pd: "par (rcs rs') d = Some us"
  proof -
    from esd have "fst d ~= nextid rs" using inv unfolding empty_slot_def valid_slot_def inv_rs_def fresh_ok_def by auto
    with rs' show "caps (rcs rs') d = Some (| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty Int nrts cu, nbdg = 0 |)"
      and "par (rcs rs') d = Some us" by (simp_all add: retype_apply_def)
  qed
  show ?thesis using cu onew kp up cd pd
    by (intro exI[of _ cu] exI[of _ "nextid rs"] exI[of _ ?ob] exI[of _ "(| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty Int nrts cu, nbdg = 0 |)"]) simp
qed

(* RETYPE-RIGHTS-CEILING-1 (owner 2026-11-10): the capability of a retyped object never has more rights than the untyped capability it was made through *)
theorem retype_cap_never_exceeds_the_untyped:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd ty n d = Done rs'" and cu: "caps (rcs rs) us = Some cu"
    and nn: "caps (rcs rs') d = Some nn"
  shows "nrts nn <= nrts cu"
proof -
  from retype_makes_a_child[OF inv op] cu obtain nn0 where "caps (rcs rs') d = Some nn0" "nrts nn0 <= nrts cu" by auto
  with nn show ?thesis by simp
qed

(* 2. a region with live children is never handed out twice: after the retype every attempt to derive (copy or mint) from a capability that names the region is refused *)
theorem retype_closes_the_region_to_copies:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd ty n d = Done rs'" and cu: "caps (rcs rs) us = Some cu"
    and nn: "caps (rcs rs') s2 = Some nn" and "nkind nn = KMem" and "nobj nn = nobj cu"
  shows "r_derive rs' dd s2 m b = Refused"
proof -
  from retype_makes_a_child[OF inv op] cu obtain ob where kp: "kid_pred (objs rs') (nobj cu)" and up: "ut_pred (objs rs') (nobj cu)" by auto
  have c2: "caps (cview rs') s2 = Some nn" using nn unfolding cview_def by simp
  have uw: "ut_with_kids (cview rs') nn" using assms(5,6) kp up unfolding ut_with_kids_def cview_def by simp
  have "derive_k (cview rs') dd s2 m b = Refused" by (rule derive_untyped_with_kids_refused[OF c2 uw])
  then show ?thesis unfolding r_derive_def lift_def by simp
qed

(* ... and the capabilities that name the region are not multiplied by ANY derive from a state where it has children *)
theorem derive_keeps_holders_with_real_table:
  assumes "r_derive rs d src m b = Done rs'" and "ut_pred (objs rs) u" and "kid_pred (objs rs) u"
  shows "caps_to (rcs rs') u = caps_to (cview rs) u"
proof -
  from assms(1) obtain c where c: "derive_k (cview rs) d src m b = Done c" and rs': "rs' = rs(| rcs := c |)"
    unfolding r_derive_def using lift_Done by blast
  have "caps_to c u = caps_to (cview rs) u"
    by (rule derive_keeps_region_holders[OF c]) (use assms(2,3) cview_fields in simp_all)
  then show ?thesis using rs' by simp
qed

(* 3. frames are never handed out twice: the new object's frames are disjoint from those of every other child of the region, and inside the part of the region already charged *)
theorem retype_frames_are_fresh:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd ty n d = Done rs'" and cu: "caps (rcs rs) us = Some cu"
    and oc: "objs rs c = Some oc" and "opar oc = Some (nobj cu)" and "~ odead oc"
  shows "EX ou nw. objs rs (nobj cu) = Some ou & objs rs' (nextid rs) = Some nw
      & ofirst oc + oframes oc <= ofirst nw & ofirst nw + oframes nw <= ofirst ou + omark ou + n & oframes nw = n"
proof -
  from retype_facts[OF inv op] obtain cu2 ou where
    cu2: "caps (rcs rs) us = Some cu2" and ou: "objs rs (nobj cu2) = Some ou" and rs': "rs' = retype_apply rs us d cu2 ou ty n"
    and lt: "nobj cu2 < nextid rs" and on: "objs rs (nextid rs) = None" by blast
  have cueq: "cu2 = cu" using cu2 cu by simp
  have ne: "nobj cu2 ~= nextid rs" using lt by simp
  have onew: "objs rs' (nextid rs) = Some (| otp = ty, opar = Some (nobj cu2), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)"
    using retype_objs[OF rs' ne] ne by simp
  from inv have T: "tile_ok rs" unfolding inv_rs_def by simp
  have T2: "!!c oc u. objs rs c = Some oc ==> opar oc = Some u ==> ~ odead oc ==>
      (EX ou2. objs rs u = Some ou2 & ofirst ou2 <= ofirst oc & ofirst oc + oframes oc <= ofirst ou2 + omark ou2)"
    using T unfolding tile_ok_def tile_objs_def by blast
  from T2[OF oc assms(5) assms(6)] ou cueq obtain ou3 where "objs rs (nobj cu) = Some ou3" "ofirst oc + oframes oc <= ofirst ou3 + omark ou3" by blast
  with ou cueq have "ofirst oc + oframes oc <= ofirst ou + omark ou" by simp
  with onew ou cueq show ?thesis by (intro exI[of _ ou] exI[of _ "(| otp = ty, opar = Some (nobj cu2), ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)"]) simp
qed

(* 4. F12: a new CNode starts with every slot empty, whatever the memory held there (unconditional: no assumption about the old contents) *)
theorem retype_apply_cnode_starts_empty:
  assumes "i < 2 ^ bits"
  shows "caps (rcs (retype_apply rs us d cu ou (OCNode bits) n)) (nextid rs, i) = None"
    and "cnodes (rcs (retype_apply rs us d cu ou (OCNode bits) n)) (nextid rs) = Some (2 ^ bits)"
  by (simp_all add: retype_apply_def)

theorem retype_cnode_installed_empty:
  assumes inv: "inv_rs rs" and op: "r_retype rs us vd (OCNode bits) n d = Done rs'" and "i < 2 ^ bits"
  shows "caps (rcs rs') (nextid rs, i) = None & cnodes (rcs rs') (nextid rs) = Some (2 ^ bits)"
proof -
  from retype_facts[OF inv op] obtain cu ou where "rs' = retype_apply rs us d cu ou (OCNode bits) n" by blast
  then show ?thesis using retype_apply_cnode_starts_empty[OF assms(3)] by simp
qed

end

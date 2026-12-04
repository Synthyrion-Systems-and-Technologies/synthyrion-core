(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the retype model (Synthyrion_CSpaceRetype).  Each defines retype with ONE rule of the kernel removed and PROVES, on a concrete state,
   that the broken variant violates the property the real operation keeps.  Must build green.  The sessions SYNTHYRION_Plant_RetypeMark_Attempt,
   SYNTHYRION_Plant_RetypeChild_Attempt and SYNTHYRION_Plant_RetypeDirty_Attempt try to prove the real property for the broken variant and must FAIL. *)
theory Plant_ConvictRetype
  imports SYNTHYRION_CSpaceRetype.Synthyrion_CSpaceRetype
begin

(* plant 1 (objects.rs: the watermark only rises): the region's watermark is NOT advanced by the retype *)
definition bad_apply_mark :: "rstate => slot => slot => node => obj => otype => nat => rstate" where
  "bad_apply_mark rs us d cu ou ty n == (retype_apply rs us d cu ou ty n)(| objs := (objs (retype_apply rs us d cu ou ty n))(nobj cu := Some ou) |)"

(* plant 2 (cs_retype_core: the new object is a child of the region): the new object is recorded without a parent *)
definition bad_apply_child :: "rstate => slot => slot => node => obj => otype => nat => rstate" where
  "bad_apply_child rs us d cu ou ty n == (retype_apply rs us d cu ou ty n)(|
       objs := (objs (retype_apply rs us d cu ou ty n))(nextid rs := Some (| otp = ty, opar = None, ofirst = ofirst ou + omark ou, oframes = n, omark = 0, odead = False |)) |)"

(* plant 3 (framenodes.rs register_cnode: the record area starts empty): the slots of the new CNode are taken as found *)
definition bad_apply_dirty :: "rstate => slot => slot => node => obj => otype => nat => rstate" where
  "bad_apply_dirty rs us d cu ou ty n == (retype_apply rs us d cu ou ty n)(|
       rcs := (rcs (retype_apply rs us d cu ou ty n))(| caps := (%sl. if sl = d then Some (| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty, nbdg = 0 |)
                                                                 else caps (rcs rs) sl) |) |)"

(* plant 4 (RETYPE-RIGHTS-CEILING-1): the new capability gets the kind's rights whole, not intersected with the untyped capability's rights *)
definition bad_apply_ceiling :: "rstate => slot => slot => node => obj => otype => nat => rstate" where
  "bad_apply_ceiling rs us d cu ou ty n == (retype_apply rs us d cu ou ty n)(|
       rcs := (rcs (retype_apply rs us d cu ou ty n))(| caps := (%sl. if fst sl = nextid rs then None
                                                                  else if sl = d then Some (| nkind = kind_of ty, nobj = nextid rs, nrts = new_rts ty, nbdg = 0 |)
                                                                  else caps (rcs rs) sl) |) |)"

(* a concrete state: CNode 0 with 8 slots, an untyped capability in slot (0,0) naming region 5 (4 frames, none used), next id 6 *)
definition r0 :: rstate where
  "r0 == (| rcs = (| caps = (%sl. if sl = (0, 0) then Some (| nkind = KMem, nobj = 5, nrts = {Rd, Wr}, nbdg = 0 |) else None),
                      par = (%sl. None), cnodes = (%c. if c = 0 then Some 8 else None), is_ut = (%r. False), kids = (%r. False) |),
            objs = (%ob. if ob = 5 then Some (| otp = OUntyped, opar = None, ofirst = 0, oframes = 4, omark = 0, odead = False |) else None),
            nextid = 6 |)"

lemma r0_retypes: "EX r1. r_retype r0 (0, 0) {Wr} OFrame 1 (0, 1) = Done r1 & (EX ob. objs r1 6 = Some ob & ofirst ob = 0 & oframes ob = 1)
                       & (EX u. objs r1 5 = Some u & omark u = 1)"
  unfolding r_retype_def r0_def retype_apply_def empty_slot_def valid_slot_def by (simp add: fun_upd_def)

lemma r0_second_retype_is_disjoint:
  "EX r1 r2. r_retype r0 (0, 0) {Wr} OFrame 1 (0, 1) = Done r1 & r_retype r1 (0, 0) {Wr} OFrame 1 (0, 2) = Done r2
      & (EX a b. objs r2 6 = Some a & objs r2 7 = Some b & ofirst a = 0 & ofirst b = 1)"
  unfolding r_retype_def r0_def retype_apply_def empty_slot_def valid_slot_def by (simp add: fun_upd_def)

lemma plant_mark_overlaps:
  "(EX a b. objs (bad_apply_mark (bad_apply_mark r0 (0, 0) (0, 1) (| nkind = KMem, nobj = 5, nrts = {Rd, Wr}, nbdg = 0 |)
                       (| otp = OUntyped, opar = None, ofirst = 0, oframes = 4, omark = 0, odead = False |) OFrame 1)
                     (0, 0) (0, 2) (| nkind = KMem, nobj = 5, nrts = {Rd, Wr}, nbdg = 0 |)
                       (| otp = OUntyped, opar = None, ofirst = 0, oframes = 4, omark = 0, odead = False |) OFrame 1) 7 = Some b
        & objs (bad_apply_mark r0 (0, 0) (0, 1) (| nkind = KMem, nobj = 5, nrts = {Rd, Wr}, nbdg = 0 |)
                       (| otp = OUntyped, opar = None, ofirst = 0, oframes = 4, omark = 0, odead = False |) OFrame 1) 6 = Some a
        & ofirst a = ofirst b)"
  unfolding bad_apply_mark_def r0_def retype_apply_def by (simp add: fun_upd_def)

lemma plant_nochild_leaves_the_region_childless:
  "~ kid_pred (objs (bad_apply_child r0 (0, 0) (0, 1) (| nkind = KMem, nobj = 5, nrts = {Rd, Wr}, nbdg = 0 |)
                       (| otp = OUntyped, opar = None, ofirst = 0, oframes = 4, omark = 0, odead = False |) OFrame 1)) 5"
  unfolding bad_apply_child_def kid_pred_def r0_def retype_apply_def by (simp add: fun_upd_def)

lemma real_retype_makes_the_region_a_parent:
  "EX r1. r_retype r0 (0, 0) {Wr} OFrame 1 (0, 1) = Done r1 & kid_pred (objs r1) 5"
  unfolding r_retype_def r0_def retype_apply_def empty_slot_def valid_slot_def kid_pred_def
  apply (simp add: fun_upd_def)
  apply (rule exI[of _ 6])
  apply simp
  done

(* a dirty frame: slot (6,2) of the CNode that will get id 6 already holds a sealed record *)
definition r0_dirty :: rstate where
  "r0_dirty == r0(| rcs := (rcs r0)(| caps := (%sl. if sl = (0, 0) then Some (| nkind = KMem, nobj = 5, nrts = {Rd, Wr}, nbdg = 0 |)
                                                    else if sl = (6, 2) then Some (| nkind = KEp, nobj = 99, nrts = {Rd, Wr}, nbdg = 0 |) else None) |) |)"

lemma plant_dirty_cnode_starts_occupied:
  "caps (rcs (bad_apply_dirty r0_dirty (0, 0) (0, 1) (| nkind = KMem, nobj = 5, nrts = {Rd, Wr}, nbdg = 0 |)
              (| otp = OUntyped, opar = None, ofirst = 0, oframes = 4, omark = 0, odead = False |) (OCNode 2) 1)) (6, 2) ~= None"
  unfolding bad_apply_dirty_def r0_dirty_def r0_def retype_apply_def by (simp add: fun_upd_def)

lemma real_retype_wipes_the_dirty_cnode:
  "caps (rcs (retype_apply r0_dirty (0, 0) (0, 1) (| nkind = KMem, nobj = 5, nrts = {Rd, Wr}, nbdg = 0 |)
              (| otp = OUntyped, opar = None, ofirst = 0, oframes = 4, omark = 0, odead = False |) (OCNode 2) 1)) (6, 2) = None"
  unfolding r0_dirty_def r0_def retype_apply_def by (simp add: fun_upd_def)


lemma plant_no_ceiling_grants_more_than_the_untyped_holds:
  "Mp : nrts (the (caps (rcs (bad_apply_ceiling r0 (0, 0) (0, 1) (| nkind = KMem, nobj = 5, nrts = {Rd, Wr}, nbdg = 0 |)
              (| otp = OUntyped, opar = None, ofirst = 0, oframes = 4, omark = 0, odead = False |) OFrame 1)) (0, 1)))
   & Mp ~: {Rd, Wr}"
  unfolding bad_apply_ceiling_def r0_def retype_apply_def new_rts_def by (simp add: fun_upd_def)

lemma real_retype_keeps_the_ceiling:
  "EX r1 nn. r_retype r0 (0, 0) {Wr} OFrame 1 (0, 1) = Done r1 & caps (rcs r1) (0, 1) = Some nn & nrts nn <= {Rd, Wr}"
  unfolding r_retype_def r0_def retype_apply_def empty_slot_def valid_slot_def new_rts_def by (simp add: fun_upd_def)

end

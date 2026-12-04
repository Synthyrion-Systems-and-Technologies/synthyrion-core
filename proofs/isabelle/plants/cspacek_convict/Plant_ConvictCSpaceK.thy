(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the kernel-faithful capability model (Synthyrion_CSpaceK).  Each defines the operation as it would be
   with ONE kernel check removed (the two CSPACE-AUTHORITY-1 fixes) and PROVES, on a concrete state, that the
   broken variant violates the property the real operation keeps.  Must build green.  The sessions
   SYNTHYRION_Plant_CSpaceKUntyped_Attempt and SYNTHYRION_Plant_CSpaceKRights_Attempt try to prove the real property for
   the broken variant and must FAIL. *)
theory Plant_ConvictCSpaceK
  imports SYNTHYRION_CSpaceK.Synthyrion_CSpaceK
begin

(* plant 1: derive_ids without the untyped-with-children refusal (feature plant_cs_untyped_copy_with_children) *)
definition bad_derive_k :: "cstate => slot => slot => right set => nat option => cstate res" where
  "bad_derive_k s d src m b == (case caps s src of
      None => Refused
    | Some n =>
        if ~ empty_slot s d then Refused
        else if ~ badge_ok n b then Refused
        else Done (s(| caps := (caps s)(d := Some (n(| nrts := nrts n Int m,
                                                         nbdg := (case b of None => nbdg n | Some x => x) |))),
                       par := (par s)(d := Some src) |)))"

(* plant 2: the by-pointer copy that ignores the rights of the CNode capability on the path
   (feature plant_cs_path_rights_unchecked) *)
definition bad_cs_copy :: "cstate => slot => right set => slot => right set => right set => cstate res" where
  "bad_cs_copy s d vd src vs m == derive_k s d src m None"

lemma plant_untyped_copy_adds_a_holder:
  "EX s'. bad_derive_k s0 (0, 3) (0, 2) {Rd} None = Done s'
        & (0, 3) : caps_to s' 9 & (0, 3) ~: caps_to s0 9"
  unfolding bad_derive_k_def s0_def empty_slot_def valid_slot_def badge_ok_def caps_to_def
  by (simp add: fun_upd_def)

(* and the real operation refuses exactly this input *)
lemma real_derive_refuses_what_the_plant_accepts:
  "derive_k s0 (0, 3) (0, 2) {Rd} None = Refused"
  unfolding derive_k_def s0_def empty_slot_def valid_slot_def ut_with_kids_def by simp

lemma plant_pathless_copy_is_not_denied:
  "bad_cs_copy s0 (0, 1) {Rd} (0, 0) {Rd} {Rd} ~= Denied"
  unfolding bad_cs_copy_def s0_def derive_k_def empty_slot_def valid_slot_def badge_ok_def ut_with_kids_def
  by simp

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for Synthyrion_CSpaceKX (F10 stamps, F11 slot bound, F13 ring order).  Each defines the operation with ONE rule removed and PROVES, on a
   concrete state, that the broken variant violates the property the real operation keeps.  Must build green.  The sessions
   SYNTHYRION_Plant_CSpaceKXRange_Attempt, ..Stamp_Attempt and ..Order_Attempt try to prove the real property for the broken variant and must FAIL. *)
theory Plant_ConvictCSpaceKX
  imports SYNTHYRION_CSpaceKX.Synthyrion_CSpaceKX
begin

(* plant F11 (slot_addr bounds the slot): the destination is only required to be empty, not inside its CNode *)
definition bad_derive_range :: "cstate => slot => slot => right set => nat option => cstate res" where
  "bad_derive_range s d src m b == (case caps s src of
      None => Refused
    | Some n =>
        if caps s d ~= None then Refused
        else if ut_with_kids s n then Refused
        else if ~ badge_ok n b then Refused
        else Done (s(| caps := (caps s)(d := Some (n(| nrts := nrts n Int m, nbdg := (case b of None => nbdg n | Some x => x) |))),
                       par := (par s)(d := Some src) |)))"

(* plant F10 (remove_unchecked / heal compare the id of the record at the place): removal by reference ignores the stamp *)
definition bad_remove_ref :: "xstate => slot * nat => xstate res" where
  "bad_remove_ref x r == x_delete x (fst r)"

(* plant F13 (ring_order): contain rebuilds the ring in slot order *)
definition bad_contain :: "xstate => slot set => xstate res" where
  "bad_contain x R == (if (ALL l:R. caps (xs x) l ~= None & ~ has_kid (xs x) l)
      then Done (x(| xs := (xs x)(| caps := (%sl. if sl : R then None else caps (xs x) sl),
                                    par := (%sl. if sl : R then None else par (xs x) sl) |),
                     ring := (%p. if p : R then [] else sort_key (%c. fst c * 1000000 + snd c) (filter (%c. c ~: R) (ring x p))) |))
      else Refused)"

lemma plant_range_derives_outside_the_cnode:
  "bad_derive_range s0 (0, 9) (0, 0) {Rd} None ~= Refused & derive_k s0 (0, 9) (0, 0) {Rd} None = Refused"
  unfolding bad_derive_range_def derive_k_def s0_def empty_slot_def valid_slot_def badge_ok_def ut_with_kids_def by simp

definition x0 :: xstate where
  "x0 == (| xs = s0, ring = (%p. if p = (0, 0) then [(0, 5), (0, 2)] else []), stamp = (%sl. if sl = (0, 0) then 5 else 0), nxt = 6 |)"

(* the capability at (0,0) has stamp 5; a reference with stamp 3 is stale *)
lemma plant_stale_reference_removes_the_live_record:
  "x_remove_ref x0 ((0, 0), 3) = Refused & (EX x'. bad_remove_ref x0 ((0, 0), 3) = Done x')"
  unfolding x_remove_ref_def bad_remove_ref_def live_ref_def x0_def x_delete_def delete_k_def s0_def caps_to_def
  by (simp add: fun_upd_def)

lemma plant_resorted_ring:
  "(EX x'. bad_contain x0 {} = Done x' & ring x' (0, 0) = [(0, 2), (0, 5)])
   & (EX x'. x_contain x0 {} = Done x' & ring x' (0, 0) = [(0, 5), (0, 2)])"
  unfolding bad_contain_def x_contain_def x0_def by simp

end

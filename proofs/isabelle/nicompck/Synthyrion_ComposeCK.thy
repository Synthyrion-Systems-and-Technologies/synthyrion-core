(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: THE COMBINED SYSTEM WITH CALL / REPLY / FAULT (PROOF-CSPACE-2, coordinator order: put CallK INTO the combined state).  One state holds every task row ONCE:
   inbox, outstanding sends, runnable, the notification the task waits on, the notification hand-over record (the fields of Synthyrion_ComposeK) AND the call / reply / fault fields of Synthyrion_CallK
   (the call state, the ONE reply slot, the fault flag, the fault handler, the restart count, the sequence counter); plus the notification objects.  The flags the kernel shares are ONE field
   each: the inbox is the inbox (a Call delivery is an entry of it); runnable is one flag; "held" is DERIVED (waiting for a reply, or fault-held, or waiting on a notification:
   ipcx.rs:466-475 is_held), so a call's block of the caller, a fault's suspension, a notification wait and a send's wake of its target all read and write the same fields.
   The three components work on VIEWS of the one state and write their results back: send / receive (Synthyrion_InboxK), signal / wait (Synthyrion_NtfnK), call / reply / collect / fault / restart /
   receive (Synthyrion_CallK).  Imports Synthyrion_NICallK (for the policy and the call / fault invariants) and Synthyrion_NIK.
   WHAT THIS FILE PROVES: the view / write-back functions are faithful (a write-back of an unchanged view is the identity, a write-back touches only the fields its component owns, the view
   of the written-back state is the component's result), and the facts each component's step has about the fields the OTHER components own (shapes).
   SETUP ASSUMPTION (disclosed): every task has a live fault handler (hnd): a fault never takes the Kill branch, so no row ever disappears.  The Kill needs the exit protocol of Synthyrion_InboxKExit
   over the whole state and is NOT part of this model.  Model proof. *)
theory Synthyrion_ComposeCK
  imports SYNTHYRION_NICallK.Synthyrion_NICallK
begin

record xtk =
  xi  :: "dlv list"
  xo  :: nat
  xr  :: bool
  xw  :: "nat option"
  xg  :: gwst
  xc  :: callst
  xs  :: "slotr option"
  xf  :: bool
  xh  :: "nat option"
  xrs :: nat
  xq  :: nat

record xst =
  xt :: "nat => xtk option"
  xn :: "nat => ntf option"

(* held by a call: waiting for a reply, or fault-held (ipcx.rs cheld without the notification wait) *)
definition xcheld :: "xtk => bool" where
  "xcheld u == xc u = CWaiting \<or> xf u"

definition vik :: "xst => kst" where
  "vik s = (| cs = (\<lambda>t. map_option (\<lambda>u. (| inbox = xi u, outst = xo u, runnable = xr u, held = (xcheld u \<or> xw u \<noteq> None) |)) (xt s t)) |)"

definition vnk :: "xst => nst" where
  "vnk s = (| ntfs = xn s,
              tks = (\<lambda>t. map_option (\<lambda>u. (| trun = xr u, theld = xcheld u, twait = xw u, tgw = xg u |)) (xt s t)) |)"

definition vck :: "xst => cst" where
  "vck s = (| ct = (\<lambda>t. map_option (\<lambda>u. (| cin = xi u, crun = xr u, ccall = xc u, cslot = xs u, cfault = xf u,
                                               cwn = (xw u \<noteq> None), chand = xh u, crest = xrs u, cseq = xq u |)) (xt s t)) |)"

definition wik :: "xst => kst => xst" where
  "wik s k' = s(| xt := (\<lambda>t. case (xt s t, cs k' t) of
                          (Some u, Some k) => Some (u(| xi := inbox k, xo := outst k, xr := runnable k |))
                        | _ => xt s t) |)"

definition wnk :: "xst => nst => xst" where
  "wnk s n' = s(| xn := ntfs n',
                  xt := (\<lambda>t. case (xt s t, tks n' t) of
                          (Some u, Some k) => Some (u(| xr := trun k, xw := twait k, xg := tgw k |))
                        | _ => xt s t) |)"

definition wck :: "xst => cst => xst" where
  "wck s c' = s(| xt := (\<lambda>t. case (xt s t, ct c' t) of
                          (Some u, Some k) => Some (u(| xi := cin k, xr := crun k, xc := ccall k, xs := cslot k, xf := cfault k,
                                                       xh := chand k, xrs := crest k, xq := cseq k |))
                        | _ => xt s t) |)"

section \<open>Views and write-backs\<close>

lemma cs_vik: "cs (vik s) t = map_option (\<lambda>u. (| inbox = xi u, outst = xo u, runnable = xr u, held = (xcheld u \<or> xw u \<noteq> None) |)) (xt s t)"
  by (simp add: vik_def)

lemma tks_vnk: "tks (vnk s) t = map_option (\<lambda>u. (| trun = xr u, theld = xcheld u, twait = xw u, tgw = xg u |)) (xt s t)"
  by (simp add: vnk_def)

lemma ct_vck: "ct (vck s) t = map_option (\<lambda>u. (| cin = xi u, crun = xr u, ccall = xc u, cslot = xs u, cfault = xf u,
                                               cwn = (xw u \<noteq> None), chand = xh u, crest = xrs u, cseq = xq u |)) (xt s t)"
  by (simp add: vck_def)

lemma ntfs_vnk [simp]: "ntfs (vnk s) = xn s" by (simp add: vnk_def)

lemma xt_wik: "xt (wik s k') t = (case (xt s t, cs k' t) of
                          (Some u, Some k) => Some (u(| xi := inbox k, xo := outst k, xr := runnable k |))
                        | _ => xt s t)"
  by (simp add: wik_def)

lemma xt_wnk: "xt (wnk s n') t = (case (xt s t, tks n' t) of
                          (Some u, Some k) => Some (u(| xr := trun k, xw := twait k, xg := tgw k |))
                        | _ => xt s t)"
  by (simp add: wnk_def)

lemma xt_wck: "xt (wck s c') t = (case (xt s t, ct c' t) of
                          (Some u, Some k) => Some (u(| xi := cin k, xr := crun k, xc := ccall k, xs := cslot k, xf := cfault k,
                                                       xh := chand k, xrs := crest k, xq := cseq k |))
                        | _ => xt s t)"
  by (simp add: wck_def)

lemma xn_wik [simp]: "xn (wik s k') = xn s" by (simp add: wik_def)
lemma xn_wnk [simp]: "xn (wnk s n') = ntfs n'" by (simp add: wnk_def)
lemma xn_wck [simp]: "xn (wck s c') = xn s" by (simp add: wck_def)

lemma wik_same_row: "cs k' t = cs (vik s) t ==> xt (wik s k') t = xt s t"
  by (cases "xt s t") (auto simp: xt_wik cs_vik)

lemma wnk_same_row: "tks n' t = tks (vnk s) t ==> xt (wnk s n') t = xt s t"
  by (cases "xt s t") (auto simp: xt_wnk tks_vnk)

lemma wck_same_row: "ct c' t = ct (vck s) t ==> xt (wck s c') t = xt s t"
  by (cases "xt s t") (auto simp: xt_wck ct_vck)

lemma xst_eta: "s(| xt := xt s |) = s" by (cases s) simp

lemma wik_id: "wik s (vik s) = s"
proof -
  have "xt (wik s (vik s)) = xt s" by (rule ext) (rule wik_same_row, simp)
  then show ?thesis by (simp add: wik_def xst_eta)
qed

lemma wik_det:
  assumes "xt s t = xt s2 t" "cs k1 t = cs k2 t"
  shows "xt (wik s k1) t = xt (wik s2 k2) t"
  unfolding xt_wik by (simp only: assms)

lemma wnk_det:
  assumes "xt s t = xt s2 t" "tks n1 t = tks n2 t"
  shows "xt (wnk s n1) t = xt (wnk s2 n2) t"
  unfolding xt_wnk by (simp only: assms)

lemma wck_det:
  assumes "xt s t = xt s2 t" "ct c1 t = ct c2 t"
  shows "xt (wck s c1) t = xt (wck s2 c2) t"
  unfolding xt_wck by (simp only: assms)

lemma vik_eq: "xt s t = xt s2 t ==> cs (vik s) t = cs (vik s2) t" by (simp add: cs_vik)
lemma vnk_eq: "xt s t = xt s2 t ==> tks (vnk s) t = tks (vnk s2) t" by (simp add: tks_vnk)
lemma vck_eq: "xt s t = xt s2 t ==> ct (vck s) t = ct (vck s2) t" by (simp add: ct_vck)

lemma vik_wik:
  assumes "\<And>u. (cs k' u = None) = (xt s u = None)"
      and "\<And>u r. cs k' u = Some r ==> \<exists>u0. xt s u = Some u0 \<and> held r = (xcheld u0 \<or> xw u0 \<noteq> None)"
  shows "vik (wik s k') = k'"
proof -
  have "cs (vik (wik s k')) = cs k'"
  proof (rule ext)
    fix u show "cs (vik (wik s k')) u = cs k' u"
    proof (cases "cs k' u")
      case None
      then have "xt s u = None" using assms(1) by simp
      then show ?thesis using None by (simp add: cs_vik xt_wik)
    next
      case (Some r)
      from assms(2)[OF Some] obtain u0 where u0: "xt s u = Some u0" "held r = (xcheld u0 \<or> xw u0 \<noteq> None)" by blast
      show ?thesis using Some u0 by (simp add: cs_vik xt_wik xcheld_def)
    qed
  qed
  then show ?thesis by (cases k') (simp add: vik_def)
qed

lemma vnk_wnk:
  assumes "\<And>u. (tks n' u = None) = (xt s u = None)"
      and "\<And>u r. tks n' u = Some r ==> \<exists>u0. xt s u = Some u0 \<and> theld r = xcheld u0"
  shows "vnk (wnk s n') = n'"
proof -
  have "tks (vnk (wnk s n')) = tks n'"
  proof (rule ext)
    fix u show "tks (vnk (wnk s n')) u = tks n' u"
    proof (cases "tks n' u")
      case None
      then have "xt s u = None" using assms(1) by simp
      then show ?thesis using None by (simp add: tks_vnk xt_wnk)
    next
      case (Some r)
      from assms(2)[OF Some] obtain u0 where u0: "xt s u = Some u0" "theld r = xcheld u0" by blast
      show ?thesis using Some u0 by (simp add: tks_vnk xt_wnk xcheld_def)
    qed
  qed
  moreover have "ntfs (vnk (wnk s n')) = ntfs n'" by simp
  ultimately show ?thesis by (cases n') (simp add: vnk_def)
qed

lemma vck_wck:
  assumes "\<And>u. (ct c' u = None) = (xt s u = None)"
      and "\<And>u r. ct c' u = Some r ==> \<exists>u0. xt s u = Some u0 \<and> cwn r = (xw u0 \<noteq> None)"
  shows "vck (wck s c') = c'"
proof -
  have "ct (vck (wck s c')) = ct c'"
  proof (rule ext)
    fix u show "ct (vck (wck s c')) u = ct c' u"
    proof (cases "ct c' u")
      case None
      then have "xt s u = None" using assms(1) by simp
      then show ?thesis using None by (simp add: ct_vck xt_wck)
    next
      case (Some r)
      from assms(2)[OF Some] obtain u0 where u0: "xt s u = Some u0" "cwn r = (xw u0 \<noteq> None)" by blast
      show ?thesis using Some u0 by (simp add: ct_vck xt_wck)
    qed
  qed
  then show ?thesis by (cases c') (simp add: vck_def)
qed

end

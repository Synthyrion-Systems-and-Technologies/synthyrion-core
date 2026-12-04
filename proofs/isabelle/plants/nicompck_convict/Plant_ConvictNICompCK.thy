(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for Synthyrion_NICompCK.  Two interferences that exist ONLY in the combined state (the components live in different states in Synthyrion_NICallK, Synthyrion_NIK, Synthyrion_NINtfnK, so no component theorem can show them).  Must build green.
   plant 1: a call whose combined step ALSO signals the notification bound to its target (a call that reaches into the notification objects): on a concrete combined state the call changes a notification
            object of a domain the caller cannot flow to (the notification's domain flows INTO the task's, not out of it): local respect is false for it;
   plant 2: a send whose wake reads a held flag that ignores the call state (it believes a caller blocked on its reply is not held): the send wakes the blocked caller, so the runnable flag written back
            by the inbox component breaks the call component's invariant (a call-held task is not runnable): the combined invariant is not kept.
   The real combined steps keep the policy and the invariant on the same states.  The sessions SYNTHYRION_Plant_NICompCKCallWakesNtfn_Attempt and SYNTHYRION_Plant_NICompCKSendWakesHeld_Attempt try to prove
   the real local respect / invariant preservation for the broken steps and must FAIL. *)
theory Plant_ConvictNICompCK
  imports SYNTHYRION_NICompCK.Synthyrion_NICompCK
begin

definition cdm :: "nat => nat" where "cdm u == 1"
definition cnd :: "nat => nat" where "cnd n == 5"
definition cflow :: "nat => nat => bool" where "cflow d e == (d = e \<or> (d = 5 \<and> e = 1))"
definition cep :: "nat => nat => bool" where "cep a t == (a = 1 \<and> t = 2)"
definition csig :: "nat => nat => bool" where "csig a n == False"
definition cwt :: "nat => nat => bool" where "cwt w n == False"
definition crs :: "nat => nat => bool" where "crs r t == False"

interpretation conc: xcomp_policy cdm cnd cflow cep csig cwt crs
  by unfold_locales (auto simp: cdm_def cnd_def cflow_def cep_def csig_def cwt_def crs_def)

definition xk0 :: xtk where
  "xk0 == (| xi = [], xo = 0, xr = True, xw = None, xg = GNone, xc = CIdle, xs = None, xf = False, xh = None, xrs = 0, xq = 0 |)"

(* state X: tasks 1 and 2 (same domain), each the fault handler of the other; notification 0 (domain 5) is bound to task 2 *)
definition sX :: xst where
  "sX == (| xt = (%u. if u = 1 then Some (xk0(| xh := Some 2 |)) else if u = 2 then Some (xk0(| xh := Some 1 |)) else None),
            xn = (%n. if n = 0 then Some (| nword = 0, nwaiters = [], nbound = Some 2 |) else None) |)"

(* a call whose combined step also signals the notification n *)
definition xcall_bad :: "xst => nat => nat => nat => bool => nat => xst" where
  "xcall_bad s c t m g n == (let s1 = wck s (snd (call_k (vck s) c t m g)) in wnk s1 (raise_k (vnk s1) n 1))"

lemma sX_inv: "conc.xinv sX"
  unfolding conc.xinv_def inbox_auth_def hndc_def conc.nin.ninv_def inv_n_def conc.nic.cinvc_def inv_c_def
  by (auto simp: sX_def xk0_def vik_def vnk_def vck_def cs_modk wg_def row_ok_def conc.nic.rauth_def conc.nic.auth_def
                 cdm_def cnd_def cflow_def dom_def split: if_splits)

(* plant 1: task 1 calls task 2; the notification object 0 (domain 5) changes although the caller's domain (1) cannot flow to 5 *)
lemma plant_call_wakes_ntfn_breaks_local_respect:
  "conc.xinv sX \<and> \<not> cflow (cdm 1) 5 \<and> \<not> conc.xeqv 5 sX (xcall_bad sX 1 2 7 False 0)"
proof -
  let ?s1 = "wck sX (snd (call_k (vck sX) 1 2 7 False))"
  have a1: "xn ?s1 = xn sX" by simp
  have n0: "ntfs (vnk ?s1) 0 = Some (| nword = 0, nwaiters = [], nbound = Some 2 |)" using a1 by (simp add: sX_def)
  have n1: "ntfs (raise_k (vnk ?s1) 0 1) 0 = Some (| nword = 1, nwaiters = [], nbound = Some 2 |)"
    using n0 by (simp add: raise_k_def wake_def ntfs_upd_n)
  have "xn (xcall_bad sX 1 2 7 False 0) 0 = Some (| nword = 1, nwaiters = [], nbound = Some 2 |)"
    using n1 by (simp add: xcall_bad_def Let_def)
  moreover have "xn sX 0 = Some (| nword = 0, nwaiters = [], nbound = Some 2 |)" by (simp add: sX_def)
  moreover have "cnd 0 = 5" by (simp add: cnd_def)
  ultimately have "\<not> conc.xeqv 5 sX (xcall_bad sX 1 2 7 False 0)" by (auto simp: conc.xeqv_def)
  then show ?thesis using sX_inv by (simp add: cdm_def cflow_def)
qed

lemma the_real_combined_call_keeps_the_notification:
  "xn (conc.xstep sX (XC (ACall 1 2 7 False))) = xn sX"
  by simp

(* state Y: task 2 is blocked on a call whose answerer is task 1 (same domain); task 1 is idle *)
definition xkw :: xtk where
  "xkw == (| xi = [], xo = 0, xr = False, xw = None, xg = GNone, xc = CWaiting,
             xs = Some (| srecv = 1, sgrant = False, sfault = False, srep = False, sseq = 1 |), xf = False, xh = Some 1, xrs = 0, xq = 1 |)"

definition sY :: xst where
  "sY == (| xt = (%u. if u = 1 then Some (xk0(| xh := Some 2 |)) else if u = 2 then Some xkw else None), xn = (%n. None) |)"

(* a view whose held flag ignores the call state *)
definition vik_bad :: "xst => kst" where
  "vik_bad s = (| cs = (\<lambda>t. map_option (\<lambda>u. (| inbox = xi u, outst = xo u, runnable = xr u, held = (xw u \<noteq> None) |)) (xt s t)) |)"

definition xsend_bad :: "xst => nact => xst" where
  "xsend_bad s a == wik s (conc.nik.nstep (vik_bad s) a)"

lemma sY_inv: "conc.xinv sY"
  unfolding conc.xinv_def inbox_auth_def hndc_def conc.nin.ninv_def inv_n_def conc.nic.cinvc_def inv_c_def
  by (auto simp: sY_def xk0_def xkw_def vik_def vnk_def vck_def cs_modk wg_def row_ok_def conc.nic.rauth_def conc.nic.auth_def
                 cdm_def cnd_def cflow_def dom_def split: if_splits)

(* plant 2: task 1 sends to task 2, which is blocked on its reply: the bad send wakes it, the invariant is lost *)
lemma plant_send_wakes_held_breaks_the_invariant:
  "conc.xinv sY \<and> \<not> conc.xinv (xsend_bad sY (ASend 1 2 5 0))"
proof -
  have "\<not> conc.xinv (xsend_bad sY (ASend 1 2 5 0))"
    unfolding conc.xinv_def conc.nic.cinvc_def inv_c_def
    by (simp add: xsend_bad_def sY_def xk0_def xkw_def vik_bad_def vck_def wik_def cep_def send_k_def cs_modk modk_def row_ok_def
                  INBOX_SLOTS_def INBOX_CAP_def incoming_def MAX_OUT_def)
  then show ?thesis using sY_inv by simp
qed

lemma the_real_send_keeps_the_caller_blocked:
  "xr (the (xt (conc.xstep sY (XI (ASend 1 2 5 0))) 2)) = False"
  by (simp add: sY_def xk0_def xkw_def vik_def wik_def cep_def send_k_def cs_modk modk_def xcheld_def
                INBOX_SLOTS_def INBOX_CAP_def incoming_def MAX_OUT_def)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for Synthyrion_NIScK.  Three broken donation steps, each PROVED on a concrete state of the invariant to break exactly what the real step keeps.  Must build green.
   plant 1 (sdon_b1): a donation to a server that ALREADY runs on a context (the real step refuses: a server that has a context keeps it): the server's own context is lost.  The real step is the identity
     (donation_needs_a_free_server).
   plant 2 (sret_b2): a return that does not check that the answering server still holds the context (a late answer from a server that has moved on takes the context from whoever runs on it now): the
     real step leaves the contexts alone (sret_pass).
   plant 3 (sdon_b3): a donation with NO queued call and no reply slot: the server of domain 1 takes the context of task 3 of domain 3, a domain it cannot flow to: local respect is false for it.  The real
     step is the identity.
   The sessions SYNTHYRION_Plant_NIScKFreeServer_Attempt, SYNTHYRION_Plant_NIScKSteal_Attempt and SYNTHYRION_Plant_NIScKNoCall_Attempt try to prove the real properties for the broken steps and must FAIL. *)
theory Plant_ConvictNIScK
  imports SYNTHYRION_NIScK.Synthyrion_NIScK
begin

(* tasks 1, 2 are domain 1; tasks 3, 4, 5, 6 are domain 3; 3 is blocked on a call to 4 (its reply slot names 4) and the Call is queued in 4's inbox *)
definition edm :: "nat => nat" where "edm u == (if u = 3 \<or> u = 4 \<or> u = 5 \<or> u = 6 then 3 else 1)"
definition eno :: "nat => nat" where "eno n == 5"
definition eflow :: "nat => nat => bool" where "eflow d e == (d = e)"
definition eep :: "nat => nat => bool" where "eep a t == ((a = 1 \<and> t = 2) \<or> (a = 3 \<and> t = 4))"
definition esig :: "nat => nat => bool" where "esig a n == False"
definition ewt :: "nat => nat => bool" where "ewt w n == False"
definition ers :: "nat => nat => bool" where "ers r t == False"
definition eld :: "nat => nat" where "eld l == 1"
definition ecd :: nat where "ecd == 1"
definition eib :: "nat => nat => bool" where "eib l n == False"
definition egr :: "nat => nat => bool" where "egr a t == False"
definition ecapok :: "nat => nat => bool" where "ecapok u ob == False"
definition eod :: "nat => nat" where "eod ob == 1"

interpretation conc: xcap_policy edm eno eflow eep esig ewt ers eld ecd eib egr ecapok eod
  by unfold_locales (auto simp: edm_def eno_def eflow_def eep_def esig_def ewt_def ers_def eld_def ecd_def eib_def egr_def ecapok_def eod_def)

definition ek0 :: xtk where
  "ek0 == (| xi = [], xo = 0, xr = True, xw = None, xg = GNone, xc = CIdle, xs = None, xf = False, xh = None, xrs = 0, xq = 0 |)"

definition sxE :: xst where
  "sxE == (| xt = (%u. if u = 1 then Some (ek0(| xh := Some 2 |)) else if u = 2 then Some (ek0(| xh := Some 1 |))
                      else if u = 3 then Some (ek0(| xr := False, xc := CWaiting, xh := Some 4, xq := 1,
                                                    xs := Some (| srecv = 4, sgrant = False, sfault = False, srep = False, sseq = 1 |) |))
                      else if u = 4 then Some (ek0(| xh := Some 3, xi := [DCall 3 7] |)) else None),
            xn = (%n. None) |)"

definition ixE :: ixst where
  "ixE == (| sx = sxE, qe = (%l. None), qb = (%l. None), qm = {}, qg = 0, qc = 0, ql = {} |)"

definition cxE :: cxst where
  "cxE == (| cs0 = ixE, ck = (%u p. None), cp = (%t. []), cn = (%t. 0) |)"

lemma cxE_inv: "conc.cinv cxE"
proof -
  have x: "conc.xinv2 sxE"
    unfolding conc.xinv2_def inbox_auth_def badge_auth_def conc.nin.ninv_def inv_n_def conc.bound_back_def conc.nic.cinvc_def inv_c_def
    by (auto simp: sxE_def ek0_def vik_def vnk_def vck_def cs_modk wg_def row_ok_def conc.nic.rauth_def conc.nic.auth_def
                   edm_def eno_def eflow_def eep_def dom_def xcheld_def split: if_splits)
  have q: "conc.qinv (vist ixE)"
    unfolding conc.qinv_def inv_i_def conc.bindok_def by (simp add: ixE_def vist_def)
  show ?thesis using x q
    by (simp add: conc.cinv_def conc.ixinv_def conc.tinv_def cxE_def ixE_def)
qed

(* the broken steps *)
definition sdon_b1 :: "sst => nat => nat => sst" where
  "sdon_b1 s server cl = (if dcall_in s server cl \<and> slot_to s cl server \<and> dn s cl = None \<and> cl \<noteq> server \<and> so s cl \<noteq> None
     then s(| so := (\<lambda>u. if u = cl then None else if u = server then so s cl else so s u),
              sh := (sh s)(the (so s cl) := Some server), dn := (dn s)(cl := so s cl) |)
     else s)"

definition sdon_b3 :: "sst => nat => nat => sst" where
  "sdon_b3 s server cl = (if dn s cl = None \<and> so s server = None \<and> cl \<noteq> server \<and> so s cl \<noteq> None
     then s(| so := (\<lambda>u. if u = cl then None else if u = server then so s cl else so s u),
              sh := (sh s)(the (so s cl) := Some server), dn := (dn s)(cl := so s cl) |)
     else s)"

definition sret_b2 :: "sst => nat => nat => sst" where
  "sret_b2 s w cl = (case dn s cl of
      None => s
    | Some sid =>
        if slot_to s cl w then
          (let tg = rtgt (so s) (sh s sid) cl sid (rowx s cl \<noteq> None) (rowx s sid \<noteq> None)
           in s(| so := rtso (so s) (sh s sid) tg sid, sh := (sh s)(sid := tg), dn := (dn s)(cl := None) |))
        else s)"

(* state P: tasks 3 and 4 each run on their own context (contexts are named by their owner); nothing is donated *)
definition sP :: sst where
  "sP == (| sc0 = cxE, so = (%t. if t = 3 then Some 3 else if t = 4 then Some 4 else None),
            sh = (%s. if s = 3 then Some 3 else if s = 4 then Some 4 else None), dn = (%t. None) |)"

(* state Q: task 3 serves a client on the context of owner 5 and has donated it to task 4 (slot to 4); the context has since moved on: it is held by task 6 *)
definition sQ :: sst where
  "sQ == (| sc0 = cxE, so = (%t. if t = 6 then Some 5 else None),
            sh = (%s. if s = 5 then Some 6 else None), dn = (%t. if t = 3 then Some 5 else None) |)"

lemma sP_inv: "conc.sinv sP"
  using cxE_inv by (auto simp: conc.sinv_def sP_def conc.auth_refl split: if_splits)

lemma sQ_inv: "conc.sinv sQ"
  using cxE_inv by (auto simp: conc.sinv_def sQ_def conc.nic.auth_def edm_def eflow_def split: if_splits)

lemma rowx_P: "rowx sP u = xt sxE u" and rowx_Q: "rowx sQ u = xt sxE u"
  by (simp_all add: rowx_def sP_def sQ_def cxE_def ixE_def)

lemma sP_so: "so sP t = (if t = 3 then Some 3 else if t = 4 then Some 4 else None)" by (simp add: sP_def)
lemma sP_sh: "sh sP s = (if s = 3 then Some 3 else if s = 4 then Some 4 else None)" by (simp add: sP_def)
lemma sP_dn: "dn sP t = None" by (simp add: sP_def)
lemma sQ_so: "so sQ t = (if t = 6 then Some 5 else None)" by (simp add: sQ_def)
lemma sQ_sh: "sh sQ s = (if s = 5 then Some 6 else None)" by (simp add: sQ_def)
lemma sQ_dn: "dn sQ t = (if t = 3 then Some 5 else None)" by (simp add: sQ_def)

lemma slot_P: "slot_to sP 3 4" by (simp add: slot_to_def rowx_P sxE_def ek0_def)
lemma dcall_P: "dcall_in sP 4 3" by (simp add: dcall_in_def rowx_P sxE_def ek0_def)
lemma slot_Q: "slot_to sQ 3 4" by (simp add: slot_to_def rowx_Q sxE_def ek0_def)

(* plant 1: a donation to a server that already runs on a context drops that context; the real step refuses *)
lemma plant_free_server_breaks_the_refusal:
  "conc.sinv sP \<and> so sP 4 \<noteq> None \<and> so (sdon_b1 sP 4 3) 4 \<noteq> so sP 4 \<and> sdon sP 4 3 = sP"
proof -
  have a: "so (sdon_b1 sP 4 3) 4 = Some 3"
    by (simp add: sdon_b1_def slot_P dcall_P sP_so sP_sh sP_dn)
  have b: "sdon sP 4 3 = sP" by (rule conc.donation_needs_a_free_server) (simp add: sP_def)
  show ?thesis using sP_inv a b by (simp add: sP_so)
qed

(* plant 2: the return that does not check the holder takes the context from task 6, which holds it now; the real return leaves it *)
lemma plant_steal_breaks_return:
  "conc.sinv sQ \<and> so sQ 6 = Some 5 \<and> so (sret_b2 sQ 4 3) 6 \<noteq> so sQ 6 \<and> so (sret sQ 4 3) = so sQ"
proof -
  have a: "so (sret_b2 sQ 4 3) 6 = None"
    by (simp add: sret_b2_def slot_Q sQ_so sQ_sh sQ_dn rtso_def rtgt_def rowx_Q sxE_def ek0_def Let_def)
  have c: "\<not> ((5::nat) = 3 \<or> sh sQ 5 = Some 4)" by (simp add: sQ_def)
  have b: "so (sret sQ 4 3) = so sQ"
    by (rule sret_pass(2)[OF _ slot_Q c]) (simp add: sQ_def)
  show ?thesis using sQ_inv a b by (simp add: sQ_def)
qed

(* plant 3: a donation with no queued call takes the context of a task of a domain the server cannot flow to *)
lemma plant_no_call_breaks_local_respect:
  "conc.sinv sP \<and> \<not> eflow (edm 2) (edm 3) \<and> \<not> conc.zeqv (edm 3) sP (sdon_b3 sP 2 3)"
proof -
  have ne: "so (sdon_b3 sP 2 3) 3 \<noteq> so sP 3" by (simp add: sdon_b3_def sP_def)
  have "\<not> conc.zeqv (edm 3) sP (sdon_b3 sP 2 3)"
  proof
    assume "conc.zeqv (edm 3) sP (sdon_b3 sP 2 3)"
    then have "so sP 3 = so (sdon_b3 sP 2 3) 3" using conc.zeqv_at(2)[of 3 sP "sdon_b3 sP 2 3"] by simp
    with ne show False by simp
  qed
  then show ?thesis using sP_inv by (simp add: edm_def eflow_def)
qed

lemma the_real_donation_without_a_call_changes_nothing: "sdon sP 2 3 = sP"
  by (rule sdon_noop) (simp add: sdon_ok_def dcall_in_def rowx_def sP_def cxE_def ixE_def sxE_def ek0_def)

end

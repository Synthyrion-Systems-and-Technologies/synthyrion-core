(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for Synthyrion_NICapXK.  Three broken capability transfers, each PROVED on a concrete state of the invariant to break exactly what the real step keeps.  Must build green.
   plant 1 (tsend_b1): a transfer WITHOUT the GRANT right: task 1 (domain 1) queues a capability at task 2 (domain 2) although no GRANT endpoint exists; the pending queue of domain 2, which domain 1 cannot flow
     to, changes: local respect is false for it.  The real send is the identity (tsend_needs_grant).
   plant 2 (trecv_b2): a receive that INSTALLS INTO A SLOT THE RECEIVER DID NOT OFFER (an occupied slot is overwritten instead of the capability being dropped): the receiver's slot 0 holds a capability with
     rights {2}; the plant replaces it by the one carried (rights {1}).  The real receive leaves it (trecv_never_overwrites).
   plant 3 (tsend_move): a transfer that MOVES the capability (the sender's slot is cleared) where the kernel COPIES (install_xfer derives a child; the sender keeps its capability).  The real send leaves the
     sender's slots alone (tsend_keeps_the_sender_capability).
   The sessions SYNTHYRION_Plant_NICapXKNoGrant_Attempt, SYNTHYRION_Plant_NICapXKOverwrite_Attempt and SYNTHYRION_Plant_NICapXKMove_Attempt try to prove the real properties for the broken steps and must FAIL. *)
theory Plant_ConvictNICapXK
  imports SYNTHYRION_NICapXK.Synthyrion_NICapXK
begin

(* the policy: domain 0 flows to everyone; tasks 1 and 3 are domain 1, task 2 is domain 2; the only GRANT endpoint is 1 -> 3; tasks 1 and 3 may hold capabilities on object 7 *)
definition edm :: "nat => nat" where "edm u == (if u = 2 then 2 else 1)"
definition eno :: "nat => nat" where "eno n == 1"
definition eflow :: "nat => nat => bool" where "eflow d e == (d = e \<or> d = 0)"
definition eep :: "nat => nat => bool" where "eep a t == (a = 1 \<and> t = 3)"
definition esig :: "nat => nat => bool" where "esig a n == False"
definition ewt :: "nat => nat => bool" where "ewt w n == False"
definition ers :: "nat => nat => bool" where "ers r t == False"
definition eld :: "nat => nat" where "eld l == 1"
definition ecd :: nat where "ecd == 0"
definition eib :: "nat => nat => bool" where "eib l n == False"
definition egr :: "nat => nat => bool" where "egr a t == (a = 1 \<and> t = 3)"
definition ecapok :: "nat => nat => bool" where "ecapok u ob == (u \<noteq> 2 \<and> ob = 7)"
definition eod :: "nat => nat" where "eod ob == 1"

interpretation conc: xcap_policy edm eno eflow eep esig ewt ers eld ecd eib egr ecapok eod
  by unfold_locales (auto simp: edm_def eno_def eflow_def eep_def esig_def ewt_def ers_def eld_def ecd_def eib_def egr_def ecapok_def eod_def)

(* the broken steps *)
definition tsend_b1 :: "cxst => nat => nat => nat list => cxst" where
  "tsend_b1 s a t ps = (case mkents (ck s a) a ps of
      None => s
    | Some es => if ps \<noteq> [] \<and> length ps \<le> MAXXFER \<and> length (cp s t) < TQ then s(| cp := (cp s)(t := cp s t @ [es]) |) else s)"

fun inst_b :: "(nat => nat => kcap option) => nat => nat => tent list => (nat => kcap option) => nat => (nat => kcap option) * nat" where
  "inst_b K t i [] sl c = (sl, c)"
| "inst_b K t i (e # es) sl c =
     (if (\<exists>kc. (K(t := sl)) (tfrom e) (tslot e) = Some kc \<and> kid kc = tnid e)
      then inst_b K t (Suc i) es (sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))) (Suc c)
      else inst_b K t (Suc i) es sl c)"

definition trecv_b2 :: "cxst => nat => nat => cxst" where
  "trecv_b2 s t first = (case cp s t of
      [] => s
    | es # rest => s(| ck := (ck s)(t := fst (inst_b (ck s) t first es (ck s t) (cn s t))), cp := (cp s)(t := rest),
                       cn := (cn s)(t := snd (inst_b (ck s) t first es (ck s t) (cn s t))) |))"

definition tsend_move :: "(nat => nat => bool) => cxst => nat => nat => nat list => cxst" where
  "tsend_move g s a t ps = (case mkents (ck s a) a ps of
      None => s
    | Some es => if g a t \<and> ps \<noteq> [] \<and> length ps \<le> MAXXFER \<and> length (cp s t) < TQ
                 then s(| cp := (cp s)(t := cp s t @ [es]), ck := (ck s)(a := (\<lambda>p. if p \<in> set ps then None else ck s a p)) |) else s)"

definition cap1 :: kcap where "cap1 == (| kid = (1, 0), kobj = 7, krt = {1} |)"
definition cap3 :: kcap where "cap3 == (| kid = (3, 0), kobj = 7, krt = {2} |)"
definition ent1 :: tent where "ent1 == (| tfrom = 1, tslot = 0, tnid = (1, 0), tobj = 7, trt = {1} |)"

definition ix0 :: ixst where
  "ix0 == (| sx = (| xt = (%u. None), xn = (%n. None) |), qe = (%l. None), qb = (%l. None), qm = {}, qg = 0, qc = 0, ql = {} |)"

(* state C: task 1 holds capability cap1 (object 7) in slot 0; nothing is queued *)
definition sC :: cxst where
  "sC == (| cs0 = ix0, ck = (%u p. if u = 1 \<and> p = 0 then Some cap1 else None), cp = (%t. []), cn = (%t. 0) |)"

(* state D: tasks 1 and 3 as in C, and task 3 also holds cap3 (rights {2}) in its slot 0 and has one pending transfer from task 1 *)
definition sD :: cxst where
  "sD == (| cs0 = ix0, ck = (%u p. if u = 1 \<and> p = 0 then Some cap1 else if u = 3 \<and> p = 0 then Some cap3 else None),
            cp = (%t. if t = 3 then [[ent1]] else []), cn = (%t. 0) |)"

lemma ix0_inv: "conc.ixinv ix0"
  unfolding conc.ixinv_def conc.xinv2_def inbox_auth_def badge_auth_def conc.nin.ninv_def inv_n_def conc.bound_back_def conc.nic.cinvc_def inv_c_def
            conc.qinv_def inv_i_def conc.bindok_def
  by (auto simp: ix0_def vik_def vnk_def vck_def vist_def wg_def cs_modk dom_def)

lemma sC_inv: "conc.cinv sC"
  unfolding conc.cinv_def conc.tinv_def
  using ix0_inv by (auto simp: sC_def cap1_def ecapok_def)

lemma sD_inv: "conc.cinv sD"
  unfolding conc.cinv_def conc.tinv_def
  using ix0_inv by (auto simp: sD_def cap1_def cap3_def ent1_def ecapok_def egr_def split: if_splits)

(* plant 1: a transfer without GRANT queues at a domain the sender cannot flow to; the real send does nothing *)
lemma plant_no_grant_breaks_local_respect:
  "conc.cinv sC \<and> \<not> eflow (edm 1) (edm 2) \<and> \<not> conc.ceqv (edm 2) sC (tsend_b1 sC 1 2 [0])"
proof -
  have ne: "cp (tsend_b1 sC 1 2 [0]) 2 \<noteq> cp sC 2"
    by (simp add: tsend_b1_def sC_def cap1_def MAXXFER_def TQ_def)
  have "\<not> conc.ceqv (edm 2) sC (tsend_b1 sC 1 2 [0])"
  proof
    assume "conc.ceqv (edm 2) sC (tsend_b1 sC 1 2 [0])"
    then have "cp sC 2 = cp (tsend_b1 sC 1 2 [0]) 2" by (simp add: conc.ceqv_def conc.cv_def)
    with ne show False by simp
  qed
  then show ?thesis using sC_inv by (simp add: edm_def eflow_def)
qed

lemma the_real_send_without_grant_changes_nothing: "conc.tstep sC (TSend 1 2 [0]) = sC"
  by (rule conc.tsend_needs_grant) (simp add: egr_def)

(* plant 2: the receive that installs into an occupied slot overwrites it; the real receive keeps it *)
lemma plant_overwrite_breaks_never_overwrites:
  "conc.cinv sD \<and> ck sD 3 0 = Some cap3 \<and> ck (trecv_b2 sD 3 0) 3 0 \<noteq> Some cap3 \<and> ck (conc.tstep sD (TRecv 3 0)) 3 0 = Some cap3"
proof -
  have a: "ck (trecv_b2 sD 3 0) 3 0 \<noteq> Some cap3"
    by (simp add: trecv_b2_def sD_def cap1_def cap3_def ent1_def)
  have b: "ck (conc.tstep sD (TRecv 3 0)) 3 0 = Some cap3"
    by (rule conc.trecv_never_overwrites) (simp add: sD_def)
  show ?thesis using sD_inv a b by (simp add: sD_def)
qed

(* plant 3: the send that moves the capability clears the sender's slot; the real send copies *)
lemma plant_move_breaks_copy_semantics:
  "conc.cinv sC \<and> ck (tsend_move egr sC 1 3 [0]) \<noteq> ck sC \<and> ck (conc.tstep sC (TSend 1 3 [0])) = ck sC"
proof -
  have a: "ck (tsend_move egr sC 1 3 [0]) 1 0 = None"
    by (simp add: tsend_move_def sC_def cap1_def egr_def MAXXFER_def TQ_def)
  have b: "ck (conc.tstep sC (TSend 1 3 [0])) = ck sC" by (rule conc.tsend_keeps_the_sender_capability)
  have "ck (tsend_move egr sC 1 3 [0]) \<noteq> ck sC" using a by (auto simp: sC_def cap1_def)
  then show ?thesis using sC_inv b by blast
qed

end

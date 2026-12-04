(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for Synthyrion_NIIrqK.  Three broken IRQ steps, each PROVED on a concrete combined state of the invariant to break exactly what the real step keeps.  Must build green.
   plant 1 (qfire_b1): a delivery that ALSO wakes a task bound to a DIFFERENT notification (the one numbered one higher): the delivery of line 5 (domain 1) wakes task 9 of domain 2, a domain the line cannot
     flow to: local respect is false for it.  This interference needs the notification objects, the bound-task field and the task rows together, so it exists only in the combined state.
   plant 2 (qrevoke_b): a revoke that leaves the binding live: the line entry and the mask go but the binding stays, so the invariant (every binding has a handler entry) breaks and a REVOKED line still delivers.
   plant 3 (qset_b): a bind with no authority check (no capability pair, so no two-way flow): the line of domain 1 is bound to a notification of domain 2 and the two-way binding invariant breaks.
   The real steps keep the invariant and leave domain 2 alone on the same states.  The sessions SYNTHYRION_Plant_NIIrqKWakesOther_Attempt, SYNTHYRION_Plant_NIIrqKRevokeBind_Attempt and
   SYNTHYRION_Plant_NIIrqKBindNoGuard_Attempt try to prove the real properties for the broken steps and must FAIL. *)
theory Plant_ConvictNIIrqK
  imports SYNTHYRION_NIIrqK.Synthyrion_NIIrqK
begin

(* the policy: domain 0 is the IRQ control domain (it flows to everyone), domain 1 holds lines 5 and 6 and notification 7, domain 2 holds notification 8 and task 9; the only authorised binding is to notification 7 *)
definition edm :: "nat => nat" where "edm u == (if u = 9 then 2 else 1)"
definition eno :: "nat => nat" where "eno n == (if n = 8 then 2 else 1)"
definition eflow :: "nat => nat => bool" where "eflow d e == (d = e \<or> d = 0)"
definition eep :: "nat => nat => bool" where "eep a t == False"
definition esig :: "nat => nat => bool" where "esig a n == False"
definition ewt :: "nat => nat => bool" where "ewt w n == False"
definition ers :: "nat => nat => bool" where "ers r t == False"
definition eld :: "nat => nat" where "eld l == 1"
definition ecd :: nat where "ecd == 0"
definition eib :: "nat => nat => bool" where "eib l n == (n = 7)"

interpretation conc: xirq_policy edm eno eflow eep esig ewt ers eld ecd eib
  by unfold_locales (auto simp: edm_def eno_def eflow_def eep_def esig_def ewt_def ers_def eld_def ecd_def eib_def)

(* the broken steps *)
definition qfire_b1 :: "ist => nat => ist" where
  "qfire_b1 i l = (case bnd i l of
       None => snd (fired_k i l)
     | Some (n, b) => if l \<in> msk i \<or> ntfs (ns i) n = None then snd (fired_k i l)
                      else (snd (fired_k i l))(| ns := raise_k (ns (snd (fired_k i l))) (Suc n) b |))"

definition qrevoke_b :: "ist => nat => ist" where
  "qrevoke_b i l = i(| ent := (ent i)(l := None), msk := msk i - {l} |)"

definition qset_b :: "ist => nat => nat => nat => nat => ist" where
  "qset_b i l g n b = snd (set_k i True l g True n b)"

definition ek0 :: xtk where
  "ek0 == (| xi = [], xo = 0, xr = False, xw = None, xg = GNone, xc = CIdle, xs = None, xf = False, xh = None, xrs = 0, xq = 0 |)"

(* state A: line 5 (domain 1) is issued (generation 1) and bound to notification 7 (domain 1); line 6 is issued (generation 2) and unbound; notification 8 (domain 2) is bound to task 9 (domain 2), a task that is not runnable *)
definition sxA :: xst where
  "sxA == (| xt = (%u. if u = 9 then Some ek0 else None),
            xn = (%n. if n = 7 then Some (| nword = 0, nwaiters = [], nbound = None |)
                      else if n = 8 then Some (| nword = 0, nwaiters = [], nbound = Some 9 |) else None) |)"

definition sA :: ixst where
  "sA == (| sx = sxA, qe = (%l. if l = 5 then Some 1 else if l = 6 then Some 2 else None),
            qb = (%l. if l = 5 then Some (7, 1) else None), qm = {}, qg = 2, qc = 0, ql = {} |)"

lemma sA_inv: "conc.ixinv sA"
proof -
  have x: "conc.xinv2 sxA"
    unfolding conc.xinv2_def inbox_auth_def badge_auth_def conc.nin.ninv_def inv_n_def conc.bound_back_def conc.nic.cinvc_def inv_c_def
    by (auto simp: sxA_def ek0_def vik_def vnk_def vck_def cs_modk wg_def row_ok_def conc.nic.rauth_def conc.nic.auth_def
                   edm_def eno_def eflow_def eep_def dom_def xcheld_def split: if_splits)
  have q: "conc.qinv (vist sA)"
    unfolding conc.qinv_def inv_i_def conc.bindok_def
    by (auto simp: sA_def vist_def eld_def eno_def eflow_def split: if_splits)
  show ?thesis using x q by (simp add: conc.ixinv_def sA_def)
qed

(* the real delivery on state A delivers (the example is live) and leaves domain 2 alone *)
lemma real_delivery_delivers: "fst (fired_k (vist sA) 5) = DDelivered \<and> 5 \<in> msk (snd (fired_k (vist sA) 5))"
  by (simp add: fired_k_def vist_def sA_def sxA_def vnk_def)

lemma the_real_delivery_leaves_domain_2: "conc.ixeqv 2 sA (conc.istepx sA (IQ (QFire 5)))"
  by (rule conc.ix_local_respect[OF sA_inv]) (simp add: eld_def eflow_def)

(* plant 1: the delivery that also wakes the task bound to another notification changes domain 2's row of task 9 *)
lemma plant_wakes_other_breaks_local_respect:
  "conc.ixinv sA \<and> \<not> eflow (eld 5) 2 \<and> \<not> conc.ixeqv 2 sA (wist sA (qfire_b1 (vist sA) 5))"
proof -
  have ne: "xt (sx (wist sA (qfire_b1 (vist sA) 5))) 9 \<noteq> xt (sx sA) 9"
    by (simp add: wist_def vist_def wnk_def qfire_b1_def fired_k_def raise_k_def wake_def upd_t_def upd_n_def is_held_def
                  sA_def sxA_def vnk_def ek0_def handoff_def xcheld_def)
  have "\<not> conc.ixeqv 2 sA (wist sA (qfire_b1 (vist sA) 5))"
  proof
    assume "conc.ixeqv 2 sA (wist sA (qfire_b1 (vist sA) 5))"
    then have "xt (sx sA) 9 = xt (sx (wist sA (qfire_b1 (vist sA) 5))) 9" by (simp add: conc.ixeqv_def conc.xeqv_def edm_def)
    with ne show False by simp
  qed
  then show ?thesis using sA_inv by (simp add: eld_def eflow_def)
qed

(* plant 2: the revoke that leaves the binding live breaks the invariant; the revoked line still delivers *)
lemma plant_revoke_keeps_binding_breaks_invariant:
  "conc.ixinv sA \<and> \<not> conc.qinv (qrevoke_b (vist sA) 5)"
proof -
  have "\<not> conc.qinv (qrevoke_b (vist sA) 5)"
    by (simp add: conc.qinv_def inv_i_def qrevoke_b_def vist_def sA_def)
  then show ?thesis using sA_inv by blast
qed

lemma the_revoked_line_still_delivers:
  "fst (fired_k (qrevoke_b (vist sA) 5) 5) = DDelivered \<and> ent (qrevoke_b (vist sA) 5) 5 = None"
  by (simp add: fired_k_def qrevoke_b_def vist_def sA_def sxA_def vnk_def)

lemma the_real_revoke_keeps_the_invariant: "conc.qinv (conc.qstep (vist sA) (QRevoke 5))"
  by (rule conc.qstep_qinv[OF conc.ixinvD2[OF sA_inv]])

(* plant 3: the bind with no authority check binds line 6 (domain 1) to notification 8 (domain 2): the two-way binding invariant breaks *)
lemma plant_bind_no_guard_breaks_two_way_binding:
  "conc.ixinv sA \<and> \<not> eflow (eld 6) (eno 8) \<and> \<not> conc.qinv (qset_b (vist sA) 6 2 8 1)"
proof -
  have ne: "\<not> eflow (eld 6) (eno 8)" by (simp add: eld_def eno_def eflow_def)
  have bd: "bnd (qset_b (vist sA) 6 2 8 1) 6 = Some (8, 1)"
    by (simp add: qset_b_def set_k_def hline_def vist_def sA_def sxA_def vnk_def)
  have "\<not> conc.qinv (qset_b (vist sA) 6 2 8 1)"
  proof
    assume "conc.qinv (qset_b (vist sA) 6 2 8 1)"
    then have "eflow (eld 6) (eno 8)" using conc.bindokD[OF conc.qinvD2 bd] by blast
    with ne show False by contradiction
  qed
  then show ?thesis using sA_inv ne by blast
qed

lemma the_real_bind_refuses_the_unauthorised_pair: "conc.qstep (vist sA) (QSet 6 2 8 1) = vist sA"
  by (simp add: eib_def)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for Synthyrion_NIExitCK.  Each broken exit is PROVED, on a concrete combined state of the invariant, to change the rows of a domain the dying task cannot flow to (local respect is false for it).  Must build green.
   plant 1: an exit that aborts EVERY blocked caller (not only those whose callee is the dying task): the kill of a task in domain 1 wakes a caller of domain 3 with the Aborted result;
   plant 2: an exit that withdraws EVERY queued Call from every inbox (not only the dying task's calls): the kill of a task in domain 1 removes a pending call of domain 3 from a domain-3 inbox.
   The real exit leaves both rows alone on the same state.  The sessions SYNTHYRION_Plant_NIExitCKAbortAll_Attempt and SYNTHYRION_Plant_NIExitCKWithdrawAll_Attempt try to prove the real local respect for the broken
   exits and must FAIL. *)
theory Plant_ConvictNIExitCK
  imports SYNTHYRION_NIExitCK.Synthyrion_NIExitCK
begin

definition edm :: "nat => nat" where "edm u == (if u = 3 \<or> u = 4 then 3 else 1)"
definition eno :: "nat => nat" where "eno n == 5"
definition eflow :: "nat => nat => bool" where "eflow d e == (d = e)"
definition eep :: "nat => nat => bool" where "eep a t == ((a = 1 \<and> t = 2) \<or> (a = 3 \<and> t = 4))"
definition esig :: "nat => nat => bool" where "esig a n == False"
definition ewt :: "nat => nat => bool" where "ewt w n == False"
definition ers :: "nat => nat => bool" where "ers r t == False"

interpretation conc: xcomp_policy edm eno eflow eep esig ewt ers
  by unfold_locales (auto simp: edm_def eno_def eflow_def eep_def esig_def ewt_def ers_def)

(* the broken exits *)
definition abort_row_bad :: "nat => xtk => xtk" where
  "abort_row_bad x k = (case xs k of
      Some sl => (if \<not> sfault sl then k(| xs := None, xc := CDone ABORTED, xr := (if xf k \<or> xw k \<noteq> None then xr k else True) |) else k)
    | None => k)"

definition retire_row_b1 :: "nat => xtk => nat => xtk => xtk" where
  "retire_row_b1 x kx u k ==
     (let k1 = bounce_row u (undelivered (xi kx)) k;
          k2 = k1(| xi := filter (\<lambda>d. \<not> (\<exists>m. d = DCall x m)) (xi k1) |);
          k3 = abort_row_bad x k2
      in k3(| xh := (if xh k3 = Some x then None else xh k3) |))"

definition retire_row_b2 :: "nat => xtk => nat => xtk => xtk" where
  "retire_row_b2 x kx u k ==
     (let k1 = bounce_row u (undelivered (xi kx)) k;
          k2 = k1(| xi := filter (\<lambda>d. \<not> (\<exists>f m. d = DCall f m)) (xi k1) |);
          k3 = abort_row x k2
      in k3(| xh := (if xh k3 = Some x then None else xh k3) |))"

definition xretire_b1 :: "xst => nat => xst" where
  "xretire_b1 s x = (case xt s x of None => s
      | Some kx => s(| xt := (\<lambda>u. if u = x then None else map_option (retire_row_b1 x kx u) (xt s u)),
                      xn := (\<lambda>n. map_option (unlink_unbind x) (xn s n)) |))"

definition xretire_b2 :: "xst => nat => xst" where
  "xretire_b2 s x = (case xt s x of None => s
      | Some kx => s(| xt := (\<lambda>u. if u = x then None else map_option (retire_row_b2 x kx u) (xt s u)),
                      xn := (\<lambda>n. map_option (unlink_unbind x) (xn s n)) |))"

definition ek0 :: xtk where
  "ek0 == (| xi = [], xo = 0, xr = True, xw = None, xg = GNone, xc = CIdle, xs = None, xf = False, xh = None, xrs = 0, xq = 0 |)"

(* state E: tasks 1, 2 are domain 1 (each the other's fault handler); tasks 3, 4 are domain 3: task 3 is BLOCKED on a call to task 4 (its reply slot names 4), and the Call is queued in task 4's inbox *)
definition sE :: xst where
  "sE == (| xt = (%u. if u = 1 then Some (ek0(| xh := Some 2 |)) else if u = 2 then Some (ek0(| xh := Some 1 |))
                      else if u = 3 then Some (ek0(| xr := False, xc := CWaiting, xh := Some 4, xq := 1,
                                                    xs := Some (| srecv = 4, sgrant = False, sfault = False, srep = False, sseq = 1 |) |))
                      else if u = 4 then Some (ek0(| xh := Some 3, xi := [DCall 3 7] |)) else None),
            xn = (%n. None) |)"

lemma sE_inv: "conc.xinv2 sE"
  unfolding conc.xinv2_def inbox_auth_def badge_auth_def conc.nin.ninv_def inv_n_def conc.bound_back_def conc.nic.cinvc_def inv_c_def
  by (auto simp: sE_def ek0_def vik_def vnk_def vck_def cs_modk wg_def row_ok_def conc.nic.rauth_def conc.nic.auth_def
                 edm_def eno_def eflow_def dom_def split: if_splits)

lemma plant_abort_all_breaks_local_respect:
  "conc.xinv2 sE \<and> \<not> eflow (edm 1) 3 \<and> \<not> conc.xeqv 3 sE (xretire_b1 sE 1)"
proof -
  have d3: "edm 3 = 3" by (simp add: edm_def)
  have ne: "xt (xretire_b1 sE 1) 3 \<noteq> xt sE 3"
    by (simp add: xretire_b1_def retire_row_b1_def abort_row_bad_def sE_def ek0_def)
  have "\<not> conc.xeqv 3 sE (xretire_b1 sE 1)"
  proof
    assume "conc.xeqv 3 sE (xretire_b1 sE 1)"
    then have "xt sE 3 = xt (xretire_b1 sE 1) 3" using d3 by (simp add: conc.xeqv_def)
    with ne show False by simp
  qed
  then show ?thesis using sE_inv by (simp add: edm_def eflow_def)
qed

lemma the_real_exit_leaves_the_blocked_caller: "xt (xretire sE 1) 3 = xt sE 3"
  by (simp add: xretire_def retire_row_def abort_row_def sE_def ek0_def)

lemma plant_withdraw_all_breaks_local_respect:
  "conc.xinv2 sE \<and> \<not> eflow (edm 1) 3 \<and> \<not> conc.xeqv 3 sE (xretire_b2 sE 1)"
proof -
  have d4: "edm 4 = 3" by (simp add: edm_def)
  have ne: "xt (xretire_b2 sE 1) 4 \<noteq> xt sE 4"
    by (simp add: xretire_b2_def retire_row_b2_def abort_row_def sE_def ek0_def)
  have "\<not> conc.xeqv 3 sE (xretire_b2 sE 1)"
  proof
    assume "conc.xeqv 3 sE (xretire_b2 sE 1)"
    then have "xt sE 4 = xt (xretire_b2 sE 1) 4" using d4 by (simp add: conc.xeqv_def)
    with ne show False by simp
  qed
  then show ?thesis using sE_inv by (simp add: edm_def eflow_def)
qed

lemma the_real_exit_leaves_the_queued_call: "xt (xretire sE 1) 4 = xt sE 4"
  by (simp add: xretire_def retire_row_def abort_row_def sE_def ek0_def)

end

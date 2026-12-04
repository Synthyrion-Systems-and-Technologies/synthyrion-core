(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the notification non-interference theory (Synthyrion_NINtfnK).  Must build green.  The two Attempt sessions try
   to prove the local-respect half of non-interference for the broken variants and must FAIL.
   plant 1: a signal that, besides the normal effect, wakes a BYSTANDER task of another domain.
   plant 2: a wait that, besides the normal effect, clears the pending word of a notification of ANOTHER domain.
   Both respect the capability checks (the actor holds the authority it uses); what they break is the footprint. *)
theory Plant_ConvictNINtfnK
  imports SYNTHYRION_InboxK.Synthyrion_NINtfnK
begin

unbundle bit_operations_syntax

interpretation p1: nin_policy "\<lambda>u::nat. u" "\<lambda>n::nat. n" "(=)" "\<lambda>a n. a = 0 \<and> n = 0" "\<lambda>w n. w = 0 \<and> n = 0"
  by unfold_locales simp_all

definition bad_nnstep_signal :: "nst => nnact => nst" where
  "bad_nnstep_signal s act =
     (case act of NSig a n b => (if a = 0 \<and> n = 0 then wake (snd (signal_k s a n b True)) 1 else s)
                | NWait w n => p1.nnstep s act)"

definition bad_nnstep_wait :: "nst => nnact => nst" where
  "bad_nnstep_wait s act =
     (case act of NWait w n => (if w = 0 \<and> n = 0 then upd_n (snd (wait_k s w n True)) 1 (\<lambda>x. x(| nword := 0 |)) else s)
                | NSig a n b => p1.nnstep s act)"

definition nz0 :: nst where
  "nz0 = (| ntfs = (\<lambda>n. if n = 0 then Some (| nword = 0, nwaiters = [], nbound = None |)
                        else if n = 1 then Some (| nword = 5, nwaiters = [], nbound = None |) else None),
            tks = (\<lambda>t. if t < 2 then Some (| trun = False, theld = False, twait = None, tgw = GNone |) else None) |)"

lemma nz0_ntfs: "ntfs nz0 n = (if n = 0 then Some (| nword = 0, nwaiters = [], nbound = None |)
                        else if n = 1 then Some (| nword = 5, nwaiters = [], nbound = None |) else None)"
  by (simp add: nz0_def)

lemma nz0_tks: "tks nz0 t = (if t < 2 then Some (| trun = False, theld = False, twait = None, tgw = GNone |) else None)"
  by (simp add: nz0_def)

(* plant 1: the real step leaves domain 1's view alone, the leaky one wakes task 1 *)
lemma plant_signal_wakes_a_bystander:
  "p1.eqv 1 nz0 (p1.nnstep nz0 (NSig 0 0 2)) \<and> \<not> p1.eqv 1 nz0 (bad_nnstep_signal nz0 (NSig 0 0 2))"
proof -
  have "tks (bad_nnstep_signal nz0 (NSig 0 0 2)) 1 \<noteq> tks nz0 1"
    by (simp add: bad_nnstep_signal_def signal_k_def nz0_tks nz0_ntfs wake_def tks_upd_t is_held_def raise_k_def ntfs_upd_n)
  moreover have "p1.eqv 1 nz0 (p1.nnstep nz0 (NSig 0 0 2))"
  proof -
    have S: "signal_k nz0 0 0 2 True = (NOk 0, raise_k nz0 0 2)" by (simp add: signal_k_def nz0_ntfs nz0_tks)
    have ch1: "changed_tks nz0 (raise_k nz0 0 2) \<subseteq> {}"
      using signal_integrity(2)[of nz0 0 2] by (simp add: nz0_ntfs)
    have ch2: "changed_ntfs nz0 (raise_k nz0 0 2) \<subseteq> {0}" using signal_integrity(1)[of nz0 0 2] by simp
    have a1: "\<forall>u. u = 1 \<longrightarrow> tks nz0 u = tks (raise_k nz0 0 2) u" using not_changed_tks[OF ch1] by simp
    have a2: "\<forall>m. m = 1 \<longrightarrow> ntfs nz0 m = ntfs (raise_k nz0 0 2) m" using not_changed_ntfs[OF ch2] by simp
    show ?thesis using S a1 a2 by (simp add: p1.eqv_def)
  qed
  ultimately show ?thesis by (auto simp: p1.eqv_def)
qed

(* plant 2: the real wait leaves domain 1's notification alone, the leaky one clears its word *)
lemma plant_wait_clears_a_foreign_word:
  "p1.eqv 1 nz0 (p1.nnstep nz0 (NWait 0 0)) \<and> \<not> p1.eqv 1 nz0 (bad_nnstep_wait nz0 (NWait 0 0))"
proof -
  have "ntfs (bad_nnstep_wait nz0 (NWait 0 0)) 1 \<noteq> ntfs nz0 1"
    by (simp add: bad_nnstep_wait_def wait_k_def nz0_tks nz0_ntfs is_held_def ntfs_upd_n tks_upd_t)
  moreover have "p1.eqv 1 nz0 (p1.nnstep nz0 (NWait 0 0))"
  proof -
    obtain r s' where W: "wait_k nz0 0 0 True = (r, s')" by (cases "wait_k nz0 0 0 True") auto
    have ch1: "changed_tks nz0 s' \<subseteq> {0}" by (rule wait_integrity(1)[OF W])
    have ch2: "changed_ntfs nz0 s' \<subseteq> {0}" by (rule wait_integrity(2)[OF W])
    have a1: "\<forall>u. u = 1 \<longrightarrow> tks nz0 u = tks s' u"
      using not_changed_tks[OF ch1] by simp
    have a2: "\<forall>m. m = 1 \<longrightarrow> ntfs nz0 m = ntfs s' m"
      using not_changed_ntfs[OF ch2] by simp
    show ?thesis using W a1 a2 by (simp add: p1.eqv_def)
  qed
  ultimately show ?thesis by (auto simp: p1.eqv_def)
qed

end

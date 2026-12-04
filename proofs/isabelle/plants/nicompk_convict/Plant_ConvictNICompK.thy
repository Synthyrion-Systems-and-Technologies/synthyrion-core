(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the combined-system non-interference theorem (Synthyrion_NICompK): CROSS-COMPONENT LEAKS, the case the
   composition exists for.  Each defines a step that respects the capability checks of its own component but touches
   the OTHER component's state of another domain, and PROVES on a concrete combined state that the real step leaves
   the observer's view alone while the broken one does not.  Must build green.  The two Attempt sessions try to prove
   the local-respect half for the broken steps and must FAIL.
   plant 1: a SIGNAL that also wipes the inbox of a bystander task of another domain.
   plant 2: a SEND that also clears the pending word of a notification of another domain. *)
theory Plant_ConvictNICompK
  imports SYNTHYRION_InboxK.Synthyrion_NICompK
begin

unbundle bit_operations_syntax

interpretation p2: comp_policy "\<lambda>u::nat. u" "\<lambda>n::nat. n" "(=)" "\<lambda>a t. a = 0 \<and> t = 0" "\<lambda>a n. a = 0 \<and> n = 0" "\<lambda>w n. w = 0 \<and> n = 0"
  by unfold_locales simp_all

definition bad_signal_inbox :: "ust => uact => ust" where
  "bad_signal_inbox s act =
     (let s1 = p2.ustep s act in s1(| ut := (ut s1)(1 := map_option (\<lambda>u. u(| ui := [] |)) (ut s1 1)) |))"

definition bad_send_ntfn :: "ust => uact => ust" where
  "bad_send_ntfn s act =
     (let s1 = p2.ustep s act in s1(| un := (un s1)(1 := map_option (\<lambda>x. x(| nword := 0 |)) (un s1 1)) |))"

definition us0 :: ust where
  "us0 = (| ut = (\<lambda>t. if t < 2 then Some (| ui = (if t = 1 then [DCall 9 9] else []), uo = 0, ur = False, uh = False, uw = None, ug = GNone |)
                    else None),
            un = (\<lambda>n. if n = 0 then Some (| nword = 0, nwaiters = [], nbound = None |)
                      else if n = 1 then Some (| nword = 5, nwaiters = [], nbound = None |) else None) |)"

lemma us0_ut: "ut us0 t = (if t < 2 then Some (| ui = (if t = 1 then [DCall 9 9] else []), uo = 0, ur = False, uh = False, uw = None, ug = GNone |)
                    else None)"
  by (simp add: us0_def)

lemma us0_un: "un us0 n = (if n = 0 then Some (| nword = 0, nwaiters = [], nbound = None |)
                      else if n = 1 then Some (| nword = 5, nwaiters = [], nbound = None |) else None)"
  by (simp add: us0_def)

lemma us0_inv: "p2.cinv us0"
proof -
  have a: "inbox_auth (\<lambda>a t::nat. a = 0 \<and> t = 0) (vik us0)"
    unfolding inbox_auth_def by (auto simp: cs_vik us0_ut split: if_splits)
  have b: "p2.nin.ninv (vnk us0)"
    unfolding p2.nin.ninv_def
  proof (intro conjI)
    show "inv_n (vnk us0)"
      by (rule inv_nI) (auto simp: us0_un us0_ut wg_def tks_vnk split: if_splits)
    show "\<forall>n nf w. ntfs (vnk us0) n = Some nf \<longrightarrow> w \<in> set (nwaiters nf) \<longrightarrow> w = 0 \<and> n = 0"
      by (auto simp: us0_un split: if_splits)
    show "\<forall>n nf b. ntfs (vnk us0) n = Some nf \<longrightarrow> nbound nf = Some b \<longrightarrow> n = b"
      by (auto simp: us0_un split: if_splits)
  qed
  show ?thesis using a b by (simp add: p2.cinv_def)
qed

(* plant 1 *)
lemma plant_signal_wipes_a_foreign_inbox:
  "p2.cinv us0 \<and> p2.ueqv 1 us0 (p2.ustep us0 (NA (NSig 0 0 1))) \<and> \<not> p2.ueqv 1 us0 (bad_signal_inbox us0 (NA (NSig 0 0 1)))"
proof -
  have nf: "\<not> (0::nat) = 1" by simp
  have ok: "p2.ueqv 1 us0 (p2.ustep us0 (NA (NSig 0 0 1)))"
    using p2.ustep_local_respect[OF us0_inv, where act = "NA (NSig 0 0 1)" and D = 1] by simp
  have "ut (p2.ustep us0 (NA (NSig 0 0 1))) 1 = ut us0 1" using ok by (simp add: p2.ueqv_def)
  then have "ut (bad_signal_inbox us0 (NA (NSig 0 0 1))) 1 \<noteq> ut us0 1"
    by (simp add: bad_signal_inbox_def us0_ut Let_def)
  then show ?thesis using us0_inv ok by (auto simp: p2.ueqv_def)
qed

(* plant 2 *)
lemma plant_send_clears_a_foreign_word:
  "p2.cinv us0 \<and> p2.ueqv 1 us0 (p2.ustep us0 (IA (ASend 0 0 5 0))) \<and> \<not> p2.ueqv 1 us0 (bad_send_ntfn us0 (IA (ASend 0 0 5 0)))"
proof -
  have ok: "p2.ueqv 1 us0 (p2.ustep us0 (IA (ASend 0 0 5 0)))"
    using p2.ustep_local_respect[OF us0_inv, where act = "IA (ASend 0 0 5 0)" and D = 1] by simp
  have "un (p2.ustep us0 (IA (ASend 0 0 5 0))) 1 = un us0 1" using ok by (simp add: p2.ueqv_def)
  then have "un (bad_send_ntfn us0 (IA (ASend 0 0 5 0))) 1 \<noteq> un us0 1"
    by (simp add: bad_send_ntfn_def us0_un Let_def)
  then show ?thesis using us0_inv ok by (auto simp: p2.ueqv_def)
qed

end

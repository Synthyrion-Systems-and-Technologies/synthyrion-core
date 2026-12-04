(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: THE COMBINED SYSTEM (PROOF-ISABELLE, coordinator order 1: COMPOSITION).  One state holds the task
   rows once: inbox, outstanding sends, runnable, held, the notification the task waits on, and the hand-over
   record; plus the notification objects.  The send / receive operations of Synthyrion_InboxK and the signal / wait
   operations of Synthyrion_NtfnK work on VIEWS of that one state and write their results back, so the flags the kernel
   shares (runnable; held = waiting for a reply or waiting on a notification, ipcx.rs:466-475 is_held) are ONE field
   each, and a send's wake of its target (lib.rs:1836-1850 wake_receiver: skipped when held) reads the target's
   notification-wait state.  Imports Synthyrion_NINtfnK (and with it Synthyrion_NIK, Synthyrion_IntegK).

   WHAT THIS FILE PROVES: the view / write-back functions are faithful (a write-back of an unchanged view is the
   identity, an operation's write-back touches only the fields its component owns), the combined invariant (inbox
   authority of the inbox view and the waiter / bound authority of the notification view) is kept by every
   action of either kind, and the view-level facts needed to lift the two non-interference proofs (Synthyrion_NIK,
   Synthyrion_NINtfnK) to the combined system in Synthyrion_NICompK.  The IRQ operations are NOT in the combined state yet. *)
theory Synthyrion_ComposeK
  imports Synthyrion_NINtfnK
begin

record utk =
  ui :: "dlv list"
  uo :: nat
  ur :: bool
  uh :: bool
  uw :: "nat option"
  ug :: gwst

record ust =
  ut :: "nat => utk option"
  un :: "nat => ntf option"

definition vik :: "ust => kst" where
  "vik s = (| cs = (\<lambda>t. map_option (\<lambda>u. (| inbox = ui u, outst = uo u, runnable = ur u, held = (uh u \<or> uw u \<noteq> None) |)) (ut s t)) |)"

definition vnk :: "ust => nst" where
  "vnk s = (| ntfs = un s,
              tks = (\<lambda>t. map_option (\<lambda>u. (| trun = ur u, theld = uh u, twait = uw u, tgw = ug u |)) (ut s t)) |)"

definition wik :: "ust => kst => ust" where
  "wik s k' = s(| ut := (\<lambda>t. case (ut s t, cs k' t) of
                          (Some u, Some k) => Some (u(| ui := inbox k, uo := outst k, ur := runnable k |))
                        | _ => ut s t) |)"

definition wnk :: "ust => nst => ust" where
  "wnk s n' = s(| un := ntfs n',
                  ut := (\<lambda>t. case (ut s t, tks n' t) of
                          (Some u, Some k) => Some (u(| ur := trun k, uw := twait k, ug := tgw k |))
                        | _ => ut s t) |)"

section \<open>Faithfulness of the views\<close>

lemma cs_vik: "cs (vik s) t = map_option (\<lambda>u. (| inbox = ui u, outst = uo u, runnable = ur u, held = (uh u \<or> uw u \<noteq> None) |)) (ut s t)"
  by (simp add: vik_def)

lemma tks_vnk: "tks (vnk s) t = map_option (\<lambda>u. (| trun = ur u, theld = uh u, twait = uw u, tgw = ug u |)) (ut s t)"
  by (simp add: vnk_def)

lemma ntfs_vnk [simp]: "ntfs (vnk s) = un s" by (simp add: vnk_def)

lemma ut_wik: "ut (wik s k') t = (case (ut s t, cs k' t) of
                          (Some u, Some k) => Some (u(| ui := inbox k, uo := outst k, ur := runnable k |))
                        | _ => ut s t)"
  by (simp add: wik_def)

lemma ut_wnk: "ut (wnk s n') t = (case (ut s t, tks n' t) of
                          (Some u, Some k) => Some (u(| ur := trun k, uw := twait k, ug := tgw k |))
                        | _ => ut s t)"
  by (simp add: wnk_def)

lemma un_wik [simp]: "un (wik s k') = un s" by (simp add: wik_def)
lemma un_wnk [simp]: "un (wnk s n') = ntfs n'" by (simp add: wnk_def)

lemma wik_same_row: "cs k' t = cs (vik s) t ==> ut (wik s k') t = ut s t"
  by (cases "ut s t") (auto simp: ut_wik cs_vik)

lemma wnk_same_row: "tks n' t = tks (vnk s) t ==> ut (wnk s n') t = ut s t"
  by (cases "ut s t") (auto simp: ut_wnk tks_vnk)

lemma ust_eta: "s(| ut := ut s |) = s" by (cases s) simp

lemma wik_self: "wik s k' = s(| ut := ut (wik s k') |)" by (simp add: wik_def)
lemma wnk_self: "wnk s n' = s(| ut := ut (wnk s n'), un := ntfs n' |)" by (simp add: wnk_def)

lemma wik_id: "wik s (vik s) = s"
proof -
  have "ut (wik s (vik s)) = ut s" by (rule ext) (rule wik_same_row, simp)
  then show ?thesis by (subst wik_self) (simp add: ust_eta)
qed

lemma wik_det:
  assumes "ut s t = ut s2 t" "cs k1 t = cs k2 t"
  shows "ut (wik s k1) t = ut (wik s2 k2) t"
  unfolding ut_wik by (simp only: assms)

lemma wnk_det:
  assumes "ut s t = ut s2 t" "tks n1 t = tks n2 t"
  shows "ut (wnk s n1) t = ut (wnk s2 n2) t"
  unfolding ut_wnk by (simp only: assms)

lemma vik_eq: "ut s t = ut s2 t ==> cs (vik s) t = cs (vik s2) t" by (simp add: cs_vik)
lemma vnk_eq: "ut s t = ut s2 t ==> tks (vnk s) t = tks (vnk s2) t" by (simp add: tks_vnk)

lemma wik_changed: "ut (wik s k') t \<noteq> ut s t ==> cs k' t \<noteq> cs (vik s) t"
  using wik_same_row by blast

lemma wnk_changed: "ut (wnk s n') t \<noteq> ut s t ==> tks n' t \<noteq> tks (vnk s) t"
  using wnk_same_row by blast

section \<open>Shape of the component operations: no row appears or disappears, and the flags the other component owns are kept\<close>

lemma send_shape:
  assumes "send_k k a t m b = SDone k'"
  shows "(cs k' u = None) = (cs k u = None)" "cs k' u = Some r ==> \<exists>r0. cs k u = Some r0 \<and> held r = held r0"
  using assms by (auto simp: send_k_def cs_modk split: option.splits if_splits)

lemma recv_shape:
  assumes "recv_k k c obj fp = (r0, k')"
  shows "(cs k' u = None) = (cs k u = None)" "cs k' u = Some r ==> \<exists>r1. cs k u = Some r1 \<and> held r = held r1"
proof -
  have x: "k' = k \<or> (\<exists>f. k' = release (modk k c (\<lambda>x. x(| inbox := tl (inbox_of k c) |))) f)"
    using assms by (auto simp: recv_k_def split: dlv.splits list.splits if_splits)
  show "(cs k' u = None) = (cs k u = None)" "cs k' u = Some r ==> \<exists>r1. cs k u = Some r1 \<and> held r = held r1"
    using x by (auto simp: release_cs cs_modk split: if_splits option.splits)
qed

definition shp :: "nst => nst => bool" where
  "shp s s' == \<forall>u. ((tks s' u = None) = (tks s u = None)) \<and> (\<forall>r. tks s' u = Some r \<longrightarrow> (\<exists>r0. tks s u = Some r0 \<and> theld r = theld r0))"

lemma shp_trans: "shp s1 s2 ==> shp s2 s3 ==> shp s1 s3" unfolding shp_def by metis
lemma shp_upd_n: "shp s (upd_n s n f)" by (simp add: shp_def)
lemma shp_upd_t: "(\<And>k. theld (f k) = theld k) ==> shp s (upd_t s t f)"
  by (auto simp: shp_def tks_upd_t split: if_splits)
lemma shp_wake: "shp s (wake s t)" unfolding wake_def by (rule shp_upd_t) auto
lemma shp_refl: "shp s s" by (simp add: shp_def)
lemma shp_wake_bound: "shp s (wake_bound s b)" by (cases b) (simp add: shp_refl, simp add: shp_wake)
lemma shp_handoff: "shp s (handoff s n w w1)"
proof (cases "tks s w")
  case None then show ?thesis by (simp add: handoff_def shp_def)
next
  case (Some k)
  show ?thesis
  proof (cases "tgw k = GWait")
    case True
    have "shp s (upd_t s w (\<lambda>k. k(| tgw := GGot w1 |)))" by (rule shp_upd_t) simp
    then have "shp s (upd_n (upd_t s w (\<lambda>k. k(| tgw := GGot w1 |))) n (\<lambda>x. x(| nword := 0 |)))"
      by (rule shp_trans) (rule shp_upd_n)
    then show ?thesis using Some True by (simp add: handoff_def)
  next
    case False then show ?thesis using Some by (simp add: handoff_def shp_def)
  qed
qed

lemma shp_raise: "shp s (raise_k s n b)"
proof (cases "ntfs s n")
  case None then show ?thesis by (simp add: raise_k_def shp_def)
next
  case (Some nf)
  show ?thesis
  proof (cases "nwaiters nf")
    case Nil
    have "shp s (upd_n s n (\<lambda>x. x(| nword := nword nf OR b |)))" by (rule shp_upd_n)
    then have "shp s (wake_bound (upd_n s n (\<lambda>x. x(| nword := nword nf OR b |))) (nbound nf))"
      by (rule shp_trans) (rule shp_wake_bound)
    then show ?thesis using Some Nil by (simp add: raise_k_def)
  next
    case (Cons w r)
    define s1 where "s1 = upd_n s n (\<lambda>x. x(| nword := nword nf OR b, nwaiters := r |))"
    define s2 where "s2 = upd_t s1 w (\<lambda>k. k(| twait := None |))"
    define s3 where "s3 = handoff s2 n w (nword nf OR b)"
    have a1: "shp s s1" unfolding s1_def by (rule shp_upd_n)
    have a2: "shp s1 s2" unfolding s2_def by (rule shp_upd_t) simp
    have a3: "shp s2 s3" unfolding s3_def by (rule shp_handoff)
    have a4: "shp s3 (wake s3 w)" by (rule shp_wake)
    have a5: "shp (wake s3 w) (wake_bound (wake s3 w) (nbound nf))" by (rule shp_wake_bound)
    have "shp s (wake_bound (wake s3 w) (nbound nf))"
      by (rule shp_trans[OF shp_trans[OF shp_trans[OF shp_trans[OF a1 a2] a3] a4] a5])
    then show ?thesis using Some Cons by (simp add: raise_k_def s1_def s2_def s3_def)
  qed
qed

lemma raise_shape:
  "(tks (raise_k s n b) u = None) = (tks s u = None)"
  "tks (raise_k s n b) u = Some r ==> \<exists>r0. tks s u = Some r0 \<and> theld r = theld r0"
  using shp_raise[of s n b] unfolding shp_def by blast+

lemma wait_shape:
  "(tks (snd (wait_k s w n rd)) u = None) = (tks s u = None)"
  "tks (snd (wait_k s w n rd)) u = Some r ==> \<exists>r0. tks s u = Some r0 \<and> theld r = theld r0"
  by (auto simp: wait_k_def tks_upd_t ntfs_upd_n split: option.splits if_splits prod.splits)

lemma signal_shape:
  "(tks (snd (signal_k s a n b wr)) u = None) = (tks s u = None)"
  "tks (snd (signal_k s a n b wr)) u = Some r ==> \<exists>r0. tks s u = Some r0 \<and> theld r = theld r0"
  by (auto simp: signal_k_def raise_shape split: if_splits)

lemma vik_wik:
  assumes "\<And>u. (cs k' u = None) = (ut s u = None)"
      and "\<And>u r. cs k' u = Some r ==> \<exists>u0. ut s u = Some u0 \<and> held r = (uh u0 \<or> uw u0 \<noteq> None)"
  shows "vik (wik s k') = k'"
proof -
  have "cs (vik (wik s k')) = cs k'"
  proof (rule ext)
    fix u show "cs (vik (wik s k')) u = cs k' u"
    proof (cases "cs k' u")
      case None
      then have "ut s u = None" using assms(1) by simp
      then show ?thesis using None by (simp add: cs_vik ut_wik)
    next
      case (Some r)
      from assms(2)[OF Some] obtain u0 where u0: "ut s u = Some u0" "held r = (uh u0 \<or> uw u0 \<noteq> None)" by blast
      show ?thesis using Some u0 by (simp add: cs_vik ut_wik)
    qed
  qed
  then show ?thesis by (cases k') (simp add: vik_def)
qed

lemma vnk_wnk:
  assumes "\<And>u. (tks n' u = None) = (ut s u = None)"
      and "\<And>u r. tks n' u = Some r ==> \<exists>u0. ut s u = Some u0 \<and> theld r = uh u0"
  shows "vnk (wnk s n') = n'"
proof -
  have "tks (vnk (wnk s n')) = tks n'"
  proof (rule ext)
    fix u show "tks (vnk (wnk s n')) u = tks n' u"
    proof (cases "tks n' u")
      case None
      then have "ut s u = None" using assms(1) by simp
      then show ?thesis using None by (simp add: tks_vnk ut_wnk)
    next
      case (Some r)
      from assms(2)[OF Some] obtain u0 where u0: "ut s u = Some u0" "theld r = uh u0" by blast
      show ?thesis using Some u0 by (simp add: tks_vnk ut_wnk)
    qed
  qed
  moreover have "ntfs (vnk (wnk s n')) = ntfs n'" by simp
  ultimately show ?thesis by (cases n') (simp add: vnk_def)
qed

end

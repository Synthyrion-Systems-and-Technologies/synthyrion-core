(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the kernel-faithful notification model (Synthyrion_NtfnK).  Each defines raise as it would be with ONE kernel
   behaviour wrong and PROVES, on a concrete state, that the broken variant loses what the real one keeps.  Must build
   green.  SYNTHYRION_Plant_NtfnKMax_Attempt and SYNTHYRION_Plant_NtfnKLostWord_Attempt try to prove the real property for the
   broken variant and must FAIL.
   plant 1: the word is merged with max (the old Synthyrion_Ipc.signal_op) instead of OR (ipcx.rs:1833 `word | badge`).
   plant 2: the blocked waiter is handed 0 instead of the word (the kernel feature plant_notif_wait_lost_word,
            ipcx.rs:1844). *)
theory Plant_ConvictNtfnK
  imports SYNTHYRION_InboxK.Synthyrion_NtfnK
begin

unbundle bit_operations_syntax

definition bad_raise_max :: "nst => nat => nat => nst" where
  "bad_raise_max s n b =
     (case ntfs s n of
        None => s
      | Some nf =>
          (case nwaiters nf of
             [] => wake_bound (upd_n s n (\<lambda>x. x(| nword := max (nword nf) b |))) (nbound nf)
           | w # r => raise_k s n b))"

definition bad_handoff :: "nst => nat => nat => nat => nst" where
  "bad_handoff s n w w1 = handoff s n w 0"

definition bad_raise_lost :: "nst => nat => nat => nst" where
  "bad_raise_lost s n b =
     (case ntfs s n of
        None => s
      | Some nf =>
          (case nwaiters nf of
             [] => raise_k s n b
           | w # r =>
               wake_bound
                 (wake (bad_handoff (upd_t (upd_n s n (\<lambda>x. x(| nword := nword nf OR b, nwaiters := r |))) w (\<lambda>k. k(| twait := None |)))
                          n w (nword nf OR b)) w)
                 (nbound nf)))"

(* plant 1 state: one notification holding bit 0 (word 1), no waiter *)
definition q1 :: nst where
  "q1 = (| ntfs = (\<lambda>n. if n = 0 then Some (| nword = 1, nwaiters = [], nbound = None |) else None),
           tks = (\<lambda>t. if t < 2 then Some (| trun = True, theld = False, twait = None, tgw = GNone |) else None) |)"

lemma plant_max_loses_a_pending_bit:
  "bit (1::nat) 0 \<and> (\<exists>nf. ntfs (bad_raise_max q1 0 2) 0 = Some nf \<and> \<not> bit (nword nf) 0)"
  by (simp add: bad_raise_max_def q1_def ntfs_upd_n bit_0)

lemma real_or_keeps_the_pending_bit:
  "\<exists>nf. ntfs (raise_k q1 0 2) 0 = Some nf \<and> bit (nword nf) 0"
proof -
  have h1: "ntfs q1 0 = Some (| nword = 1, nwaiters = [], nbound = None |)" by (simp add: q1_def)
  have h2: "nwaiters (| nword = 1, nwaiters = [], nbound = None |) = []" by simp
  have h3: "bit (nword (| nword = 1, nwaiters = [], nbound = None |)) (0::nat)" by (simp add: bit_0)
  from signal_keeps_bits[OF h1 h2 h3, where b = 2] show ?thesis by blast
qed

(* plant 2 state: task 1 blocked on notification 0 *)
definition q2 :: nst where
  "q2 = (| ntfs = (\<lambda>n. if n = 0 then Some (| nword = 0, nwaiters = [1], nbound = None |) else None),
           tks = (\<lambda>t. if t = 1 then Some (| trun = False, theld = False, twait = Some 0, tgw = GWait |)
                      else if t = 0 then Some (| trun = True, theld = False, twait = None, tgw = GNone |) else None) |)"

lemma q2_inv: "inv_n q2"
  by (rule inv_nI) (auto simp: q2_def wg_def split: if_splits)

lemma plant_lost_word_wakes_the_waiter_empty_handed:
  "wg (bad_raise_lost q2 0 5) 1 = Some (None, GGot 0) \<and> wg (raise_k q2 0 5) 1 = Some (None, GGot 5)"
proof -
  have nf: "ntfs q2 0 = Some (| nword = 0, nwaiters = [1], nbound = None |)" by (simp add: q2_def)
  have q: "nwaiters (| nword = 0, nwaiters = [1], nbound = None |) = 1 # []" by simp
  have real: "wg (raise_k q2 0 5) 1 = Some (None, GGot 5)"
    using signal_hands_word_to_waiter[OF q2_inv nf q, where b = 5] by blast
  have bad: "wg (bad_raise_lost q2 0 5) 1 = Some (None, GGot 0)"
    by (simp add: bad_raise_lost_def bad_handoff_def handoff_def q2_def wake_def wg_def tks_upd_t is_held_def ntfs_upd_n)
  show ?thesis using real bad by blast
qed

end

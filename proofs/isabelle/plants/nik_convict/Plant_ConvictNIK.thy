(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the non-interference theory (Synthyrion_NIK).  Must build green.  The two Attempt sessions try to prove the
   local-respect half of non-interference for the broken variants and must FAIL.
   plant 1: a send that SKIPS the capability check (the model's `if ep a t`), i.e. an operation that lets domain 0
            write into domain 1's inbox with no authority and no flow edge.
   plant 2: the policy WITHOUT THE BACK EDGE: an endpoint capability from a to t gives flow a -> t only.  A receive
            by t then writes the SENDER's outstanding count (lib.rs:1797-1801 release_sent), which the policy does
            not allow: the back edge in ep_flow is necessary, not decoration. *)
theory Plant_ConvictNIK
  imports SYNTHYRION_InboxK.Synthyrion_NIK
begin

definition bad_nstep_noauth :: "kst => nact => kst" where
  "bad_nstep_noauth s act =
     (case act of ASend a t m b => (case send_k s a t m b of SDone s' => s' | _ => s)
                | ARecv c obj fp => snd (recv_k s c obj fp))"

interpretation p0: nik_policy "\<lambda>u::nat. u" "(=)" "\<lambda>a t::nat. False"
  by unfold_locales simp_all

definition w0 :: kst where
  "w0 = (| cs = (\<lambda>t. if t < 2 then Some (| inbox = [], outst = 0, runnable = False, held = False |) else None) |)"

lemma w0_cs: "cs w0 t = (if t < 2 then Some (| inbox = [], outst = 0, runnable = False, held = False |) else None)"
  by (simp add: w0_def)

lemma w0_inv: "inbox_auth (\<lambda>a t::nat. False) w0"
  by (simp add: inbox_auth_def w0_cs)

(* plant 1: the unchecked send changes domain 1's view although domain 0 may not flow to 1; the real step does not *)
lemma plant_unchecked_send_breaks_local_respect:
  "\<not> (0::nat) = 1 \<and> \<not> p0.eqv 1 w0 (bad_nstep_noauth w0 (ASend 0 1 5 0)) \<and> p0.eqv 1 w0 (p0.nstep w0 (ASend 0 1 5 0))"
proof -
  have "send_k w0 0 1 5 0 \<noteq> SInvalid \<and> send_k w0 0 1 5 0 \<noteq> SWouldBlock"
    by (simp add: send_k_def w0_cs MAX_OUT_def INBOX_SLOTS_def INBOX_CAP_def incoming_def)
  then obtain s1 where S: "send_k w0 0 1 5 0 = SDone s1" by (cases "send_k w0 0 1 5 0") auto
  have "inbox_of s1 1 = [DMsg 0 5]" using send_queues_at_target_tail[of w0 0 1 5 s1] S by (simp add: inbox_of_def w0_cs)
  then have "cs s1 1 \<noteq> cs w0 1" by (auto simp: inbox_of_def w0_cs split: option.splits)
  then show ?thesis using S by (auto simp: bad_nstep_noauth_def p0.eqv_def)
qed

(* the full non-interference failure for plant 1, as the theorem states it: running the action versus running only the
   actions that may flow to domain 1 (none) gives domain 1 different views *)
lemma plant_unchecked_send_violates_noninterference:
  "\<not> p0.eqv 1 (foldl bad_nstep_noauth w0 [ASend 0 1 5 0]) (foldl bad_nstep_noauth w0 [])"
  using plant_unchecked_send_breaks_local_respect by (auto simp: p0.eqv_def)

(* plant 2: forward-only policy.  Task 0 has one message outstanding, queued at task 1; domain order 0 < 1, flow = <=. *)
definition w2 :: kst where
  "w2 = (| cs = (\<lambda>t. if t = 0 then Some (| inbox = [], outst = 1, runnable = False, held = False |)
                      else if t = 1 then Some (| inbox = [DMsg 0 5], outst = 0, runnable = False, held = False |) else None) |)"

lemma w2_cs: "cs w2 t = (if t = 0 then Some (| inbox = [], outst = 1, runnable = False, held = False |)
                      else if t = 1 then Some (| inbox = [DMsg 0 5], outst = 0, runnable = False, held = False |) else None)"
  by (simp add: w2_def)

lemma plant_missing_back_edge_leaks_a_release:
  "inbox_auth (\<lambda>a t::nat. a = 0 \<and> t = 1) w2 \<and> \<not> ((1::nat) <= 0)
   \<and> cs (snd (recv_k w2 1 1 False)) 0 \<noteq> cs w2 0"
proof -
  have ia: "inbox_auth (\<lambda>a t::nat. a = 0 \<and> t = 1) w2"
    by (auto simp: inbox_auth_def w2_cs split: if_splits)
  have "cs (snd (recv_k w2 1 1 False)) 0 \<noteq> cs w2 0"
    by (simp add: recv_k_def inbox_of_def w2_cs front_rich_def release_cs cs_modk)
  then show ?thesis using ia by simp
qed

end

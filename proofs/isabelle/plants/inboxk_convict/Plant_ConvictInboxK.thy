(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the kernel-faithful inbox model (Synthyrion_InboxK).  Each defines the operation as it would be with ONE
   kernel check removed and PROVES, on a concrete state that satisfies inv_k, that the broken variant leaves the
   invariant.  Must build green.  The sessions SYNTHYRION_Plant_InboxKNoGuard_Attempt and SYNTHYRION_Plant_InboxKNoRelease_Attempt
   try to prove the real property for the broken variant and must FAIL.
   plant 1: send without the refusal at MAX_OUTSTANDING_SENDS (lib.rs:1713-1716 removed).
   plant 2: recv that pops a word message but does not call release_sent on the sender (lib.rs:1354-1357). *)
theory Plant_ConvictInboxK
  imports SYNTHYRION_InboxK.Synthyrion_InboxK
begin

definition bad_send_noguard :: "kst => nat => nat => nat => nat => sres" where
  "bad_send_noguard s sdr tgt msg bdg =
     (case (cs s sdr, cs s tgt) of
        (Some ks, Some kt) =>
          if INBOX_SLOTS <= length (inbox kt) \<or> INBOX_CAP <= incoming (inbox kt) then SWouldBlock
          else SDone (modk (modk s tgt (\<lambda>k. k(| inbox := inbox k @ [if bdg = 0 then DMsg sdr msg else DBadged sdr msg bdg],
                                                     runnable := (if held k then runnable k else True) |)))
                          sdr (\<lambda>k. k(| outst := outst k + 1 |)))
      | _ => SInvalid)"

definition bad_recv_norelease :: "kst => nat => nat => bool => rres * kst" where
  "bad_recv_norelease s c obj fp =
     (if obj \<noteq> c \<or> fp \<or> front_rich (inbox_of s c) then (RDenied, s)
      else case inbox_of s c of
             [] => (RWouldBlock, s)
           | DMsg f m # r => (ROk m, modk s c (\<lambda>k. k(| inbox := r |)))
           | DBounce m # r => (RBounced m, release (modk s c (\<lambda>k. k(| inbox := r |))) c)
           | _ # _ => (RWouldBlock, s))"

(* plant 1 state: task 0 has 32 sends outstanding, all returned as bounces and unread; task 1 is empty *)
definition p1 :: kst where
  "p1 = (| cs = (\<lambda>t. if t = 0 then Some (| inbox = replicate 32 (DBounce 0), outst = 32, runnable = False, held = False |)
                    else if t = 1 then Some (| inbox = [], outst = 0, runnable = False, held = False |) else None) |)"

lemma p1_cs: "cs p1 t = (if t = 0 then Some (| inbox = replicate 32 (DBounce 0), outst = 32, runnable = False, held = False |)
                    else if t = 1 then Some (| inbox = [], outst = 0, runnable = False, held = False |) else None)"
  by (simp add: p1_def)

lemma p1_dom: "dom (cs p1) = {0, 1}" by (auto simp: p1_cs split: if_splits)

lemma p1_sent: "sent p1 t = 0"
  by (simp add: sent_def p1_dom inbox_of_def p1_cs cntm_def filter_replicate)

lemma p1_inv: "inv_k p1"
  by (auto simp: inv_k_def p1_dom p1_sent p1_cs cntb_def incoming_def INBOX_CAP_def INBOX_SLOTS_def MAX_OUT_def
        split: if_splits)

lemma plant_noguard_exceeds_the_outstanding_limit:
  "inv_k p1 \<and> (\<exists>s'. bad_send_noguard p1 0 1 5 0 = SDone s' \<and> \<not> inv_k s')"
proof -
  have "bad_send_noguard p1 0 1 5 0 \<noteq> SInvalid \<and> bad_send_noguard p1 0 1 5 0 \<noteq> SWouldBlock"
    by (simp add: bad_send_noguard_def p1_cs INBOX_SLOTS_def INBOX_CAP_def incoming_def)
  then obtain s' where S: "bad_send_noguard p1 0 1 5 0 = SDone s'" by (cases "bad_send_noguard p1 0 1 5 0") auto
  have c: "cs s' 0 = Some (| inbox = replicate 32 (DBounce 0), outst = 33, runnable = False, held = False |)"
    using S by (auto simp: bad_send_noguard_def p1_cs INBOX_SLOTS_def INBOX_CAP_def incoming_def cs_modk split: if_splits)
  have "\<not> inv_k s'"
  proof
    assume I: "inv_k s'"
    show False using inv_kD[OF I c] by (simp add: MAX_OUT_def)
  qed
  then show ?thesis using p1_inv S by blast
qed

(* the real send refuses the same state *)
lemma real_send_refuses_p1: "send_k p1 0 1 5 0 = SWouldBlock"
  by (simp add: send_k_def p1_cs MAX_OUT_def)

(* plant 2 state: task 0 has one message outstanding, queued at task 1 *)
definition p2 :: kst where
  "p2 = (| cs = (\<lambda>t. if t = 0 then Some (| inbox = [], outst = 1, runnable = False, held = False |)
                    else if t = 1 then Some (| inbox = [DMsg 0 5], outst = 0, runnable = False, held = False |) else None) |)"

lemma p2_cs: "cs p2 t = (if t = 0 then Some (| inbox = [], outst = 1, runnable = False, held = False |)
                    else if t = 1 then Some (| inbox = [DMsg 0 5], outst = 0, runnable = False, held = False |) else None)"
  by (simp add: p2_def)

lemma p2_dom: "dom (cs p2) = {0, 1}" by (auto simp: p2_cs split: if_splits)

lemma p2_sent: "sent p2 t = (if t = 0 then 1 else 0)"
  by (simp add: sent_def p2_dom inbox_of_def p2_cs cntm_def)

lemma p2_inv: "inv_k p2"
  by (auto simp: inv_k_def p2_dom p2_sent p2_cs cntb_def incoming_def INBOX_CAP_def INBOX_SLOTS_def MAX_OUT_def
        split: if_splits)

lemma plant_norelease_leaks_outstanding:
  "inv_k p2 \<and> (\<exists>r s'. bad_recv_norelease p2 1 1 False = (r, s') \<and> \<not> inv_k s')"
proof -
  obtain r s' where R: "bad_recv_norelease p2 1 1 False = (r, s')" by (cases "bad_recv_norelease p2 1 1 False") auto
  have s'e: "s' = modk p2 1 (\<lambda>k. k(| inbox := [] |))"
    using R by (simp add: bad_recv_norelease_def inbox_of_def p2_cs front_rich_def)
  have i0: "inbox_of s' 0 = []" and i1: "inbox_of s' 1 = []" by (simp_all add: s'e inbox_of_def cs_modk p2_cs)
  have "sent s' 0 = 0" using i0 i1 by (simp add: sent_def s'e p2_dom inbox_of_def cs_modk p2_cs cntm_def)
  moreover have c0: "cs s' 0 = Some (| inbox = [], outst = 1, runnable = False, held = False |)"
    by (simp add: s'e cs_modk p2_cs)
  ultimately have "\<not> inv_k s'"
  proof -
    assume sz: "sent s' 0 = 0"
    show "\<not> inv_k s'"
    proof
      assume I: "inv_k s'"
      show False using inv_kD[OF I c0] sz by (simp add: cntb_def)
    qed
  qed
  then show ?thesis using p2_inv R by blast
qed

lemma real_recv_releases_p2: "\<exists>s'. snd (recv_k p2 1 1 False) = s' \<and> inv_k s'"
  using recv_inv[OF p2_inv, of 1 1 False] by (cases "recv_k p2 1 1 False") auto

end

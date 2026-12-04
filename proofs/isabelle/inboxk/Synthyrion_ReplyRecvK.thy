(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: REPLY-AND-RECEIVE AS ONE STEP, AND THE FASTPATH (PROOF-ISABELLE, coordinator order 2; row F14).
   Written from crates/microkernel/src/ipcx.rs, on top of Synthyrion_CallK.

   KERNEL LINES MIRRORED
   * reply_recv (ipcx.rs:1065-1074): the receive capability is checked FIRST (a verified READ capability over the
     replier's OWN endpoint, else Denied and nothing happens); then the reply (`reply`, ipcx.rs:1025); a refused reply
     is returned as Err and the receive never runs; then `receive` (ipcx.rs:1087).  So a refusal of either half
     makes NEITHER happen.
   * fast_reply_route (ipcx.rs:2393-2410): when the reply capability verifies, its slot is live, was issued to the
     replier, is a CALL (not a fault report) and carries no donated scheduling context, the call is finished with the
     word in straight-line code (slot removed, epoch released, caller woken); otherwise it does nothing and the slow
     path produces the answer.
   * reply_recv_fast (ipcx.rs:2444-2456): the fast route when the receive capability is a READ capability over the
     replier's own endpoint AND fast_reply_route succeeds, followed by `receive`; otherwise exactly `reply_recv`.
   MODEL CHOICES: capability checks are boolean inputs; the donated scheduling context is not modelled (the fast
   path's eligibility requires none, and for such a slot the slow path's context return and donation calls are
   no-ops, ipcx.rs:2448-2451), so the model's fastpath eligibility is: slot live, issued to the replier, a call; the
   oldest-fault choice of the receive is an input [ft] shared by both routes.  The claim "differential equality" of
   the code (the F14 sweeps tests/fastpath.rs, tests/gate_fast.rs) is separate evidence; this file proves the same
   statement for the MODEL, for every state, and that the combined step is atomic and keeps the invariant.
   Not covered: the gate route (cs_call_fast, reply_word_fast: the same two routes behind capability pointers),
   timing (no cycle claim), donation. *)
theory Synthyrion_ReplyRecvK
  imports Synthyrion_CallK
begin

section \<open>The slow path: reply, then receive, all or nothing\<close>

definition reply_recv_k :: "cst => nat => nat => nat => nat => bool => bool => nat => cres * cst" where
  "reply_recv_k s who cl sq m capok epok ft =
     (if \<not> epok then (CDenied, s)
      else case reply_k s who cl sq m capok of
             (COk, s1) => receive_k s1 who ft
           | (r, s1) => (r, s))"

section \<open>The fast path: straight-line reply, then the same receive\<close>

definition fast_ok :: "cst => nat => nat => nat => bool => bool" where
  "fast_ok s who cl sq capok ==
     capok \<and> (\<exists>kc sl. ct s cl = Some kc \<and> cslot kc = Some sl \<and> sseq sl = sq \<and> srecv sl = who \<and> \<not> sfault sl)"

definition fast_reply :: "cst => nat => nat => cst" where
  "fast_reply s cl m =
     (case ct s cl of
        Some kc => modc s cl (\<lambda>k. cwake (k(| cslot := None, ccall := CDone m |)))
      | None => s)"

definition reply_recv_fast_k :: "cst => nat => nat => nat => nat => bool => bool => nat => cres * cst" where
  "reply_recv_fast_k s who cl sq m capok epok ft =
     (if epok \<and> fast_ok s who cl sq capok then receive_k (fast_reply s cl m) who ft
      else reply_recv_k s who cl sq m capok epok ft)"

section \<open>The differential statement for the model: the fast path IS the slow path, for every state\<close>

theorem fast_reply_is_reply:
  assumes "fast_ok s who cl sq capok"
  shows "reply_k s who cl sq m capok = (COk, fast_reply s cl m)"
proof -
  from assms obtain kc sl where kc: "ct s cl = Some kc" and sl: "cslot kc = Some sl" and sq: "sseq sl = sq" and rc: "srecv sl = who"
    and nf: "\<not> sfault sl" and ok: "capok" by (auto simp: fast_ok_def)
  show ?thesis using kc sl sq rc nf ok by (simp add: reply_k_def fast_reply_def)
qed

theorem reply_recv_fast_equals_slow:
  "reply_recv_fast_k s who cl sq m capok epok ft = reply_recv_k s who cl sq m capok epok ft"
proof (cases "epok \<and> fast_ok s who cl sq capok")
  case False then show ?thesis unfolding reply_recv_fast_k_def by (rule if_not_P)
next
  case True
  then have e: "epok" and f: "fast_ok s who cl sq capok" by blast+
  have lhs: "reply_recv_fast_k s who cl sq m capok epok ft = receive_k (fast_reply s cl m) who ft"
    using True by (simp add: reply_recv_fast_k_def)
  have rhs: "reply_recv_k s who cl sq m capok epok ft = receive_k (fast_reply s cl m) who ft"
    using e fast_reply_is_reply[OF f, of m] by (simp add: reply_recv_k_def)
  show ?thesis using lhs rhs by simp
qed

section \<open>The slow path itself: atomic, and exactly reply then receive\<close>

theorem reply_recv_atomic_on_a_bad_receive_capability:
  "reply_recv_k s who cl sq m capok False ft = (CDenied, s)"
  by (simp add: reply_recv_k_def)

theorem reply_recv_atomic_on_a_refused_reply:
  assumes "reply_k s who cl sq m capok = (r, s1)" "r \<noteq> COk"
  shows "reply_recv_k s who cl sq m capok True ft = (r, s)"
  using assms by (cases r) (simp_all add: reply_recv_k_def)

theorem reply_recv_is_reply_then_receive:
  assumes "reply_k s who cl sq m capok = (COk, s1)"
  shows "reply_recv_k s who cl sq m capok True ft = receive_k s1 who ft"
  using assms by (simp add: reply_recv_k_def)

theorem reply_recv_inv:
  assumes I: "inv_c s" and R: "reply_recv_k s who cl sq m capok epok ft = (r, s')"
  shows "inv_c s'"
proof (cases epok)
  case False then have "s' = s" using R by (simp add: reply_recv_k_def)
  with I show ?thesis by simp
next
  case True
  obtain r1 s1 where Rp: "reply_k s who cl sq m capok = (r1, s1)" by (cases "reply_k s who cl sq m capok") auto
  show ?thesis
  proof (cases "r1 = COk")
    case True2: True
    have i1: "inv_c s1" by (rule reply_inv[OF I Rp])
    have "receive_k s1 who ft = (r, s')" using R True True2 Rp by (simp add: reply_recv_k_def)
    then show ?thesis by (rule receive_inv[OF i1])
  next
    case False2: False
    have "s' = s" using R True Rp False2 by (cases r1) (simp_all add: reply_recv_k_def)
    with I show ?thesis by simp
  qed
qed

theorem reply_recv_fast_inv:
  assumes "inv_c s" "reply_recv_fast_k s who cl sq m capok epok ft = (r, s')"
  shows "inv_c s'"
  using assms reply_recv_fast_equals_slow reply_recv_inv by metis

text \<open>The fast route needs a CALL slot issued to the replier: a stranger and a fault report are never taken by it, so they get the
  slow path's answers (Denied, and the fault resume).\<close>
theorem fast_route_refuses_strangers_and_faults:
  "fast_ok s who cl sq capok ==> \<exists>kc sl. ct s cl = Some kc \<and> cslot kc = Some sl \<and> srecv sl = who \<and> \<not> sfault sl"
  by (auto simp: fast_ok_def)

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: CALL / REPLY / REPLY CAPABILITY / FAULT REPORT AS THE KERNEL IS ON MAIN (PROOF-ISABELLE step 4;
   rows F14 and F17).  Written from crates/microkernel/src/ipcx.rs, not from seL4 text.  Imports Synthyrion_InboxK for the
   delivery type and the inbox limits.

   KERNEL LINES MIRRORED
   * call (call_to, ipcx.rs:832-880): the caller must be IDLE and free to run (no call outstanding, not waiting on a
     notification, not fault-held: a second reply slot is impossible); the target must exist and differ from the
     caller (else Invalid); a target inbox that is full refuses the call BEFORE anything is queued or blocked
     (WouldBlock); otherwise the caller's ONE reply slot (a field of its row, REPLY-SLOT-ON-TASK-1, ipcx.rs:480) is
     filled with (receiver, grant, not a fault, not reported), the caller blocks (not runnable, CallState::Waiting),
     a Call delivery is queued at the target, the target is woken unless held.
   * receive (ipcx.rs:1087-1145): an unread FAULT REPORT for this handler comes first (the oldest by reply id;
     the report is marked read), then the inbox front: a Call hands the receiver a one-shot reply capability
     naming the caller's slot.  [word messages, signals and the outstanding count are Synthyrion_InboxK / Synthyrion_NtfnK.]
   * reply (ipcx.rs:1025-1050): the capability must be a reply capability with WRITE (Denied otherwise); the slot must
     exist and match the capability's sequence number (a stale id never matches: Invalid); only the slot's
     RECEIVER may answer (Denied for anyone else holding a copy); the slot is consumed (ONE-SHOT); a call
     completes (the caller holds Done(msg) and is woken), a fault report resumes the faulted task.
   * raise_fault (ipcx.rs:2258-2290): a held task is NotRunning; a task with no live handler is KILLED; otherwise it
     is suspended and a fault reply slot (receiver = the handler, fault = true) is filled, the handler woken.  The
     report does not use the handler's inbox.
   * restart (ipcx.rs:2308-2325): Task WRITE; the task must be fault-suspended (else Invalid); its fault slot is
     dropped, the suspension ends, the restart count rises, the task is woken.
   MODEL CHOICES: capability resolution is an input flag; the reply id is (caller, sequence number); [held] stands
   for "waiting for a reply, waiting on a notification, or fault-held"; TCB suspension, scheduling-context donation
   (sc_donate_pending), capability transfer (xfer, grant), the fast path (F14: a differential claim about the code,
   not this model), exit-time abort of calls and faults (forget_task_ipcx), timeout faults and the run queue are NOT
   modelled.  A Kill removes the faulted task's row only.
   SUPERSEDES (claims about the kernel's call / reply / fault): the Lean items (8) and the old Synthyrion_Ipc fault_op /
   restart_op; the older Isabelle theories are untouched.  This is a MODEL proof, not a refinement; the F14 fastpath
   sweeps and the F17 booted proofs are separate evidence. *)
theory Synthyrion_CallK
  imports Synthyrion_InboxK
begin

section \<open>State\<close>

datatype callst = CIdle | CWaiting | CDone nat

record slotr =
  srecv  :: nat
  sgrant :: bool
  sfault :: bool
  srep   :: bool
  sseq   :: nat

record ctk =
  cin    :: "dlv list"
  crun   :: bool
  ccall  :: callst
  cslot  :: "slotr option"
  cfault :: bool
  cwn    :: bool
  chand  :: "nat option"
  crest  :: nat
  cseq   :: nat

record cst =
  ct :: "nat => ctk option"

datatype cres = CInvalid | CDenied | CWouldBlock | COk | CKilled | CNotRunning | CEmpty
              | CCall nat nat nat | CFaultMsg nat | CDoneMsg nat

definition cheld :: "ctk => bool" where
  "cheld k == ccall k = CWaiting \<or> cwn k \<or> cfault k"

definition cidle :: "ctk => bool" where
  "cidle k == ccall k = CIdle \<and> \<not> cheld k"

definition modc :: "cst => nat => (ctk => ctk) => cst" where
  "modc s u f = s(| ct := (ct s)(u := map_option f (ct s u)) |)"

lemma ct_modc: "ct (modc s u f) t = (if t = u then map_option f (ct s u) else ct s t)" by (simp add: modc_def)
lemma dom_modc [simp]: "dom (ct (modc s u f)) = dom (ct s)" by (auto simp: modc_def dom_def)

definition cwake :: "ctk => ctk" where
  "cwake k = (if cheld k then k else k(| crun := True |))"

section \<open>Operations\<close>

definition call_k :: "cst => nat => nat => nat => bool => cres * cst" where
  "call_k s c t m g =
     (case (ct s c, ct s t) of
        (Some kc, Some kt) =>
          if \<not> cidle kc \<or> t = c then (CInvalid, s)
          else if INBOX_SLOTS <= length (cin kt) \<or> INBOX_CAP <= incoming (cin kt) then (CWouldBlock, s)
          else (COk, modc (modc s t (\<lambda>k. cwake (k(| cin := cin k @ [DCall c m] |)))) c
                       (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1,
                               cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |)))
      | _ => (CInvalid, s))"

definition reply_k :: "cst => nat => nat => nat => nat => bool => cres * cst" where
  "reply_k s who cl sq m capok =
     (if \<not> capok then (CDenied, s)
      else case ct s cl of
        None => (CInvalid, s)
      | Some kc =>
          (case cslot kc of
             None => (CInvalid, s)
           | Some sl =>
               if sseq sl \<noteq> sq then (CInvalid, s)
               else if srecv sl \<noteq> who then (CDenied, s)
               else (COk, modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |)
                                                      else k(| cslot := None, ccall := CDone m |))))))"

definition collect_k :: "cst => nat => cres * cst" where
  "collect_k s c =
     (case ct s c of
        Some k => (case ccall k of CDone m => (CDoneMsg m, modc s c (\<lambda>k. k(| ccall := CIdle |))) | _ => (CInvalid, s))
      | None => (CInvalid, s))"

definition pending_fault :: "cst => nat => nat => bool" where
  "pending_fault s who u == \<exists>k sl. ct s u = Some k \<and> cslot k = Some sl \<and> sfault sl \<and> \<not> srep sl \<and> srecv sl = who"

definition fid :: "cst => nat => nat" where
  "fid s u = (case ct s u of Some k => (case cslot k of Some sl => sseq sl * 4294967296 + u | None => 0) | None => 0)"

definition oldest_fault :: "cst => nat => nat => bool" where
  "oldest_fault s who ft == pending_fault s who ft \<and> (\<forall>u. pending_fault s who u \<longrightarrow> fid s ft <= fid s u)"

definition receive_k :: "cst => nat => nat => cres * cst" where
  "receive_k s who ft =
     (case ct s who of
        None => (CInvalid, s)
      | Some k =>
          if oldest_fault s who ft
          then (CFaultMsg ft, modc s ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |)))
          else (case cin k of
                  [] => (CEmpty, s)
                | DCall from msg # r =>
                    (case ct s from of
                       Some kf => (case cslot kf of
                                     Some sl => (CCall from msg (sseq sl), modc s who (\<lambda>k. k(| cin := r |)))
                                   | None => (CInvalid, s))
                     | None => (CInvalid, s))
                | _ => (CInvalid, s)))"

definition raise_fault_k :: "cst => nat => cres * cst" where
  "raise_fault_k s task =
     (case ct s task of
        None => (CNotRunning, s)
      | Some k =>
          if cheld k then (CNotRunning, s)
          else (case chand k of
                  Some h => if h \<in> dom (ct s) \<and> h \<noteq> task
                            then (COk, modc (modc s task (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1,
                                        cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |)))
                                     h cwake)
                            else (CKilled, s(| ct := (ct s)(task := None) |))
                | None => (CKilled, s(| ct := (ct s)(task := None) |))))"

definition restart_k :: "cst => nat => bool => cres * cst" where
  "restart_k s task wr =
     (if \<not> wr then (CDenied, s)
      else case ct s task of
        Some k => if \<not> cfault k then (CInvalid, s)
                  else (COk, modc s task (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None),
                                                            cfault := False, crest := crest k + 1 |))))
      | None => (CInvalid, s))"

section \<open>Invariant\<close>

definition row_ok :: "ctk => bool" where
  "row_ok k == (\<forall>sl. cslot k = Some sl \<longrightarrow> (sfault sl \<longrightarrow> cfault k) \<and> (\<not> sfault sl \<longrightarrow> ccall k = CWaiting) \<and> sseq sl <= cseq k)
     \<and> (ccall k = CWaiting \<longrightarrow> (\<exists>sl. cslot k = Some sl \<and> \<not> sfault sl))
     \<and> (cfault k \<longrightarrow> (\<exists>sl. cslot k = Some sl \<and> sfault sl))
     \<and> \<not> (ccall k = CWaiting \<and> cfault k)
     \<and> ((ccall k = CWaiting \<or> cfault k) \<longrightarrow> \<not> crun k \<and> \<not> cwn k)"

definition inv_c :: "cst => bool" where
  "inv_c s == \<forall>t k. ct s t = Some k \<longrightarrow> row_ok k"

lemma inv_cD: "inv_c s ==> ct s t = Some k ==> row_ok k" unfolding inv_c_def by blast
lemma inv_cI: "(\<And>t k. ct s t = Some k ==> row_ok k) ==> inv_c s" unfolding inv_c_def by blast

section \<open>Call\<close>

theorem call_refusals_change_nothing:
  "call_k s c t m g = (r, s') ==> r \<noteq> COk ==> s' = s"
  by (auto simp: call_k_def split: option.splits if_splits prod.splits)

theorem call_blocks_the_caller:
  assumes "call_k s c t m g = (COk, s')" "ct s c = Some kc"
  shows "\<exists>k'. ct s' c = Some k' \<and> ccall k' = CWaiting \<and> \<not> crun k' \<and> (\<exists>sl. cslot k' = Some sl \<and> srecv sl = t \<and> \<not> sfault sl \<and> sgrant sl = g)"
  using assms by (auto simp: call_k_def ct_modc cwake_def cheld_def split: option.splits if_splits prod.splits)

theorem call_queues_at_the_target_tail:
  assumes "call_k s c t m g = (COk, s')" "ct s t = Some kt"
  shows "\<exists>k'. ct s' t = Some k' \<and> cin k' = cin kt @ [DCall c m]"
  using assms by (auto simp: call_k_def ct_modc cwake_def cheld_def split: option.splits if_splits prod.splits)

theorem call_needs_an_idle_caller:
  "ct s c = Some kc ==> \<not> cidle kc ==> call_k s c t m g = (CInvalid, s)"
  by (auto simp: call_k_def split: option.splits)

theorem call_full_inbox_blocks_nothing:
  "ct s c = Some kc ==> ct s t = Some kt ==> cidle kc ==> t \<noteq> c ==> (INBOX_SLOTS <= length (cin kt) \<or> INBOX_CAP <= incoming (cin kt))
   ==> call_k s c t m g = (CWouldBlock, s)"
  by (simp add: call_k_def)

theorem call_integrity:
  "call_k s c t m g = (r, s') ==> {u. ct s' u \<noteq> ct s u} \<subseteq> {c, t}"
  by (auto simp: call_k_def ct_modc split: option.splits if_splits prod.splits)

section \<open>Reply\<close>

theorem reply_denied_without_a_reply_capability: "reply_k s who cl sq m False = (CDenied, s)" by (simp add: reply_k_def)

theorem reply_only_the_receiver_may_answer:
  assumes "ct s cl = Some kc" "cslot kc = Some sl" "sseq sl = sq" "srecv sl \<noteq> who"
  shows "reply_k s who cl sq m True = (CDenied, s)"
  using assms by (simp add: reply_k_def)

theorem reply_stale_id_is_invalid:
  assumes "ct s cl = Some kc" "cslot kc = Some sl" "sseq sl \<noteq> sq"
  shows "reply_k s who cl sq m True = (CInvalid, s)"
  using assms by (simp add: reply_k_def)

theorem reply_integrity: "reply_k s who cl sq m c = (r, s') ==> {u. ct s' u \<noteq> ct s u} \<subseteq> {cl}"
  by (auto simp: reply_k_def ct_modc split: option.splits if_splits prod.splits)

text \<open>ONE-SHOT: after a successful reply the slot is gone, so the same capability answers nothing.\<close>
theorem reply_is_one_shot:
  assumes "reply_k s who cl sq m True = (COk, s')"
  shows "\<exists>k. ct s' cl = Some k \<and> cslot k = None" "reply_k s' who cl sq m' True = (CInvalid, s')"
proof -
  from assms obtain kc sl where kc: "ct s cl = Some kc" and sl: "cslot kc = Some sl" and sqe: "sseq sl = sq" and rc: "srecv sl = who"
    by (auto simp: reply_k_def split: option.splits if_splits)
  have e: "s' = modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))"
    using assms kc sl sqe rc by (simp add: reply_k_def)
  have c': "ct s' cl = Some (cwake (if sfault sl then kc(| cslot := None, cfault := False |) else kc(| cslot := None, ccall := CDone m |)))"
    using e kc by (simp add: ct_modc)
  then show "\<exists>k. ct s' cl = Some k \<and> cslot k = None" by (cases "sfault sl") (auto simp: cwake_def)
  show "reply_k s' who cl sq m' True = (CInvalid, s')"
    using c' by (cases "sfault sl") (auto simp: reply_k_def cwake_def)
qed

text \<open>A reply to a call completes it: the caller holds the result and is woken.\<close>
theorem reply_completes_the_call:
  assumes I: "inv_c s" and "ct s cl = Some kc" "cslot kc = Some sl" "\<not> sfault sl" "sseq sl = sq" "srecv sl = who" "reply_k s who cl sq m True = (r, s')"
  shows "r = COk \<and> (\<exists>k'. ct s' cl = Some k' \<and> ccall k' = CDone m \<and> crun k')"
proof -
  have ro: "row_ok kc" by (rule inv_cD[OF I assms(2)])
  have "ccall kc = CWaiting" using ro assms(3,4) by (auto simp: row_ok_def)
  then have "\<not> cwn kc" "\<not> cfault kc" using ro by (auto simp: row_ok_def)
  then show ?thesis using assms by (auto simp: reply_k_def ct_modc cwake_def cheld_def)
qed

text \<open>A reply to a fault report resumes the faulted task.\<close>
theorem reply_resumes_the_faulted_task:
  assumes I: "inv_c s" and "ct s cl = Some kc" "cslot kc = Some sl" "sfault sl" "sseq sl = sq" "srecv sl = who" "reply_k s who cl sq m True = (r, s')"
  shows "r = COk \<and> (\<exists>k'. ct s' cl = Some k' \<and> \<not> cfault k' \<and> crun k')"
proof -
  have ro: "row_ok kc" by (rule inv_cD[OF I assms(2)])
  have "cfault kc" using ro assms(3,4) by (auto simp: row_ok_def)
  then have "ccall kc \<noteq> CWaiting" "\<not> cwn kc" using ro by (auto simp: row_ok_def)
  then show ?thesis using assms by (auto simp: reply_k_def ct_modc cwake_def cheld_def)
qed

section \<open>Fault and restart\<close>

theorem fault_without_a_handler_kills:
  assumes "ct s task = Some k" "\<not> cheld k" "chand k = None"
  shows "raise_fault_k s task = (CKilled, s(| ct := (ct s)(task := None) |))"
  using assms by (simp add: raise_fault_k_def)

theorem fault_of_a_held_task_is_not_running: "ct s task = Some k ==> cheld k ==> raise_fault_k s task = (CNotRunning, s)"
  by (simp add: raise_fault_k_def)

theorem fault_suspends_and_reports:
  assumes "ct s task = Some k" "\<not> cheld k" "chand k = Some h" "h \<in> dom (ct s)" "h \<noteq> task" "raise_fault_k s task = (r, s')"
  shows "r = COk \<and> (\<exists>k'. ct s' task = Some k' \<and> cfault k' \<and> \<not> crun k'
          \<and> (\<exists>sl. cslot k' = Some sl \<and> sfault sl \<and> srecv sl = h \<and> \<not> srep sl))"
  using assms by (auto simp: raise_fault_k_def ct_modc cwake_def)

text \<open>The report does NOT use the handler's inbox (ipcx.rs:2272-2285): a full inbox cannot make another task's fault fail.\<close>
theorem fault_report_leaves_the_handler_inbox_alone:
  assumes "ct s task = Some k" "ct s h = Some kh" "\<not> cheld k" "chand k = Some h" "h \<noteq> task" "raise_fault_k s task = (r, s')"
  shows "\<exists>k'. ct s' h = Some k' \<and> cin k' = cin kh"
  using assms by (auto simp: raise_fault_k_def ct_modc cwake_def dom_def)

theorem fault_integrity: "raise_fault_k s task = (r, s') ==> {u. ct s' u \<noteq> ct s u} \<subseteq> {task} \<union> (case ct s task of Some k => (case chand k of Some h => {h} | None => {}) | None => {})"
  by (auto simp: raise_fault_k_def ct_modc split: option.splits if_splits prod.splits)

theorem restart_needs_write: "restart_k s task False = (CDenied, s)" by (simp add: restart_k_def)
theorem restart_of_an_unfaulted_task_is_invalid: "ct s task = Some k ==> \<not> cfault k ==> restart_k s task True = (CInvalid, s)"
  by (simp add: restart_k_def)

theorem restart_ends_the_suspension:
  assumes "ct s task = Some k" "cfault k" "restart_k s task True = (r, s')"
  shows "r = COk \<and> (\<exists>k'. ct s' task = Some k' \<and> \<not> cfault k' \<and> crest k' = crest k + 1
         \<and> (\<forall>sl. cslot k' = Some sl \<longrightarrow> \<not> sfault sl))"
  using assms by (auto simp: restart_k_def ct_modc cwake_def split: option.splits)

theorem restart_integrity: "restart_k s task wr = (r, s') ==> {u. ct s' u \<noteq> ct s u} \<subseteq> {task}"
  by (auto simp: restart_k_def ct_modc split: option.splits if_splits)

section \<open>Receive\<close>

text \<open>An unread fault report for the handler comes before the inbox (ipcx.rs:1099-1108), and reading it marks it read.\<close>
theorem receive_serves_a_fault_first:
  assumes "ct s who = Some k" "oldest_fault s who ft" "receive_k s who ft = (r, s')"
  shows "r = CFaultMsg ft \<and> (\<exists>kf. ct s' ft = Some kf \<and> (\<forall>sl. cslot kf = Some sl \<longrightarrow> srep sl))"
  using assms by (auto simp: receive_k_def ct_modc oldest_fault_def pending_fault_def split: option.splits)

theorem receive_pops_a_call_in_order:
  assumes "ct s who = Some k" "\<not> oldest_fault s who ft" "cin k = DCall from msg # r'" "ct s from = Some kf" "cslot kf = Some sl"
          "receive_k s who ft = (r, s')"
  shows "r = CCall from msg (sseq sl) \<and> (\<exists>k'. ct s' who = Some k' \<and> cin k' = r')"
  using assms by (auto simp: receive_k_def ct_modc)

theorem receive_empty_changes_nothing: "ct s who = Some k ==> \<not> oldest_fault s who ft ==> cin k = [] ==> receive_k s who ft = (CEmpty, s)"
  by (simp add: receive_k_def)

section \<open>Preservation of the invariant\<close>

lemma row_ok_cwake: "row_ok k ==> row_ok (cwake k)"
  by (auto simp: row_ok_def cwake_def cheld_def)

theorem call_inv:
  assumes I: "inv_c s" and C: "call_k s c t m g = (r, s')"
  shows "inv_c s'"
proof (cases "r = COk")
  case False then have "s' = s" using C call_refusals_change_nothing by blast
  with I show ?thesis by simp
next
  case True
  from C True obtain kc kt where kc: "ct s c = Some kc" and kt: "ct s t = Some kt" and idle: "cidle kc" and tc: "t \<noteq> c"
    by (auto simp: call_k_def split: option.splits if_splits prod.splits)
  have e: "s' = modc (modc s t (\<lambda>k. cwake (k(| cin := cin k @ [DCall c m] |)))) c
                 (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1,
                         cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |))"
    using C True kc kt idle tc by (auto simp: call_k_def split: if_splits)
  show ?thesis
  proof (rule inv_cI)
    fix u k assume H: "ct s' u = Some k"
    show "row_ok k"
    proof (cases "u = c")
      case True2: True
      then have kk: "k = (kc(| ccall := CWaiting, crun := False, cseq := cseq kc + 1,
                  cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq kc + 1 |) |))"
        using H e kc tc by (simp add: ct_modc)
      have "\<not> cfault kc" "\<not> cwn kc" using idle by (simp_all add: cidle_def cheld_def)
      then show ?thesis using kk by (simp add: row_ok_def)
    next
      case False2: False
      show ?thesis
      proof (cases "u = t")
        case True3: True
        then have "k = cwake (kt(| cin := cin kt @ [DCall c m] |))" using H e False2 kt by (simp add: ct_modc)
        moreover have "row_ok (kt(| cin := cin kt @ [DCall c m] |))" using inv_cD[OF I kt] by (simp add: row_ok_def)
        ultimately show ?thesis using row_ok_cwake by simp
      next
        case False3: False
        then have "ct s u = Some k" using H e False2 by (simp add: ct_modc)
        then show ?thesis using inv_cD[OF I] by blast
      qed
    qed
  qed
qed

theorem reply_inv:
  assumes I: "inv_c s" and R: "reply_k s who cl sq m c = (r, s')"
  shows "inv_c s'"
proof (cases "r = COk")
  case False
  then have "s' = s" using R by (auto simp: reply_k_def split: option.splits if_splits prod.splits)
  with I show ?thesis by simp
next
  case True
  from R True obtain kc sl where kc: "ct s cl = Some kc" and sl: "cslot kc = Some sl"
    by (auto simp: reply_k_def split: option.splits if_splits prod.splits)
  have e: "s' = modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))"
    using R True kc sl by (auto simp: reply_k_def split: if_splits)
  have ro: "row_ok kc" by (rule inv_cD[OF I kc])
  show ?thesis
  proof (rule inv_cI)
    fix u k assume H: "ct s' u = Some k"
    show "row_ok k"
    proof (cases "u = cl")
      case True2: True
      have "row_ok (if sfault sl then kc(| cslot := None, cfault := False |) else kc(| cslot := None, ccall := CDone m |))"
        using ro sl by (cases "sfault sl") (auto simp: row_ok_def)
      then have "row_ok (cwake (if sfault sl then kc(| cslot := None, cfault := False |) else kc(| cslot := None, ccall := CDone m |)))"
        by (rule row_ok_cwake)
      moreover have "k = cwake (if sfault sl then kc(| cslot := None, cfault := False |) else kc(| cslot := None, ccall := CDone m |))"
        using H e True2 kc by (simp add: ct_modc)
      ultimately show ?thesis by simp
    next
      case False2: False
      then have "ct s u = Some k" using H e by (simp add: ct_modc)
      then show ?thesis using inv_cD[OF I] by blast
    qed
  qed
qed

theorem restart_inv:
  assumes I: "inv_c s" and R: "restart_k s task wr = (r, s')"
  shows "inv_c s'"
proof (cases "r = COk")
  case False
  then have "s' = s" using R by (auto simp: restart_k_def split: option.splits if_splits)
  with I show ?thesis by simp
next
  case True
  from R True obtain k0 where k0: "ct s task = Some k0" and f0: "cfault k0"
    by (auto simp: restart_k_def split: option.splits if_splits)
  have e: "s' = modc s task (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None),
                                                    cfault := False, crest := crest k + 1 |)))"
    using R True k0 f0 by (auto simp: restart_k_def split: if_splits)
  have ro: "row_ok k0" by (rule inv_cD[OF I k0])
  from ro f0 obtain sl where sl: "cslot k0 = Some sl" "sfault sl" by (auto simp: row_ok_def)
  have nw: "ccall k0 \<noteq> CWaiting" using ro f0 by (auto simp: row_ok_def)
  show ?thesis
  proof (rule inv_cI)
    fix u k assume H: "ct s' u = Some k"
    show "row_ok k"
    proof (cases "u = task")
      case True2: True
      have "row_ok (k0(| cslot := None, cfault := False, crest := crest k0 + 1 |))" using ro nw by (auto simp: row_ok_def)
      then have "row_ok (cwake (k0(| cslot := None, cfault := False, crest := crest k0 + 1 |)))" by (rule row_ok_cwake)
      moreover have "k = cwake (k0(| cslot := None, cfault := False, crest := crest k0 + 1 |))"
        using H e True2 k0 sl by (simp add: ct_modc)
      ultimately show ?thesis by simp
    next
      case False2: False
      then have "ct s u = Some k" using H e by (simp add: ct_modc)
      then show ?thesis using inv_cD[OF I] by blast
    qed
  qed
qed

theorem fault_inv:
  assumes I: "inv_c s" and F: "raise_fault_k s task = (r, s')"
  shows "inv_c s'"
proof (cases "r = COk")
  case True
  from F True obtain k h where k: "ct s task = Some k" and nh: "\<not> cheld k" and hh: "chand k = Some h" and hd: "h \<in> dom (ct s)" and hne: "h \<noteq> task"
    by (auto simp: raise_fault_k_def split: option.splits if_splits)
  have e: "s' = modc (modc s task (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1,
                    cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake"
    using F True k nh hh hd hne by (auto simp: raise_fault_k_def)
  have ro: "row_ok k" by (rule inv_cD[OF I k])
  have nc: "ccall k \<noteq> CWaiting" "\<not> cwn k" "\<not> cfault k" using nh by (auto simp: cheld_def)
  show ?thesis
  proof (rule inv_cI)
    fix u kk assume H: "ct s' u = Some kk"
    show "row_ok kk"
    proof (cases "u = h")
      case True2: True
      then obtain kh where kh: "ct s h = Some kh" using hd by auto
      have "kk = cwake kh" using H e True2 hne kh by (simp add: ct_modc)
      then show ?thesis using row_ok_cwake[OF inv_cD[OF I kh]] by simp
    next
      case False2: False
      show ?thesis
      proof (cases "u = task")
        case True3: True
        have "kk = k(| cfault := True, crun := False, cseq := cseq k + 1,
                    cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |)"
          using H e True3 False2 k by (simp add: ct_modc)
        then show ?thesis using ro nc by (simp add: row_ok_def)
      next
        case False3: False
        then have "ct s u = Some kk" using H e False2 by (simp add: ct_modc)
        then show ?thesis using inv_cD[OF I] by blast
      qed
    qed
  qed
next
  case False
  show ?thesis
  proof (cases "r = CKilled")
    case True
    then have e: "s' = s(| ct := (ct s)(task := None) |)" using F by (auto simp: raise_fault_k_def split: option.splits if_splits)
    show ?thesis
    proof (rule inv_cI)
      fix u k assume "ct s' u = Some k"
      then have "ct s u = Some k" using e by (auto split: if_splits)
      then show "row_ok k" using inv_cD[OF I] by blast
    qed
  next
    case False2: False
    have "s' = s" using F False False2 by (auto simp: raise_fault_k_def split: option.splits if_splits)
    with I show ?thesis by simp
  qed
qed

theorem collect_inv:
  assumes I: "inv_c s" and C: "collect_k s c = (r, s')"
  shows "inv_c s'"
proof (cases "r = CInvalid")
  case True then have "s' = s" using C by (auto simp: collect_k_def split: option.splits callst.splits)
  with I show ?thesis by simp
next
  case False
  from C False obtain k m where k: "ct s c = Some k" and cm: "ccall k = CDone m"
    by (auto simp: collect_k_def split: option.splits callst.splits)
  have e: "s' = modc s c (\<lambda>k. k(| ccall := CIdle |))" using C k cm by (simp add: collect_k_def)
  have ro: "row_ok k" by (rule inv_cD[OF I k])
  show ?thesis
  proof (rule inv_cI)
    fix u kk assume H: "ct s' u = Some kk"
    show "row_ok kk"
    proof (cases "u = c")
      case True
      then have "kk = k(| ccall := CIdle |)" using H e k by (simp add: ct_modc)
      then show ?thesis using ro cm by (auto simp: row_ok_def)
    next
      case False then have "ct s u = Some kk" using H e by (simp add: ct_modc)
      then show ?thesis using inv_cD[OF I] by blast
    qed
  qed
qed

lemma row_ok_srep: assumes "row_ok k" "cslot k = Some sl" shows "row_ok (k(| cslot := Some (sl(| srep := True |)) |))"
proof -
  define k' where "k' = k(| cslot := Some (sl(| srep := True |)) |)"
  have e1: "ccall k' = ccall k" "cfault k' = cfault k" "crun k' = crun k" "cwn k' = cwn k" "cseq k' = cseq k"
           "cslot k' = Some (sl(| srep := True |))" by (simp_all add: k'_def)
  note r = assms(1)[unfolded row_ok_def]
  have r1: "(sfault sl \<longrightarrow> cfault k) \<and> (\<not> sfault sl \<longrightarrow> ccall k = CWaiting) \<and> sseq sl <= cseq k"
    using conjunct1[OF r] assms(2) by blast
  have r2: "ccall k = CWaiting \<longrightarrow> (\<exists>sl2. cslot k = Some sl2 \<and> \<not> sfault sl2)" using conjunct1[OF conjunct2[OF r]] .
  have r3: "cfault k \<longrightarrow> (\<exists>sl2. cslot k = Some sl2 \<and> sfault sl2)" using conjunct1[OF conjunct2[OF conjunct2[OF r]]] .
  have r4: "\<not> (ccall k = CWaiting \<and> cfault k)" using conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF r]]]] .
  have r5: "(ccall k = CWaiting \<or> cfault k) \<longrightarrow> \<not> crun k \<and> \<not> cwn k" using conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF r]]]] .
  have f1: "sfault (sl(| srep := True |)) = sfault sl" and f2: "sseq (sl(| srep := True |)) = sseq sl" by simp_all
  have n1: "\<forall>sl'. cslot k' = Some sl' \<longrightarrow> (sfault sl' \<longrightarrow> cfault k') \<and> (\<not> sfault sl' \<longrightarrow> ccall k' = CWaiting) \<and> sseq sl' <= cseq k'"
    using r1 f1 f2 e1 by auto
  have n2: "ccall k' = CWaiting \<longrightarrow> (\<exists>sl2. cslot k' = Some sl2 \<and> \<not> sfault sl2)"
  proof
    assume w: "ccall k' = CWaiting"
    then have "ccall k = CWaiting" using e1 by simp
    from r2[rule_format, OF this] obtain sl2 where "cslot k = Some sl2" "\<not> sfault sl2" by blast
    then have "sl2 = sl" "\<not> sfault sl" using assms(2) by simp_all
    then show "\<exists>sl2. cslot k' = Some sl2 \<and> \<not> sfault sl2" using f1 e1 by auto
  qed
  have n3: "cfault k' \<longrightarrow> (\<exists>sl2. cslot k' = Some sl2 \<and> sfault sl2)"
  proof
    assume w: "cfault k'"
    then have "cfault k" using e1 by simp
    from r3[rule_format, OF this] obtain sl2 where "cslot k = Some sl2" "sfault sl2" by blast
    then have "sl2 = sl" "sfault sl" using assms(2) by simp_all
    then show "\<exists>sl2. cslot k' = Some sl2 \<and> sfault sl2" using f1 e1 by auto
  qed
  have n4: "\<not> (ccall k' = CWaiting \<and> cfault k')" using r4 e1 by simp
  have n5: "(ccall k' = CWaiting \<or> cfault k') \<longrightarrow> \<not> crun k' \<and> \<not> cwn k'" using r5 e1 by simp
  have "row_ok k'" unfolding row_ok_def using n1 n2 n3 n4 n5 by blast
  then show ?thesis by (simp add: k'_def)
qed

theorem receive_inv:
  assumes I: "inv_c s" and R: "receive_k s who ft = (r, s')"
  shows "inv_c s'"
proof (cases "oldest_fault s who ft")
  case True
  show ?thesis
  proof (cases "ct s who = None")
    case True2: True
    then have "s' = s" using R by (simp add: receive_k_def)
    with I show ?thesis by simp
  next
    case False2: False
    then obtain k where k: "ct s who = Some k" by auto
    from True obtain kf sl where kf: "ct s ft = Some kf" and sl: "cslot kf = Some sl"
    by (auto simp: oldest_fault_def pending_fault_def)
  have e: "s' = modc s ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))"
    using R True k by (simp add: receive_k_def)
  have ro: "row_ok kf" by (rule inv_cD[OF I kf])
  show ?thesis
  proof (rule inv_cI)
    fix u kk assume H: "ct s' u = Some kk"
    show "row_ok kk"
    proof (cases "u = ft")
      case True2: True
      then have "kk = kf(| cslot := Some (sl(| srep := True |)) |)" using H e kf sl by (simp add: ct_modc)
      then show ?thesis using row_ok_srep[OF ro sl] by simp
    next
      case False2: False
      then have "ct s u = Some kk" using H e by (simp add: ct_modc)
      then show ?thesis using inv_cD[OF I] by blast
    qed
  qed
  qed
next
  case False
  show ?thesis
  proof (cases "ct s who")
    case None then have "s' = s" using R by (simp add: receive_k_def)
    with I show ?thesis by simp
  next
    case (Some k)
    show ?thesis
    proof (cases "cin k")
      case Nil then have "s' = s" using R Some False by (simp add: receive_k_def)
      with I show ?thesis by simp
    next
      case (Cons d rest)
      show ?thesis
      proof (cases d)
        case (DCall frm msg)
        show ?thesis
        proof (cases "ct s frm")
          case None then have "s' = s" using R Some False Cons DCall by (simp add: receive_k_def)
          with I show ?thesis by simp
        next
          case (Some kf)
          from Some have kfe: "ct s frm = Some kf" .
          show ?thesis
          proof (cases "cslot kf")
            case None2: None then have "s' = s" using R False Cons DCall kfe \<open>ct s who = Some k\<close> by (simp add: receive_k_def)
            with I show ?thesis by simp
          next
            case (Some sl)
            have e: "s' = modc s who (\<lambda>k. k(| cin := rest |))"
              using R \<open>ct s who = Some k\<close> False Cons DCall kfe Some by (simp add: receive_k_def)
            show ?thesis
            proof (rule inv_cI)
              fix u kk assume H: "ct s' u = Some kk"
              show "row_ok kk"
              proof (cases "u = who")
                case True
                then have "kk = k(| cin := rest |)" using H e \<open>ct s who = Some k\<close> by (simp add: ct_modc)
                then show ?thesis using inv_cD[OF I \<open>ct s who = Some k\<close>] by (simp add: row_ok_def)
              next
                case False2: False
                then have "ct s u = Some kk" using H e by (simp add: ct_modc)
                then show ?thesis using inv_cD[OF I] by blast
              qed
            qed
          qed
        qed
      next
        case (DMsg a b) then have "s' = s" using R Some False Cons by (simp add: receive_k_def)
        with I show ?thesis by simp
      next
        case (DBadged a b c) then have "s' = s" using R Some False Cons by (simp add: receive_k_def)
        with I show ?thesis by simp
      next
        case (DBounce a) then have "s' = s" using R Some False Cons by (simp add: receive_k_def)
        with I show ?thesis by simp
      qed
    qed
  qed
qed

end

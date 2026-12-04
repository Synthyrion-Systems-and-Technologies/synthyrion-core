(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: NON-INTERFERENCE of CALL / REPLY / FAULT (PROOF-CSPACE-2 taking over PROOF-ISABELLE's order 3).  Over Synthyrion_CallK (call_k, reply_k, collect_k, raise_fault_k,
   restart_k, receive_k; ipcx.rs:832, 1025, 1087, 2258, 2308), with the unwinding theorem of Synthyrion_NIK.  The older Synthyrion_NIK / Synthyrion_NINtfnK / Synthyrion_NICompK theorems are about other state
   and are NOT touched; this theorem is about the call / reply / fault state only (see NOT COVERED).

   THE POLICY.  Tasks carry a domain [dm]; [flow] is reflexive and transitive.  Authorities (flags the kernel checked before the operation ran): [ep a t] (Endpoint WRITE: call_to,
   ipcx.rs:832), [rs r t] (Task WRITE over t: restart_task, ipcx.rs:2308); the fault handler of a task is its row's chand (set_fault_handler needs Task WRITE and Endpoint WRITE,
   ipcx.rs:2214-2229).  Each gives flow BOTH WAYS between the two domains: a call blocks the caller on the callee's answer and the callee's inbox state decides whether the call is
   refused; a fault suspends the task on its handler; a restart reads whether the task is suspended.  An action whose authority flag is not set is the identity (the kernel refuses
   it before the model runs); a reply and a receive carry no flag: their authority is the SLOT and the INBOX, kept by the invariant.
   INVARIANT (cinvc): the call / fault invariant inv_c of Synthyrion_CallK, and every row is [rauth]: the receiver of its reply slot is a task the owner is authorised with (a slot is
   created only by an authorised call, or by a fault to the task's own handler), every Call waiting in its inbox came from a task it is authorised with (queued only by an authorised
   call), and its fault handler is a task it is authorised with (the handler is fixed by the setup: the operations never change chand).  The invariant is kept by every action.
   WHAT IS PROVED (instance nic_unwinding): for any run of call / reply / collect / fault / restart / receive actions, from two states that agree on every domain that may flow to u
   (and satisfy cinvc), the rows of the tasks of domain u after the run equal the rows after running only the actions of domains that may flow to u (cn_noninterference).
   The three facts it rests on: invariant preservation (cstep_inv), local respect (cstep_local_respect: an action whose domain cannot flow to u changes no row of u), step
   consistency (cstep_step_consistency).  A fault is attributed to the faulting task's own domain (the hardware event is the task's own).  A reply that reaches a task that is not
   the slot's caller is impossible (reply_stranger_noop: a reply by a task its domain cannot flow from, to a caller whose domain cannot flow to it, is the identity in every
   state of the invariant).  A receive's choice among several unread fault reports is the oldest, a function of the slots whose receiver is the receiver, all of whose owners are
   authorised with it (oldest_eq).
   PLANTS (sessions SYNTHYRION_Plants_ConvictNICallK, SYNTHYRION_Plant_NICallKStrangerReply_Attempt, SYNTHYRION_Plant_NICallKFaultElsewhere_Attempt, SYNTHYRION_Plant_NICallKUnguardedCall_Attempt): a reply that
   does not check the slot's receiver changes the row of a task outside the policy; a fault report delivered to a task that is not the handler does the same; a call without the
   endpoint authority does the same.  Each is convicted on a concrete state (local respect is false for it) and the attempt to prove the real local respect for it must FAIL.
   NOT COVERED: capability transfer and the GRANT right, scheduling-context donation, exit-time abort of calls and faults, timeout faults, TCB suspension, the interaction with
   send / receive / signal / wait in one state (Synthyrion_ComposeK composes those separately), IRQ (the follow-up unit), timing channels, any refinement.  Model proof. *)
theory Synthyrion_NICallK
  imports SYNTHYRION_InboxK.Synthyrion_CallK SYNTHYRION_InboxK.Synthyrion_NIK
begin

section \<open>Row-level facts about the operations\<close>

lemma changed_sub: "{u. ct s' u \<noteq> ct s u} \<subseteq> S ==> u \<notin> S ==> ct s' u = ct s u"
  by blast

lemma call_cases:
  "snd (call_k s c t m g) = s \<or>
   (\<exists>kc kt. ct s c = Some kc \<and> ct s t = Some kt \<and> t \<noteq> c \<and>
     snd (call_k s c t m g) = modc (modc s t (\<lambda>k. cwake (k(| cin := cin k @ [DCall c m] |)))) c
        (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1,
                cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |)))"
  by (auto simp: call_k_def split: option.splits if_splits prod.splits)

lemma call_det:
  assumes "ct s c = ct s2 c" "ct s t = ct s2 t" "u = c \<or> u = t"
  shows "ct (snd (call_k s c t m g)) u = ct (snd (call_k s2 c t m g)) u"
  using assms by (auto simp: call_k_def ct_modc split: option.splits if_splits)

lemma reply_cases:
  "snd (reply_k s w cl sq m True) = s \<or>
   (\<exists>kc sl. ct s cl = Some kc \<and> cslot kc = Some sl \<and> sseq sl = sq \<and> srecv sl = w \<and>
     snd (reply_k s w cl sq m True) = modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |)
                                                       else k(| cslot := None, ccall := CDone m |))))"
  by (auto simp: reply_k_def split: option.splits if_splits prod.splits)

lemma reply_det:
  assumes "ct s cl = ct s2 cl"
  shows "ct (snd (reply_k s w cl sq m True)) cl = ct (snd (reply_k s2 w cl sq m True)) cl"
  using assms by (auto simp: reply_k_def ct_modc split: option.splits if_splits)

lemma collect_cases:
  "snd (collect_k s c) = s \<or>
   (\<exists>k m. ct s c = Some k \<and> ccall k = CDone m \<and> snd (collect_k s c) = modc s c (\<lambda>k. k(| ccall := CIdle |)))"
  by (auto simp: collect_k_def split: option.splits callst.splits)

lemma collect_det:
  assumes "ct s c = ct s2 c"
  shows "ct (snd (collect_k s c)) c = ct (snd (collect_k s2 c)) c"
  using assms by (auto simp: collect_k_def ct_modc split: option.splits callst.splits)

lemma collect_integrity: "{u. ct (snd (collect_k s c)) u \<noteq> ct s u} \<subseteq> {c}"
  by (auto simp: collect_k_def ct_modc split: option.splits callst.splits)

lemma fault_cases:
  "snd (raise_fault_k s task) = s \<or>
   (\<exists>k. ct s task = Some k \<and> \<not> cheld k \<and>
      (chand k = None \<or> (\<exists>h. chand k = Some h \<and> \<not> (h \<in> dom (ct s) \<and> h \<noteq> task))) \<and>
      snd (raise_fault_k s task) = s(| ct := (ct s)(task := None) |)) \<or>
   (\<exists>k h. ct s task = Some k \<and> \<not> cheld k \<and> chand k = Some h \<and> h \<in> dom (ct s) \<and> h \<noteq> task \<and>
      snd (raise_fault_k s task) =
        modc (modc s task (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1,
                  cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake)"
  by (auto simp: raise_fault_k_def split: option.splits if_splits prod.splits)

lemma fault_det:
  assumes "ct s task = ct s2 task" "\<And>h. chand' = Some h ==> ct s h = ct s2 h"
          "ct s task = Some k" "chand k = chand'" "u = task \<or> chand' = Some u"
  shows "ct (snd (raise_fault_k s task)) u = ct (snd (raise_fault_k s2 task)) u"
proof -
  have c2: "ct s2 task = Some k" using assms(1,3) by simp
  show ?thesis
  proof (cases chand')
    case None
    have ut: "u = task" using assms(5) None by simp
    with assms(3,4) c2 None show ?thesis by (simp add: raise_fault_k_def)
  next
    case (Some h)
    have hh: "ct s h = ct s2 h" using assms(2) Some by blast
    have dd: "(h \<in> dom (ct s)) = (h \<in> dom (ct s2))" using hh by (auto simp: dom_def)
    show ?thesis using assms(3,4,5) c2 Some hh dd
      by (auto simp: raise_fault_k_def ct_modc dom_def cwake_def split: if_splits)
  qed
qed

lemma restart_cases:
  "snd (restart_k s task True) = s \<or>
   (\<exists>k. ct s task = Some k \<and> cfault k \<and> snd (restart_k s task True) =
      modc s task (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None),
                                 cfault := False, crest := crest k + 1 |))))"
  by (auto simp: restart_k_def split: option.splits if_splits)

lemma restart_det:
  assumes "ct s task = ct s2 task"
  shows "ct (snd (restart_k s task True)) task = ct (snd (restart_k s2 task True)) task"
  using assms by (auto simp: restart_k_def ct_modc split: option.splits if_splits)

lemma receive_cases:
  "snd (receive_k s who ft) = s \<or>
   (\<exists>k. ct s who = Some k \<and> oldest_fault s who ft \<and>
      snd (receive_k s who ft) = modc s ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))) \<or>
   (\<exists>k fr msg r kf sl. ct s who = Some k \<and> \<not> oldest_fault s who ft \<and> cin k = DCall fr msg # r \<and>
      ct s fr = Some kf \<and> cslot kf = Some sl \<and> snd (receive_k s who ft) = modc s who (\<lambda>k. k(| cin := r |)))"
  by (auto simp: receive_k_def split: option.splits list.splits dlv.splits if_splits)

section \<open>The instance\<close>

datatype cact = ACall nat nat nat bool | AReply nat nat nat nat | ACollect nat | AFault nat | ARestart nat nat | ARecv nat nat

locale nic_policy =
  fixes dm :: "nat => 'd" and flow :: "'d => 'd => bool" and ep :: "nat => nat => bool" and rs :: "nat => nat => bool"
  assumes flow_refl: "flow d d"
    and flow_trans: "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3"
    and ep_flow: "ep a t ==> flow (dm a) (dm t) \<and> flow (dm t) (dm a)"
    and rs_flow: "rs r t ==> flow (dm r) (dm t) \<and> flow (dm t) (dm r)"
begin

definition auth :: "nat => nat => bool" where
  "auth a b == flow (dm a) (dm b) \<and> flow (dm b) (dm a)"

lemma auth_sym: "auth a b ==> auth b a" by (simp add: auth_def)
lemma auth_ep: "ep a t ==> auth a t" using ep_flow by (simp add: auth_def)
lemma auth_rs: "rs a t ==> auth a t" using rs_flow by (simp add: auth_def)

definition rauth :: "nat => ctk => bool" where
  "rauth u k == (\<forall>sl. cslot k = Some sl \<longrightarrow> auth u (srecv sl))
              \<and> (\<forall>f m. DCall f m \<in> set (cin k) \<longrightarrow> auth f u)
              \<and> (\<forall>h. chand k = Some h \<longrightarrow> auth u h)"

definition cinvc :: "cst => bool" where
  "cinvc s == inv_c s \<and> (\<forall>u k. ct s u = Some k \<longrightarrow> rauth u k)"

lemma cinvcD1: "cinvc s ==> inv_c s" unfolding cinvc_def by blast
lemma cinvcD2: "cinvc s ==> ct s u = Some k ==> rauth u k" unfolding cinvc_def by blast

fun cactor :: "cact => nat" where
  "cactor (ACall c t m g) = c"
| "cactor (AReply w cl sq m) = w"
| "cactor (ACollect c) = c"
| "cactor (AFault t) = t"
| "cactor (ARestart r t) = r"
| "cactor (ARecv w ft) = w"

fun cstep :: "cst => cact => cst" where
  "cstep s (ACall c t m g) = (if ep c t then snd (call_k s c t m g) else s)"
| "cstep s (AReply w cl sq m) = snd (reply_k s w cl sq m True)"
| "cstep s (ACollect c) = snd (collect_k s c)"
| "cstep s (AFault t) = snd (raise_fault_k s t)"
| "cstep s (ARestart r t) = (if rs r t then snd (restart_k s t True) else s)"
| "cstep s (ARecv w ft) = snd (receive_k s w ft)"

definition ceqv :: "'d => cst => cst => bool" where
  "ceqv D s t == \<forall>u. dm u = D \<longrightarrow> ct s u = ct t u"

lemma rows_consistent:
  assumes "ceqv D s t" "{u. ct s' u \<noteq> ct s u} \<subseteq> S" "{u. ct t' u \<noteq> ct t u} \<subseteq> S"
          "\<And>u. u \<in> S ==> dm u = D ==> ct s' u = ct t' u"
  shows "ceqv D s' t'"
  unfolding ceqv_def
proof (intro allI impI)
  fix u assume du: "dm u = D"
  show "ct s' u = ct t' u"
  proof (cases "u \<in> S")
    case True then show ?thesis using assms(4) du by blast
  next
    case False
    then have "ct s' u = ct s u" "ct t' u = ct t u" using assms(2,3) by blast+
    moreover have "ct s u = ct t u" using assms(1) du by (simp add: ceqv_def)
    ultimately show ?thesis by simp
  qed
qed

lemma rows_respect:
  assumes "{u. ct s' u \<noteq> ct s u} \<subseteq> S" "\<And>u. u \<in> S ==> dm u \<noteq> D"
  shows "ceqv D s s'"
  unfolding ceqv_def
proof (intro allI impI)
  fix u assume du: "dm u = D"
  have "u \<notin> S" using assms(2) du by blast
  then have "ct s' u = ct s u" using assms(1) by blast
  then show "ct s u = ct s' u" by simp
qed

section \<open>The invariant is kept by every action\<close>

lemma rauth_cwake: "rauth u k ==> rauth u (cwake k)"
  by (auto simp: rauth_def cwake_def)

lemma call_rauth:
  assumes R: "\<forall>u k. ct s u = Some k \<longrightarrow> rauth u k" and A: "auth c t"
  shows "\<forall>u k. ct (snd (call_k s c t m g)) u = Some k \<longrightarrow> rauth u k"
proof (intro allI impI)
  fix u k assume H: "ct (snd (call_k s c t m g)) u = Some k"
  from call_cases[of s c t m g] show "rauth u k"
  proof
    assume "snd (call_k s c t m g) = s" then show ?thesis using H R by simp
  next
    assume "\<exists>kc kt. ct s c = Some kc \<and> ct s t = Some kt \<and> t \<noteq> c \<and> snd (call_k s c t m g) = modc (modc s t (\<lambda>k. cwake (k(| cin := cin k @ [DCall c m] |)))) c
        (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |))"
    then obtain kc kt where kc: "ct s c = Some kc" and kt: "ct s t = Some kt" and tc: "t \<noteq> c"
      and E: "snd (call_k s c t m g) = modc (modc s t (\<lambda>k. cwake (k(| cin := cin k @ [DCall c m] |)))) c
        (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |))" by blast
    have rc: "rauth c kc" using R kc by blast
    have rt: "rauth t kt" using R kt by blast
    show ?thesis
    proof (cases "u = c")
      case True
      then have "k = kc(| ccall := CWaiting, crun := False, cseq := cseq kc + 1, cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq kc + 1 |) |)"
        using H E kc tc by (simp add: ct_modc)
      then show ?thesis using rc A True by (auto simp: rauth_def)
    next
      case False
      show ?thesis
      proof (cases "u = t")
        case True
        then have "k = cwake (kt(| cin := cin kt @ [DCall c m] |))" using H E kt False by (simp add: ct_modc)
        then show ?thesis using rt A True by (auto simp: rauth_def cwake_def auth_sym)
      next
        case False2: False
        then have "ct s u = Some k" using H E False by (simp add: ct_modc)
        then show ?thesis using R by blast
      qed
    qed
  qed
qed

lemma reply_rauth:
  assumes R: "\<forall>u k. ct s u = Some k \<longrightarrow> rauth u k"
  shows "\<forall>u k. ct (snd (reply_k s w cl sq m True)) u = Some k \<longrightarrow> rauth u k"
proof (intro allI impI)
  fix u k assume H: "ct (snd (reply_k s w cl sq m True)) u = Some k"
  from reply_cases[of s w cl sq m] show "rauth u k"
  proof
    assume "snd (reply_k s w cl sq m True) = s" then show ?thesis using H R by simp
  next
    assume "\<exists>kc sl. ct s cl = Some kc \<and> cslot kc = Some sl \<and> sseq sl = sq \<and> srecv sl = w \<and>
       snd (reply_k s w cl sq m True) = modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))"
    then obtain kc sl where kc: "ct s cl = Some kc" and sl0: "cslot kc = Some sl" and E: "snd (reply_k s w cl sq m True) = modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))" by blast
    show ?thesis
    proof (cases "u = cl")
      case True
      have "rauth cl kc" using R kc by blast
      then have "rauth cl (cwake (if sfault sl then kc(| cslot := None, cfault := False |) else kc(| cslot := None, ccall := CDone m |)))"
        by (intro rauth_cwake) (auto simp: rauth_def)
      moreover have "k = cwake (if sfault sl then kc(| cslot := None, cfault := False |) else kc(| cslot := None, ccall := CDone m |))"
        using H E kc True by (simp add: ct_modc)
      ultimately show ?thesis using True by simp
    next
      case False
      then have "ct s u = Some k" using H E by (simp add: ct_modc)
      then show ?thesis using R by blast
    qed
  qed
qed

lemma collect_rauth:
  assumes R: "\<forall>u k. ct s u = Some k \<longrightarrow> rauth u k"
  shows "\<forall>u k. ct (snd (collect_k s c)) u = Some k \<longrightarrow> rauth u k"
proof (intro allI impI)
  fix u k assume H: "ct (snd (collect_k s c)) u = Some k"
  from collect_cases[of s c] show "rauth u k"
  proof
    assume "snd (collect_k s c) = s" then show ?thesis using H R by simp
  next
    assume "\<exists>kk m. ct s c = Some kk \<and> ccall kk = CDone m \<and> snd (collect_k s c) = modc s c (\<lambda>k. k(| ccall := CIdle |))"
    then obtain kk where kk: "ct s c = Some kk" and E: "snd (collect_k s c) = modc s c (\<lambda>k. k(| ccall := CIdle |))" by blast
    show ?thesis
    proof (cases "u = c")
      case True
      then have "k = kk(| ccall := CIdle |)" using H E kk by (simp add: ct_modc)
      moreover have "rauth c kk" using R kk by blast
      ultimately show ?thesis using True by (auto simp: rauth_def)
    next
      case False then have "ct s u = Some k" using H E by (simp add: ct_modc)
      then show ?thesis using R by blast
    qed
  qed
qed

lemma fault_rauth:
  assumes R: "\<forall>u k. ct s u = Some k \<longrightarrow> rauth u k"
  shows "\<forall>u k. ct (snd (raise_fault_k s task)) u = Some k \<longrightarrow> rauth u k"
proof (intro allI impI)
  fix u k assume H: "ct (snd (raise_fault_k s task)) u = Some k"
  from fault_cases[of s task] show "rauth u k"
  proof (elim disjE)
    assume "snd (raise_fault_k s task) = s" then show ?thesis using H R by simp
  next
    assume "\<exists>kk. ct s task = Some kk \<and> \<not> cheld kk \<and> (chand kk = None \<or> (\<exists>h. chand kk = Some h \<and> \<not> (h \<in> dom (ct s) \<and> h \<noteq> task))) \<and>
            snd (raise_fault_k s task) = s(| ct := (ct s)(task := None) |)"
    then obtain kk where E: "snd (raise_fault_k s task) = s(| ct := (ct s)(task := None) |)" by blast
    from H E have "ct s u = Some k" by (auto split: if_splits)
    then show ?thesis using R by blast
  next
    assume "\<exists>kk h. ct s task = Some kk \<and> \<not> cheld kk \<and> chand kk = Some h \<and> h \<in> dom (ct s) \<and> h \<noteq> task \<and>
      snd (raise_fault_k s task) = modc (modc s task (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1,
           cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake"
    then obtain kk h where kk: "ct s task = Some kk" and hh: "chand kk = Some h" and hne: "h \<noteq> task" and hd: "h \<in> dom (ct s)"
      and E: "snd (raise_fault_k s task) = modc (modc s task (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1,
           cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake" by blast
    then obtain kh where kh: "ct s h = Some kh" using hd by auto
    have rk: "rauth task kk" using R kk by blast
    have ah: "auth task h" using rk hh by (auto simp: rauth_def)
    show ?thesis
    proof (cases "u = h")
      case True
      then have "k = cwake kh" using H E kh hne by (simp add: ct_modc)
      moreover have "rauth h kh" using R kh by blast
      ultimately show ?thesis using True by (simp add: rauth_cwake)
    next
      case False
      show ?thesis
      proof (cases "u = task")
        case True
        then have "k = kk(| cfault := True, crun := False, cseq := cseq kk + 1,
              cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq kk + 1 |) |)"
          using H E kk False by (simp add: ct_modc)
        then show ?thesis using rk ah True by (auto simp: rauth_def)
      next
        case False2: False
        then have "ct s u = Some k" using H E False by (simp add: ct_modc)
        then show ?thesis using R by blast
      qed
    qed
  qed
qed

lemma restart_rauth:
  assumes R: "\<forall>u k. ct s u = Some k \<longrightarrow> rauth u k"
  shows "\<forall>u k. ct (snd (restart_k s task True)) u = Some k \<longrightarrow> rauth u k"
proof (intro allI impI)
  fix u k assume H: "ct (snd (restart_k s task True)) u = Some k"
  from restart_cases[of s task] show "rauth u k"
  proof
    assume "snd (restart_k s task True) = s" then show ?thesis using H R by simp
  next
    assume "\<exists>kk. ct s task = Some kk \<and> cfault kk \<and> snd (restart_k s task True) =
      modc s task (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest k + 1 |)))"
    then obtain kk where kk: "ct s task = Some kk" and E: "snd (restart_k s task True) =
      modc s task (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest k + 1 |)))" by blast
    show ?thesis
    proof (cases "u = task")
      case True
      have "rauth task kk" using R kk by blast
      then have "rauth task (cwake (kk(| cslot := (case cslot kk of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest kk + 1 |)))"
        by (intro rauth_cwake) (auto simp: rauth_def split: option.splits if_splits)
      moreover have "k = cwake (kk(| cslot := (case cslot kk of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest kk + 1 |))"
        using H E kk True by (simp add: ct_modc)
      ultimately show ?thesis using True by simp
    next
      case False then have "ct s u = Some k" using H E by (simp add: ct_modc)
      then show ?thesis using R by blast
    qed
  qed
qed

lemma receive_rauth:
  assumes R: "\<forall>u k. ct s u = Some k \<longrightarrow> rauth u k"
  shows "\<forall>u k. ct (snd (receive_k s who ft)) u = Some k \<longrightarrow> rauth u k"
proof (intro allI impI)
  fix u k assume H: "ct (snd (receive_k s who ft)) u = Some k"
  from receive_cases[of s who ft] show "rauth u k"
  proof (elim disjE)
    assume "snd (receive_k s who ft) = s" then show ?thesis using H R by simp
  next
    assume "\<exists>kk. ct s who = Some kk \<and> oldest_fault s who ft \<and>
       snd (receive_k s who ft) = modc s ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))"
    then obtain E: "snd (receive_k s who ft) = modc s ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))" by blast
    show ?thesis
    proof (cases "u = ft")
      case True
      then obtain kf where kf: "ct s ft = Some kf" using H E by (auto simp: ct_modc split: if_splits)
      then have "k = kf(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot kf) |)" using H E True by (simp add: ct_modc)
      moreover have "rauth ft kf" using R kf by blast
      ultimately show ?thesis using True by (auto simp: rauth_def split: option.splits)
    next
      case False then have "ct s u = Some k" using H E by (simp add: ct_modc)
      then show ?thesis using R by blast
    qed
  next
    assume "\<exists>kk fr msg r kf sl. ct s who = Some kk \<and> \<not> oldest_fault s who ft \<and> cin kk = DCall fr msg # r \<and> ct s fr = Some kf \<and> cslot kf = Some sl \<and>
       snd (receive_k s who ft) = modc s who (\<lambda>k. k(| cin := r |))"
    then obtain kk fr msg r where kk: "ct s who = Some kk" and ci: "cin kk = DCall fr msg # r"
      and E: "snd (receive_k s who ft) = modc s who (\<lambda>k. k(| cin := r |))" by blast
    show ?thesis
    proof (cases "u = who")
      case True
      then have "k = kk(| cin := r |)" using H E kk by (simp add: ct_modc)
      moreover have "rauth who kk" using R kk by blast
      ultimately show ?thesis using True ci by (auto simp: rauth_def)
    next
      case False then have "ct s u = Some k" using H E by (simp add: ct_modc)
      then show ?thesis using R by blast
    qed
  qed
qed

theorem cstep_inv: "cinvc s ==> cinvc (cstep s act)"
proof (cases act)
  case (ACall c t m g)
  assume I: "cinvc s"
  show ?thesis
  proof (cases "ep c t")
    case True
    obtain r s' where S: "call_k s c t m g = (r, s')" by (cases "call_k s c t m g") auto
    have "inv_c s'" using call_inv[OF cinvcD1[OF I] S] .
    moreover have "\<forall>u k. ct s' u = Some k \<longrightarrow> rauth u k" using call_rauth[OF _ auth_ep[OF True], of s m g] cinvcD2[OF I] S by auto
    ultimately show ?thesis using ACall True S unfolding cinvc_def by simp
  next
    case False then show ?thesis using ACall I by simp
  qed
next
  case (AReply w cl sq m)
  assume I: "cinvc s"
  obtain r s' where S: "reply_k s w cl sq m True = (r, s')" by (cases "reply_k s w cl sq m True") auto
  have "inv_c s'" using reply_inv[OF cinvcD1[OF I] S] .
  moreover have "\<forall>u k. ct s' u = Some k \<longrightarrow> rauth u k" using reply_rauth[of s w cl sq m] cinvcD2[OF I] S by auto
  ultimately show ?thesis using AReply S unfolding cinvc_def by simp
next
  case (ACollect c)
  assume I: "cinvc s"
  obtain r s' where S: "collect_k s c = (r, s')" by (cases "collect_k s c") auto
  have "inv_c s'" using collect_inv[OF cinvcD1[OF I] S] .
  moreover have "\<forall>u k. ct s' u = Some k \<longrightarrow> rauth u k" using collect_rauth[of s c] cinvcD2[OF I] S by auto
  ultimately show ?thesis using ACollect S unfolding cinvc_def by simp
next
  case (AFault t)
  assume I: "cinvc s"
  obtain r s' where S: "raise_fault_k s t = (r, s')" by (cases "raise_fault_k s t") auto
  have "inv_c s'" using fault_inv[OF cinvcD1[OF I] S] .
  moreover have "\<forall>u k. ct s' u = Some k \<longrightarrow> rauth u k" using fault_rauth[of s t] cinvcD2[OF I] S by auto
  ultimately show ?thesis using AFault S unfolding cinvc_def by simp
next
  case (ARestart r t)
  assume I: "cinvc s"
  show ?thesis
  proof (cases "rs r t")
    case True
    obtain r1 s' where S: "restart_k s t True = (r1, s')" by (cases "restart_k s t True") auto
    have "inv_c s'" using restart_inv[OF cinvcD1[OF I] S] .
    moreover have "\<forall>u k. ct s' u = Some k \<longrightarrow> rauth u k" using restart_rauth[of s t] cinvcD2[OF I] S by auto
    ultimately show ?thesis using ARestart True S unfolding cinvc_def by simp
  next
    case False then show ?thesis using ARestart I by simp
  qed
next
  case (ARecv w ft)
  assume I: "cinvc s"
  obtain r s' where S: "receive_k s w ft = (r, s')" by (cases "receive_k s w ft") auto
  have "inv_c s'" using receive_inv[OF cinvcD1[OF I] S] .
  moreover have "\<forall>u k. ct s' u = Some k \<longrightarrow> rauth u k" using receive_rauth[of s w ft] cinvcD2[OF I] S by auto
  ultimately show ?thesis using ARecv S unfolding cinvc_def by simp
qed

section \<open>Pending fault reports belong to authorised tasks, and the oldest one is the same in both states\<close>

lemma pending_auth: "cinvc s ==> pending_fault s who u ==> auth u who"
proof -
  assume I: "cinvc s" and P: "pending_fault s who u"
  then obtain k sl where "ct s u = Some k" "cslot k = Some sl" "srecv sl = who" by (auto simp: pending_fault_def)
  then show ?thesis using cinvcD2[OF I] by (auto simp: rauth_def)
qed

lemma pending_eq:
  assumes I: "cinvc s" "cinvc t" and E: "\<forall>v. flow v (dm who) \<longrightarrow> ceqv v s t"
  shows "pending_fault s who u = pending_fault t who u"
proof
  assume P: "pending_fault s who u"
  then have "auth u who" using pending_auth[OF I(1)] by blast
  then have "ceqv (dm u) s t" using E by (auto simp: auth_def)
  then have "ct s u = ct t u" by (simp add: ceqv_def)
  then show "pending_fault t who u" using P by (simp add: pending_fault_def)
next
  assume P: "pending_fault t who u"
  then have "auth u who" using pending_auth[OF I(2)] by blast
  then have "ceqv (dm u) s t" using E by (auto simp: auth_def)
  then have "ct s u = ct t u" by (simp add: ceqv_def)
  then show "pending_fault s who u" using P by (simp add: pending_fault_def)
qed

lemma oldest_eq:
  assumes I: "cinvc s" "cinvc t" and E: "\<forall>v. flow v (dm who) \<longrightarrow> ceqv v s t"
  shows "oldest_fault s who ft = oldest_fault t who ft"
proof -
  have pe: "\<And>u. pending_fault s who u = pending_fault t who u" using pending_eq[OF I E] .
  have fe: "\<And>u. pending_fault s who u ==> fid s u = fid t u"
  proof -
    fix u assume P: "pending_fault s who u"
    then have "auth u who" using pending_auth[OF I(1)] by blast
    then have "ceqv (dm u) s t" using E by (auto simp: auth_def)
    then have "ct s u = ct t u" by (simp add: ceqv_def)
    then show "fid s u = fid t u" by (simp add: fid_def)
  qed
  show ?thesis
  proof
    assume O: "oldest_fault s who ft"
    then have P: "pending_fault s who ft" and A: "\<forall>u. pending_fault s who u \<longrightarrow> fid s ft <= fid s u" by (auto simp: oldest_fault_def)
    show "oldest_fault t who ft" unfolding oldest_fault_def
    proof (intro conjI allI impI)
      show "pending_fault t who ft" using P pe by simp
    next
      fix u assume "pending_fault t who u"
      then have pu: "pending_fault s who u" using pe by simp
      have a1: "fid s ft <= fid s u" using A pu by blast
      show "fid t ft <= fid t u" using a1 fe[OF P] fe[OF pu] by simp
    qed
  next
    assume O: "oldest_fault t who ft"
    then have P: "pending_fault t who ft" and A: "\<forall>u. pending_fault t who u \<longrightarrow> fid t ft <= fid t u" by (auto simp: oldest_fault_def)
    have P1: "pending_fault s who ft" using P pe by simp
    show "oldest_fault s who ft" unfolding oldest_fault_def
    proof (intro conjI allI impI)
      show "pending_fault s who ft" by (rule P1)
    next
      fix u assume pu: "pending_fault s who u"
      have pu2: "pending_fault t who u" using pu pe by simp
      have a1: "fid t ft <= fid t u" using A pu2 by blast
      show "fid s ft <= fid s u" using a1 fe[OF P1] fe[OF pu] by simp
    qed
  qed
qed

section \<open>A reply from a task its caller does not trust is the identity\<close>

lemma reply_stranger_noop:
  assumes I: "cinvc s" and nf: "\<not> flow (dm cl) (dm w)"
  shows "snd (reply_k s w cl sq m True) = s"
proof -
  from reply_cases[of s w cl sq m] show ?thesis
  proof
    assume "snd (reply_k s w cl sq m True) = s" then show ?thesis .
  next
    assume "\<exists>kc sl. ct s cl = Some kc \<and> cslot kc = Some sl \<and> sseq sl = sq \<and> srecv sl = w \<and> snd (reply_k s w cl sq m True) =
       modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))"
    then obtain kc sl where kc: "ct s cl = Some kc" and sl: "cslot kc = Some sl" and rw: "srecv sl = w" by blast
    have "auth cl w" using cinvcD2[OF I kc] sl rw by (auto simp: rauth_def)
    then show ?thesis using nf by (simp add: auth_def)
  qed
qed

section \<open>Local respect\<close>

lemma cstep_local_respect:
  assumes I: "cinvc s" and nf: "\<not> flow (dm (cactor act)) D"
  shows "ceqv D s (cstep s act)"
proof (cases act)
  case (ACall c t m g)
  show ?thesis
  proof (cases "ep c t")
    case False then show ?thesis using ACall by (simp add: ceqv_def)
  next
    case True
    have "{u. ct (snd (call_k s c t m g)) u \<noteq> ct s u} \<subseteq> {c, t}" using call_integrity[of s c t m g] by (cases "call_k s c t m g") simp
    moreover have "\<And>u. u \<in> {c, t} ==> dm u \<noteq> D"
    proof -
      fix u assume "u \<in> {c, t}"
      then show "dm u \<noteq> D"
      proof
        assume "u = c" then show "dm u \<noteq> D" using nf ACall flow_refl by auto
      next
        assume ut0: "u \<in> {t}"
        then have ut: "u = t" by simp
        have "flow (dm c) (dm t)" using ep_flow[OF True] by simp
        moreover have "\<not> flow (dm c) D" using nf ACall by simp
        ultimately show "dm u \<noteq> D" using ut by auto
      qed
    qed
    ultimately have "ceqv D s (snd (call_k s c t m g))" by (rule rows_respect)
    then show ?thesis using ACall True by simp
  qed
next
  case (AReply w cl sq m)
  have ch: "{u. ct (snd (reply_k s w cl sq m True)) u \<noteq> ct s u} \<subseteq> {cl}" using reply_integrity[of s w cl sq m True] by (cases "reply_k s w cl sq m True") simp
  have alt: "dm cl \<noteq> D \<or> snd (reply_k s w cl sq m True) = s"
  proof (cases "dm cl = D")
    case False then show ?thesis by simp
  next
    case True
    from reply_cases[of s w cl sq m] show ?thesis
    proof
      assume "snd (reply_k s w cl sq m True) = s" then show ?thesis by simp
    next
      assume "\<exists>kc sl. ct s cl = Some kc \<and> cslot kc = Some sl \<and> sseq sl = sq \<and> srecv sl = w \<and> snd (reply_k s w cl sq m True) =
         modc s cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))"
      then obtain kc sl where kc: "ct s cl = Some kc" and sl: "cslot kc = Some sl" and rw: "srecv sl = w" by blast
      have "auth cl w" using cinvcD2[OF I kc] sl rw by (auto simp: rauth_def)
      then have "flow (dm w) (dm cl)" by (simp add: auth_def)
      then show ?thesis using nf AReply True by simp
    qed
  qed
  show ?thesis
  proof (cases "dm cl = D")
    case True
    then have "snd (reply_k s w cl sq m True) = s" using alt by simp
    then show ?thesis using AReply by (simp add: ceqv_def)
  next
    case False
    have "ceqv D s (snd (reply_k s w cl sq m True))" by (rule rows_respect[OF ch]) (use False in auto)
    then show ?thesis using AReply by simp
  qed
next
  case (ACollect c)
  have sb: "{u. ct (snd (collect_k s c)) u \<noteq> ct s u} \<subseteq> {c}" by (rule collect_integrity)
  have dc: "dm c \<noteq> D" using nf ACollect flow_refl by auto
  have "ceqv D s (snd (collect_k s c))" by (rule rows_respect[OF sb]) (use dc in auto)
  then show ?thesis using ACollect by simp
next
  case (AFault t)
  have ch: "{u. ct (snd (raise_fault_k s t)) u \<noteq> ct s u} \<subseteq> {t} \<union> (case ct s t of Some k => (case chand k of Some h => {h} | None => {}) | None => {})"
    using fault_integrity[of s t] by (cases "raise_fault_k s t") simp
  moreover have "\<And>u. u \<in> {t} \<union> (case ct s t of Some k => (case chand k of Some h => {h} | None => {}) | None => {}) ==> dm u \<noteq> D"
  proof -
    fix u assume U: "u \<in> {t} \<union> (case ct s t of Some k => (case chand k of Some h => {h} | None => {}) | None => {})"
    show "dm u \<noteq> D"
    proof (cases "u = t")
      case True then show ?thesis using nf AFault flow_refl by auto
    next
      case False
      with U obtain k h where "ct s t = Some k" "chand k = Some h" "u = h" by (auto split: option.splits)
      then have "auth t h" using cinvcD2[OF I] by (auto simp: rauth_def)
      then show ?thesis using nf AFault `u = h` by (auto simp: auth_def)
    qed
  qed
  ultimately have "ceqv D s (snd (raise_fault_k s t))" by (rule rows_respect)
  then show ?thesis using AFault by simp
next
  case (ARestart r t)
  show ?thesis
  proof (cases "rs r t")
    case False then show ?thesis using ARestart by (simp add: ceqv_def)
  next
    case True
    have sb: "{u. ct (snd (restart_k s t True)) u \<noteq> ct s u} \<subseteq> {t}" using restart_integrity[of s t True] by (cases "restart_k s t True") simp
    have dt: "dm t \<noteq> D" using nf ARestart True rs_flow by auto
    have "ceqv D s (snd (restart_k s t True))" by (rule rows_respect[OF sb]) (use dt in auto)
    then show ?thesis using ARestart True by simp
  qed
next
  case (ARecv w ft)
  from receive_cases[of s w ft] show ?thesis
  proof (elim disjE)
    assume "snd (receive_k s w ft) = s" then show ?thesis using ARecv by (simp add: ceqv_def)
  next
    assume "\<exists>k. ct s w = Some k \<and> oldest_fault s w ft \<and> snd (receive_k s w ft) = modc s ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))"
    then obtain E: "oldest_fault s w ft" and E2: "snd (receive_k s w ft) = modc s ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))" by blast
    have "auth ft w" using pending_auth[OF I] E by (auto simp: oldest_fault_def)
    then have "dm ft \<noteq> D" using nf ARecv by (auto simp: auth_def)
    have sb: "{u. ct (snd (receive_k s w ft)) u \<noteq> ct s u} \<subseteq> {ft}" using E2 by (auto simp: ct_modc split: if_splits)
    have "ceqv D s (snd (receive_k s w ft))" by (rule rows_respect[OF sb]) (use `dm ft \<noteq> D` in auto)
    then show ?thesis using ARecv by simp
  next
    assume "\<exists>k fr msg r kf sl. ct s w = Some k \<and> \<not> oldest_fault s w ft \<and> cin k = DCall fr msg # r \<and> ct s fr = Some kf \<and> cslot kf = Some sl \<and>
       snd (receive_k s w ft) = modc s w (\<lambda>k. k(| cin := r |))"
    then obtain k0 fr0 msg0 r0 kf0 sl0 where E2: "snd (receive_k s w ft) = modc s w (\<lambda>k. k(| cin := r0 |))" by blast
    have sb: "{u. ct (snd (receive_k s w ft)) u \<noteq> ct s u} \<subseteq> {w}" using E2 by (auto simp: ct_modc split: if_splits)
    have dw: "dm w \<noteq> D" using nf ARecv flow_refl by auto
    have "ceqv D s (snd (receive_k s w ft))" by (rule rows_respect[OF sb]) (use dw in auto)
    then show ?thesis using ARecv by simp
  qed
qed

section \<open>Step consistency\<close>

lemma src_row:
  assumes "\<forall>v. flow v (dm a) \<longrightarrow> ceqv v s t" "flow (dm x) (dm a)"
  shows "ct s x = ct t x"
  using assms by (auto simp: ceqv_def)

lemma cstep_step_consistency:
  assumes I: "cinvc s" "cinvc t" and src: "\<forall>v. flow v (dm (cactor act)) \<longrightarrow> ceqv v s t" and eD: "ceqv D s t"
  shows "ceqv D (cstep s act) (cstep t act)"
proof (cases act)
  case (ACall c t' m g)
  show ?thesis
  proof (cases "ep c t'")
    case False then show ?thesis using ACall eD by simp
  next
    case True
    have ec: "ct s c = ct t c" using src_row[OF src[unfolded ACall cactor.simps]] flow_refl by blast
    have et: "ct s t' = ct t t'" using src_row[OF src[unfolded ACall cactor.simps]] ep_flow[OF True] by blast
    have i1: "{u. ct (snd (call_k s c t' m g)) u \<noteq> ct s u} \<subseteq> {c, t'}" using call_integrity[of s c t' m g] by (cases "call_k s c t' m g") simp
    have i2: "{u. ct (snd (call_k t c t' m g)) u \<noteq> ct t u} \<subseteq> {c, t'}" using call_integrity[of t c t' m g] by (cases "call_k t c t' m g") simp
    have "ceqv D (snd (call_k s c t' m g)) (snd (call_k t c t' m g))"
      by (rule rows_consistent[OF eD i1 i2]) (use call_det[OF ec et, of _ m g] in auto)
    then show ?thesis using ACall True by simp
  qed
next
  case (AReply w cl sq m)
  show ?thesis
  proof (cases "flow (dm cl) (dm w)")
    case True
    have ec: "ct s cl = ct t cl" using src_row[OF src[unfolded AReply cactor.simps]] True by blast
    have i1: "{u. ct (snd (reply_k s w cl sq m True)) u \<noteq> ct s u} \<subseteq> {cl}" using reply_integrity[of s w cl sq m True] by (cases "reply_k s w cl sq m True") simp
    have i2: "{u. ct (snd (reply_k t w cl sq m True)) u \<noteq> ct t u} \<subseteq> {cl}" using reply_integrity[of t w cl sq m True] by (cases "reply_k t w cl sq m True") simp
    have "ceqv D (snd (reply_k s w cl sq m True)) (snd (reply_k t w cl sq m True))"
      by (rule rows_consistent[OF eD i1 i2]) (use reply_det[OF ec, of w sq m] in auto)
    then show ?thesis using AReply by simp
  next
    case False
    then show ?thesis using AReply reply_stranger_noop[OF I(1) False] reply_stranger_noop[OF I(2) False] eD by simp
  qed
next
  case (ACollect c)
  have ec: "ct s c = ct t c" using src_row[OF src[unfolded ACollect cactor.simps]] flow_refl by blast
  have "ceqv D (snd (collect_k s c)) (snd (collect_k t c))"
    by (rule rows_consistent[OF eD collect_integrity collect_integrity]) (use collect_det[OF ec] in auto)
  then show ?thesis using ACollect by simp
next
  case (AFault tk)
  have ec: "ct s tk = ct t tk" using src_row[OF src[unfolded AFault cactor.simps]] flow_refl by blast
  show ?thesis
  proof (cases "ct s tk")
    case None
    then have "ct t tk = None" using ec by simp
    then have "snd (raise_fault_k s tk) = s" "snd (raise_fault_k t tk) = t" using None by (simp_all add: raise_fault_k_def)
    then show ?thesis using AFault eD by simp
  next
    case (Some k)
    let ?S = "{tk} \<union> (case chand k of Some h => {h} | None => {})"
    have ctk: "ct t tk = Some k" using ec Some by simp
    have i1: "{u. ct (snd (raise_fault_k s tk)) u \<noteq> ct s u} \<subseteq> ?S" using fault_integrity[of s tk] Some by (cases "raise_fault_k s tk") simp
    have i2: "{u. ct (snd (raise_fault_k t tk)) u \<noteq> ct t u} \<subseteq> ?S" using fault_integrity[of t tk] ctk by (cases "raise_fault_k t tk") simp
    have eh: "\<And>h. chand k = Some h ==> ct s h = ct t h"
    proof -
      fix h assume "chand k = Some h"
      then have "auth tk h" using cinvcD2[OF I(1) Some] by (auto simp: rauth_def)
      then show "ct s h = ct t h" using src_row[OF src[unfolded AFault cactor.simps]] by (auto simp: auth_def)
    qed
    have "ceqv D (snd (raise_fault_k s tk)) (snd (raise_fault_k t tk))"
    proof (rule rows_consistent[OF eD i1 i2])
      fix u assume "u \<in> ?S"
      then have "u = tk \<or> chand k = Some u" by (auto split: option.splits)
      then show "ct (snd (raise_fault_k s tk)) u = ct (snd (raise_fault_k t tk)) u"
        using fault_det[OF ec eh Some refl] by blast
    qed
    then show ?thesis using AFault by simp
  qed
next
  case (ARestart r tk)
  show ?thesis
  proof (cases "rs r tk")
    case False then show ?thesis using ARestart eD by simp
  next
    case True
    have ec: "ct s tk = ct t tk" using src_row[OF src[unfolded ARestart cactor.simps]] rs_flow[OF True] by blast
    have i1: "{u. ct (snd (restart_k s tk True)) u \<noteq> ct s u} \<subseteq> {tk}" using restart_integrity[of s tk True] by (cases "restart_k s tk True") simp
    have i2: "{u. ct (snd (restart_k t tk True)) u \<noteq> ct t u} \<subseteq> {tk}" using restart_integrity[of t tk True] by (cases "restart_k t tk True") simp
    have "ceqv D (snd (restart_k s tk True)) (snd (restart_k t tk True))"
      by (rule rows_consistent[OF eD i1 i2]) (use restart_det[OF ec] in auto)
    then show ?thesis using ARestart True by simp
  qed
next
  case (ARecv w ft)
  have ew: "ct s w = ct t w" using src_row[OF src[unfolded ARecv cactor.simps]] flow_refl by blast
  have oe: "oldest_fault s w ft = oldest_fault t w ft" using oldest_eq[OF I, of w ft] src ARecv by simp
  have i1: "{u. ct (snd (receive_k s w ft)) u \<noteq> ct s u} \<subseteq> {w, ft}" using receive_cases[of s w ft] by (auto simp: ct_modc split: if_splits)
  have i2: "{u. ct (snd (receive_k t w ft)) u \<noteq> ct t u} \<subseteq> {w, ft}" using receive_cases[of t w ft] by (auto simp: ct_modc split: if_splits)
  have "ceqv D (snd (receive_k s w ft)) (snd (receive_k t w ft))"
  proof (rule rows_consistent[OF eD i1 i2])
    fix u assume du: "dm u = D" and U: "u \<in> {w, ft}"
    show "ct (snd (receive_k s w ft)) u = ct (snd (receive_k t w ft)) u"
    proof (cases "ct s w")
      case None
      then have "ct t w = None" using ew by simp
      then have "snd (receive_k s w ft) = s" "snd (receive_k t w ft) = t" using None by (simp_all add: receive_k_def)
      then show ?thesis using eD du by (simp add: ceqv_def)
    next
      case (Some k)
      have ctw: "ct t w = Some k" using ew Some by simp
      show ?thesis
      proof (cases "oldest_fault s w ft")
        case True
        have ot: "oldest_fault t w ft" using True oe by simp
        have "auth ft w" using pending_auth[OF I(1)] True by (auto simp: oldest_fault_def)
        then have eft: "ct s ft = ct t ft" using src_row[OF src[unfolded ARecv cactor.simps]] by (auto simp: auth_def)
        have es: "snd (receive_k s w ft) = modc s ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))"
          using True Some by (simp add: receive_k_def)
        have et2: "snd (receive_k t w ft) = modc t ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))"
          using ot ctw by (simp add: receive_k_def)
        show ?thesis using es et2 eft eD du by (auto simp: ct_modc ceqv_def)
      next
        case False
        have nt: "~ oldest_fault t w ft" using False oe by simp
        show ?thesis
        proof (cases "cin k")
          case Nil
          then have "snd (receive_k s w ft) = s" "snd (receive_k t w ft) = t" using False nt Some ctw by (simp_all add: receive_k_def)
          then show ?thesis using eD du by (simp add: ceqv_def)
        next
          case (Cons d r)
          show ?thesis
          proof (cases d)
            case (DCall fr msg)
            have ra: "auth fr w" using cinvcD2[OF I(1) Some] Cons DCall by (auto simp: rauth_def)
            then have ef: "ct s fr = ct t fr" using src_row[OF src[unfolded ARecv cactor.simps]] by (auto simp: auth_def)
            show ?thesis
              using Cons DCall False nt Some ctw ef eD du
              by (cases "ct s fr") (auto simp: receive_k_def ct_modc ceqv_def split: option.splits)
          next
            case (DMsg a b) then show ?thesis using Cons False nt Some ctw eD du by (simp add: receive_k_def ceqv_def)
          next
            case (DBadged a b c) then show ?thesis using Cons False nt Some ctw eD du by (simp add: receive_k_def ceqv_def)
          next
            case (DBounce a) then show ?thesis using Cons False nt Some ctw eD du by (simp add: receive_k_def ceqv_def)
          qed
        qed
      qed
    qed
  qed
  then show ?thesis using ARecv by simp
qed

sublocale nic: unwinding2 cstep "\<lambda>act. dm (cactor act)" flow ceqv cinvc
proof (unfold_locales)
  fix d show "flow d d" by (rule flow_refl)
next
  fix d1 d2 d3 show "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3" by (rule flow_trans)
next
  fix u s show "ceqv u s s" by (simp add: ceqv_def)
next
  fix u s t show "ceqv u s t ==> ceqv u t s" by (simp add: ceqv_def)
next
  fix u s t r show "ceqv u s t ==> ceqv u t r ==> ceqv u s r" by (simp add: ceqv_def)
next
  fix s a show "cinvc s ==> cinvc (cstep s a)" by (rule cstep_inv)
next
  fix s a u show "cinvc s ==> \<not> flow (dm (cactor a)) u ==> ceqv u s (cstep s a)" by (rule cstep_local_respect)
next
  fix s t a u
  show "cinvc s ==> cinvc t ==> (\<forall>v. flow v (dm (cactor a)) \<longrightarrow> ceqv v s t) ==> ceqv u s t ==> ceqv u (cstep s a) (cstep t a)"
    by (rule cstep_step_consistency)
qed

text \<open>THE THEOREM.  Run any list of call / reply / collect / fault / restart / receive actions from two start states that agree on every domain that may
  flow to [u]: the rows of [u]'s tasks are the same as after running only the actions of domains that may flow to [u].\<close>
theorem cn_noninterference:
  assumes "cinvc s" "cinvc t" "\<forall>v. flow v u \<longrightarrow> ceqv v s t"
  shows "ceqv u (nic.run s as) (nic.run t (nic.purge u as))"
  using nic.noninterference[OF assms] .

corollary cn_actions_that_cannot_flow_are_invisible:
  assumes "cinvc s"
  shows "ceqv u (nic.run s as) (nic.run s (nic.purge u as))"
proof -
  have "\<forall>v. flow v u \<longrightarrow> ceqv v s s" by (simp add: ceqv_def)
  from cn_noninterference[OF assms assms this] show ?thesis .
qed

end

end

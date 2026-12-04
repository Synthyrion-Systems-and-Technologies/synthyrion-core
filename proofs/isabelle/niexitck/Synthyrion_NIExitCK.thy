(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: THE EXIT PROTOCOL OVER THE WHOLE COMBINED STATE, and the fault KILL branch it covers (PROOF-CSPACE-2, coordinator order 2: REMOVE hndc).  Synthyrion_NICompCK proved non-interference of the combined system
   (send, receive, signal, wait, call, reply, collect, fault, restart, receive-call) under the setup assumption hndc: every task has a live fault handler, so the fault never takes the Kill branch and no row
   disappears.  This theory removes that assumption.  A task LEAVES (retire, forget_task_ipcx ipcx.rs:1367-1405 and bounce_inbox_of lib.rs:1859-1880, Synthyrion_InboxKExit) and the fault of a task without a live handler IS
   such a leaving (the Kill branch of Synthyrion_CallK.raise_fault_k): the row disappears and every other row that referred to the dead task is settled:
     * the dead task's INBOX is drained: every word message (Msg, or a Rich badged one) goes back to its sender as a Bounce (woken unless held, refused-when-full as in Synthyrion_InboxKExit); its Call and Bounce entries are not bounced;
     * the calls it MADE are withdrawn from every inbox (the queued Call is taken back out of the callee's inbox: the reply slot dies with the row);
     * the calls it was to ANSWER are aborted: each blocked caller loses its slot and holds the Aborted result and is woken; a FAULT slot owed to the dead handler is left STRANDED (the faulted task stays suspended;
       the kernel retires it next: here that is the same exit action applied to it, so the cascade is covered by running the exit of the stranded task as an action of its own domain: the model has MORE
       interleavings than the kernel, which is the safe direction for non-interference);
     * every task registered with it as handler loses the registration; it leaves every notification wait queue and every notification bound to it is unbound.
   The exit is a function of the dead task's row and, row by row, of the row it settles (retire_row): no row is read that the dead task is not authorised with.
   WHAT IS PROVED (instance xe, see the theorems below): the invariant (inbox / badge authority, waiter and bound authority, bound-task-flows-back authority, call / fault authority; NO hndc) is kept by every action including the exit
   (xstep2_inv); local respect (an exit or a Kill touches only rows and notification objects the dead task's domain may flow to); step consistency; xexit_noninterference over the actions of Synthyrion_NICompCK plus the
   exit action of a task, where a fault of a task without a live handler is the exit.
   NEW POLICY CONTENT (found by this unit): a notification bound to a task must give flow BOTH WAYS between the notification and the task (bound_back): the exit of the bound task changes the notification object (the
   binding is dropped), so the notification's domain observes the task's death.  Synthyrion_NINtfnK had only the edge from the notification to the task.
   PLANTS (sessions SYNTHYRION_Plants_ConvictNIExitCK, SYNTHYRION_Plant_NIExitCKAbortAll_Attempt, SYNTHYRION_Plant_NIExitCKWithdrawAll_Attempt): an exit that aborts every blocked caller (not only those owed by the dead task), and an exit that
   withdraws every Call from every inbox (not only the dead task's): each changes the rows of a domain the dead task cannot flow to; convicted on concrete states, the real local respect cannot be re-proved for them.
   NOT COVERED: capability transfer and the GRANT right, scheduling-context donation, timeout faults, TCB suspension, the run queue, IRQ (the follow-up), the Aborted result's value (a constant), timing channels,
   any refinement.  Model proof. *)
theory Synthyrion_NIExitCK
  imports SYNTHYRION_NICompCK.Synthyrion_NICompCK SYNTHYRION_InboxK.Synthyrion_InboxKExit
begin

datatype xact2 = XA xact | XE nat

definition ABORTED :: nat where "ABORTED = 0"

section \<open>The exit, row by row\<close>

fun bounce_row :: "nat => (nat * nat) list => xtk => xtk" where
  "bounce_row u [] k = k"
| "bounce_row u ((f, m) # r) k = (if f \<noteq> u then bounce_row u r k
     else bounce_row u r (if INBOX_SLOTS <= length (xi k) then k
                          else k(| xi := xi k @ [DBounce m], xr := (if xcheld k \<or> xw k \<noteq> None then xr k else True) |)))"

definition abort_row :: "nat => xtk => xtk" where
  "abort_row x k = (case xs k of
      Some sl => (if srecv sl = x \<and> \<not> sfault sl
                  then k(| xs := None, xc := CDone ABORTED, xr := (if xf k \<or> xw k \<noteq> None then xr k else True) |) else k)
    | None => k)"

definition retire_row :: "nat => xtk => nat => xtk => xtk" where
  "retire_row x kx u k ==
     (let k1 = bounce_row u (undelivered (xi kx)) k;
          k2 = k1(| xi := filter (\<lambda>d. \<not> (\<exists>m. d = DCall x m)) (xi k1) |);
          k3 = abort_row x k2
      in k3(| xh := (if xh k3 = Some x then None else xh k3) |))"

definition unlink_unbind :: "nat => ntf => ntf" where
  "unlink_unbind x nf = nf(| nwaiters := filter (\<lambda>w. w \<noteq> x) (nwaiters nf), nbound := (if nbound nf = Some x then None else nbound nf) |)"

definition xretire :: "xst => nat => xst" where
  "xretire s x = (case xt s x of None => s
      | Some kx => s(| xt := (\<lambda>u. if u = x then None else map_option (retire_row x kx u) (xt s u)),
                      xn := (\<lambda>n. map_option (unlink_unbind x) (xn s n)) |))"

definition killing :: "cst => nat => bool" where
  "killing c t == \<exists>k. ct c t = Some k \<and> \<not> cheld k \<and> (chand k = None \<or> (\<exists>h. chand k = Some h \<and> \<not> (h \<in> dom (ct c) \<and> h \<noteq> t)))"

definition badge_auth :: "(nat => nat => bool) => kst => bool" where
  "badge_auth ep s == \<forall>u k f m b. cs s u = Some k \<longrightarrow> DBadged f m b \<in> set (inbox k) \<longrightarrow> ep f u"

lemma badge_authD: "badge_auth ep s ==> cs s u = Some k ==> DBadged f m b \<in> set (inbox k) ==> ep f u"
  unfolding badge_auth_def by blast

lemma badge_auth_cong:
  assumes "\<And>u. map_option inbox (cs a u) = map_option inbox (cs b u)"
  shows "badge_auth ep a = badge_auth ep b"
proof -
  have dir: "\<And>a b. (\<And>u. map_option inbox (cs a u) = map_option inbox (cs b u)) ==> badge_auth ep a ==> badge_auth ep b"
  proof -
    fix a b :: kst
    assume H: "\<And>u. map_option inbox (cs a u) = map_option inbox (cs b u)" and I: "badge_auth ep a"
    show "badge_auth ep b" unfolding badge_auth_def
    proof (intro allI impI)
      fix u k f m bb assume Hk: "cs b u = Some k" "DBadged f m bb \<in> set (inbox k)"
      from H[of u] Hk(1) obtain k0 where k0: "cs a u = Some k0" "inbox k0 = inbox k" by (cases "cs a u") auto
      have "DBadged f m bb \<in> set (inbox k0)" using Hk(2) k0(2) by simp
      then show "ep f u" using badge_authD[OF I k0(1)] by blast
    qed
  qed
  show ?thesis using dir[of a b] dir[of b a] assms by metis
qed

section \<open>Facts about the row functions\<close>

lemma bounce_row_other: "u \<notin> fst ` set L ==> bounce_row u L k = k"
  by (induction L arbitrary: k) auto

lemma bounce_step_fields:
  "xw (if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := r' |)) = xw k"
  "xg (if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := r' |)) = xg k"
  "xs (if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := r' |)) = xs k"
  "xf (if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := r' |)) = xf k"
  "xc (if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := r' |)) = xc k"
  "xh (if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := r' |)) = xh k"
  "xq (if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := r' |)) = xq k"
  "xrs (if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := r' |)) = xrs k"
  "xo (if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := r' |)) = xo k"
  by simp_all

lemma bounce_row_keeps:
  "xw (bounce_row u L k) = xw k \<and> xg (bounce_row u L k) = xg k \<and> xs (bounce_row u L k) = xs k \<and> xf (bounce_row u L k) = xf k
   \<and> xc (bounce_row u L k) = xc k \<and> xh (bounce_row u L k) = xh k \<and> xq (bounce_row u L k) = xq k \<and> xrs (bounce_row u L k) = xrs k
   \<and> xo (bounce_row u L k) = xo k"
proof (induction L arbitrary: k)
  case Nil then show ?case by simp
next
  case (Cons p r)
  obtain f m where p: "p = (f, m)" by (cases p)
  show ?case
  proof (cases "f = u")
    case False then show ?thesis using Cons p by simp
  next
    case True
    let ?k' = "(if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := (if xcheld k \<or> xw k \<noteq> None then xr k else True) |))"
    have e: "bounce_row u (p # r) k = bounce_row u r ?k'" using p True by simp
    have "xw ?k' = xw k \<and> xg ?k' = xg k \<and> xs ?k' = xs k \<and> xf ?k' = xf k \<and> xc ?k' = xc k \<and> xh ?k' = xh k \<and> xq ?k' = xq k \<and> xrs ?k' = xrs k \<and> xo ?k' = xo k"
      by simp
    then show ?thesis using e Cons.IH[of ?k'] by simp
  qed
qed

lemma bounce_row_inbox: "d \<in> set (xi (bounce_row u L k)) ==> d \<in> set (xi k) \<or> (\<exists>m. d = DBounce m)"
proof (induction L arbitrary: k)
  case Nil then show ?case by simp
next
  case (Cons p r)
  obtain f m where p: "p = (f, m)" by (cases p)
  show ?case
  proof (cases "f = u")
    case False then show ?thesis using Cons p by simp
  next
    case True
    let ?k' = "(if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := (if xcheld k \<or> xw k \<noteq> None then xr k else True) |))"
    have e: "bounce_row u (p # r) k = bounce_row u r ?k'" using p True by simp
    have "d \<in> set (xi ?k') ==> d \<in> set (xi k) \<or> (\<exists>m. d = DBounce m)" by (auto split: if_splits)
    then show ?thesis using e Cons.IH[of ?k'] Cons.prems by auto
  qed
qed

lemma bounce_row_run: "xr (bounce_row u L k) = xr k \<or> \<not> (xcheld k \<or> xw k \<noteq> None)"
proof (induction L arbitrary: k)
  case Nil then show ?case by simp
next
  case (Cons p r)
  obtain f m where p: "p = (f, m)" by (cases p)
  show ?case
  proof (cases "f = u")
    case False then show ?thesis using Cons p by simp
  next
    case True
    let ?k' = "(if INBOX_SLOTS <= length (xi k) then k else k(| xi := xi k @ [DBounce m], xr := (if xcheld k \<or> xw k \<noteq> None then xr k else True) |))"
    have e: "bounce_row u (p # r) k = bounce_row u r ?k'" using p True by simp
    have h: "xcheld ?k' = xcheld k" "xw ?k' = xw k" by (simp_all add: xcheld_def)
    have r1: "xr ?k' = xr k \<or> \<not> (xcheld k \<or> xw k \<noteq> None)" by (cases "INBOX_SLOTS <= length (xi k)") simp_all
    from Cons.IH[of ?k'] show ?thesis using e h r1 by metis
  qed
qed

lemma retire_row_keeps:
  "xw (retire_row x kx u k) = xw k" "xg (retire_row x kx u k) = xg k" "xf (retire_row x kx u k) = xf k" "xq (retire_row x kx u k) = xq k"
  "xrs (retire_row x kx u k) = xrs k" "xo (retire_row x kx u k) = xo k"
  using bounce_row_keeps[of u "undelivered (xi kx)" k]
  by (auto simp: retire_row_def Let_def abort_row_def split: option.splits if_splits)

lemma retire_row_inbox:
  "d \<in> set (xi (retire_row x kx u k)) ==> d \<in> set (xi k) \<or> (\<exists>m. d = DBounce m)"
  by (auto simp: retire_row_def Let_def abort_row_def split: option.splits if_splits dest: bounce_row_inbox)

lemma retire_row_slot: "xs (retire_row x kx u k) = xs k \<or> xs (retire_row x kx u k) = None"
  using bounce_row_keeps[of u "undelivered (xi kx)" k] by (auto simp: retire_row_def Let_def abort_row_def split: option.splits if_splits)

lemma retire_row_handler: "xh (retire_row x kx u k) = xh k \<or> xh (retire_row x kx u k) = None"
  using bounce_row_keeps[of u "undelivered (xi kx)" k] by (auto simp: retire_row_def Let_def abort_row_def split: option.splits if_splits)

lemma retire_row_slot_receiver:
  "xs (retire_row x kx u k) = Some sl ==> xs k = Some sl"
  using bounce_row_keeps[of u "undelivered (xi kx)" k] by (auto simp: retire_row_def Let_def abort_row_def split: option.splits if_splits)

lemma retire_row_unchanged:
  assumes "u \<notin> fst ` set (undelivered (xi kx))" "\<forall>m. DCall x m \<notin> set (xi k)"
          "\<forall>sl. xs k = Some sl \<longrightarrow> \<not> (srecv sl = x \<and> \<not> sfault sl)" "xh k \<noteq> Some x"
  shows "retire_row x kx u k = k"
proof -
  have b: "bounce_row u (undelivered (xi kx)) k = k" by (rule bounce_row_other[OF assms(1)])
  have f: "filter (\<lambda>d. \<not> (\<exists>m. d = DCall x m)) (xi k) = xi k" using assms(2) by (auto simp: filter_id_conv)
  have a: "abort_row x k = k" using assms(3) by (auto simp: abort_row_def split: option.splits)
  show ?thesis using b f a assms(4) by (simp add: retire_row_def Let_def)
qed

lemma unlink_unbind_unchanged:
  "x \<notin> set (nwaiters nf) ==> nbound nf \<noteq> Some x ==> unlink_unbind x nf = nf"
proof -
  assume H: "x \<notin> set (nwaiters nf)" "nbound nf \<noteq> Some x"
  have f: "filter (\<lambda>w. w \<noteq> x) (nwaiters nf) = nwaiters nf" by (rule filter_True) (use H(1) in auto)
  show ?thesis using f H(2) by (simp add: unlink_unbind_def)
qed

section \<open>The kill guard and the call component without the kill branch\<close>

context xcomp_policy
begin

section \<open>The call component without the kill branch\<close>

definition ckeep2 :: "cst => cst => bool" where
  "ckeep2 c1 c2 == \<forall>u. ((ct c2 u = None) = (ct c1 u = None)) \<and>
      (\<forall>r. ct c2 u = Some r \<longrightarrow> (\<exists>r0. ct c1 u = Some r0 \<and> cwn r = cwn r0 \<and> chand r = chand r0
            \<and> (\<forall>d. (\<forall>f m. d \<noteq> DCall f m) \<longrightarrow> d \<in> set (cin r) \<longrightarrow> d \<in> set (cin r0))))"

lemma ckeep2_refl: "ckeep2 c c" unfolding ckeep2_def by (auto intro: exI)

lemma ckeep2_trans2:
  assumes "ckeep2 c1 c2" "ckeep2 c2 c3" shows "ckeep2 c1 c3"
  unfolding ckeep2_def
proof (intro allI conjI impI)
  fix u show "(ct c3 u = None) = (ct c1 u = None)" using assms unfolding ckeep2_def by metis
next
  fix u r assume H: "ct c3 u = Some r"
  from assms(2) H obtain r1 where r1: "ct c2 u = Some r1" "cwn r = cwn r1" "chand r = chand r1"
    "\<forall>d. (\<forall>f m. d \<noteq> DCall f m) \<longrightarrow> d \<in> set (cin r) \<longrightarrow> d \<in> set (cin r1)" unfolding ckeep2_def by blast
  from assms(1) r1(1) obtain r0 where r0: "ct c1 u = Some r0" "cwn r1 = cwn r0" "chand r1 = chand r0"
    "\<forall>d. (\<forall>f m. d \<noteq> DCall f m) \<longrightarrow> d \<in> set (cin r1) \<longrightarrow> d \<in> set (cin r0)" unfolding ckeep2_def by blast
  show "\<exists>r0. ct c1 u = Some r0 \<and> cwn r = cwn r0 \<and> chand r = chand r0 \<and> (\<forall>d. (\<forall>f m. d \<noteq> DCall f m) \<longrightarrow> d \<in> set (cin r) \<longrightarrow> d \<in> set (cin r0))"
    using r0 r1 by metis
qed

lemma ckeep2_modc:
  assumes "\<And>kk. ct s v = Some kk ==> cwn (f kk) = cwn kk \<and> chand (f kk) = chand kk \<and> (\<forall>d. (\<forall>fr m. d \<noteq> DCall fr m) \<longrightarrow> d \<in> set (cin (f kk)) \<longrightarrow> d \<in> set (cin kk))"
  shows "ckeep2 s (modc s v f)"
  unfolding ckeep2_def
proof (intro allI conjI impI)
  fix u show "(ct (modc s v f) u = None) = (ct s u = None)" by (auto simp: ct_modc)
next
  fix u r assume H: "ct (modc s v f) u = Some r"
  show "\<exists>r0. ct s u = Some r0 \<and> cwn r = cwn r0 \<and> chand r = chand r0 \<and> (\<forall>d. (\<forall>fr m. d \<noteq> DCall fr m) \<longrightarrow> d \<in> set (cin r) \<longrightarrow> d \<in> set (cin r0))"
  proof (cases "u = v")
    case True
    then obtain kk where kk: "ct s v = Some kk" "r = f kk" using H by (auto simp: ct_modc)
    show ?thesis using assms[OF kk(1)] kk True by auto
  next
    case False then show ?thesis using H by (auto simp: ct_modc)
  qed
qed

lemma cstep_ckeep2:
  assumes H: "\<forall>t. a = AFault t \<longrightarrow> \<not> killing c t"
  shows "ckeep2 c (nic.cstep c a)"
proof (cases a)
  case (ACall x t m g)
  show ?thesis
  proof (cases "ep x t")
    case False then show ?thesis using ACall by (simp add: ckeep2_refl)
  next
    case True
    from call_cases[of c x t m g] show ?thesis
    proof
      assume "snd (call_k c x t m g) = c" then show ?thesis using ACall True by (simp add: ckeep2_refl)
    next
      assume "\<exists>kc kt. ct c x = Some kc \<and> ct c t = Some kt \<and> t \<noteq> x \<and> snd (call_k c x t m g) = modc (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |)))) x
        (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |))"
      then obtain E: "snd (call_k c x t m g) = modc (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |)))) x
        (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |))" by blast
      have k1: "ckeep2 c (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |))))"
        by (rule ckeep2_modc) (auto simp: cwake_def)
      have k2: "ckeep2 (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |)))) (modc (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |)))) x
        (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |)))"
        by (rule ckeep2_modc) simp
      show ?thesis using ACall True E ckeep2_trans2[OF k1 k2] by simp
    qed
  qed
next
  case (AReply w cl sq m)
  from reply_cases[of c w cl sq m] show ?thesis
  proof
    assume "snd (reply_k c w cl sq m True) = c" then show ?thesis using AReply by (simp add: ckeep2_refl)
  next
    assume "\<exists>kc sl. ct c cl = Some kc \<and> cslot kc = Some sl \<and> sseq sl = sq \<and> srecv sl = w \<and> snd (reply_k c w cl sq m True) =
       modc c cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))"
    then obtain kc sl where kc0: "ct c cl = Some kc" and sl0: "cslot kc = Some sl" and E: "snd (reply_k c w cl sq m True) = modc c cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))" by blast
    have "ckeep2 c (modc c cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |))))"
      by (rule ckeep2_modc) (auto simp: cwake_def)
    then show ?thesis using AReply E by simp
  qed
next
  case (ACollect x)
  from collect_cases[of c x] show ?thesis
  proof
    assume "snd (collect_k c x) = c" then show ?thesis using ACollect by (simp add: ckeep2_refl)
  next
    assume "\<exists>k m. ct c x = Some k \<and> ccall k = CDone m \<and> snd (collect_k c x) = modc c x (\<lambda>k. k(| ccall := CIdle |))"
    then obtain E: "snd (collect_k c x) = modc c x (\<lambda>k. k(| ccall := CIdle |))" by blast
    have "ckeep2 c (modc c x (\<lambda>k. k(| ccall := CIdle |)))" by (rule ckeep2_modc) simp
    then show ?thesis using ACollect E by simp
  qed
next
  case (AFault tk)
  from fault_cases[of c tk] show ?thesis
  proof (elim disjE)
    assume "snd (raise_fault_k c tk) = c" then show ?thesis using AFault by (simp add: ckeep2_refl)
  next
    assume "\<exists>k. ct c tk = Some k \<and> \<not> cheld k \<and> (chand k = None \<or> (\<exists>h. chand k = Some h \<and> \<not> (h \<in> dom (ct c) \<and> h \<noteq> tk))) \<and> snd (raise_fault_k c tk) = c(| ct := (ct c)(tk := None) |)"
    then obtain k where kk: "ct c tk = Some k" and nh: "\<not> cheld k" and kc: "chand k = None \<or> (\<exists>h. chand k = Some h \<and> \<not> (h \<in> dom (ct c) \<and> h \<noteq> tk))" by blast
    have "killing c tk" unfolding killing_def using kk nh kc by blast
    then show ?thesis using H AFault by simp
  next
    assume "\<exists>k h. ct c tk = Some k \<and> \<not> cheld k \<and> chand k = Some h \<and> h \<in> dom (ct c) \<and> h \<noteq> tk \<and> snd (raise_fault_k c tk) =
      modc (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake"
    then obtain h where E: "snd (raise_fault_k c tk) = modc (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1,
         cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake" by blast
    have k1: "ckeep2 c (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |)))"
      by (rule ckeep2_modc) simp
    have k2: "ckeep2 (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |)))
        (modc (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake)"
      by (rule ckeep2_modc) (simp add: cwake_def)
    show ?thesis using AFault E ckeep2_trans2[OF k1 k2] by simp
  qed
next
  case (ARestart r tk)
  show ?thesis
  proof (cases "rs r tk")
    case False then show ?thesis using ARestart by (simp add: ckeep2_refl)
  next
    case True
    from restart_cases[of c tk] show ?thesis
    proof
      assume "snd (restart_k c tk True) = c" then show ?thesis using ARestart True by (simp add: ckeep2_refl)
    next
      assume "\<exists>k. ct c tk = Some k \<and> cfault k \<and> snd (restart_k c tk True) =
        modc c tk (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest k + 1 |)))"
      then obtain E: "snd (restart_k c tk True) = modc c tk (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest k + 1 |)))" by blast
      have "ckeep2 c (modc c tk (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest k + 1 |))))"
        by (rule ckeep2_modc) (simp add: cwake_def)
      then show ?thesis using ARestart True E by simp
    qed
  qed
next
  case (ARecv w ft)
  from receive_cases[of c w ft] show ?thesis
  proof (elim disjE)
    assume "snd (receive_k c w ft) = c" then show ?thesis using ARecv by (simp add: ckeep2_refl)
  next
    assume "\<exists>k. ct c w = Some k \<and> oldest_fault c w ft \<and> snd (receive_k c w ft) = modc c ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))"
    then obtain E: "snd (receive_k c w ft) = modc c ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))" by blast
    have "ckeep2 c (modc c ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |)))" by (rule ckeep2_modc) simp
    then show ?thesis using ARecv E by simp
  next
    assume "\<exists>k fr msg r kf sl. ct c w = Some k \<and> \<not> oldest_fault c w ft \<and> cin k = DCall fr msg # r \<and> ct c fr = Some kf \<and> cslot kf = Some sl \<and>
       snd (receive_k c w ft) = modc c w (\<lambda>k. k(| cin := r |))"
    then obtain k fr msg r where kk: "ct c w = Some k" and ci: "cin k = DCall fr msg # r" and E: "snd (receive_k c w ft) = modc c w (\<lambda>k. k(| cin := r |))" by blast
    have "ckeep2 c (modc c w (\<lambda>k. k(| cin := r |)))"
      by (rule ckeep2_modc) (use kk ci in auto)
    then show ?thesis using ARecv E by simp
  qed
qed

lemma ca_view2:
  assumes H: "\<forall>t. a = AFault t \<longrightarrow> \<not> killing (vck s) t"
  shows "vck (wck s (nic.cstep (vck s) a)) = nic.cstep (vck s) a"
proof (rule vck_wck)
  fix u show "(ct (nic.cstep (vck s) a) u = None) = (xt s u = None)"
    using cstep_ckeep2[OF H] unfolding ckeep2_def by (auto simp: ct_vck)
next
  fix u r assume R: "ct (nic.cstep (vck s) a) u = Some r"
  from cstep_ckeep2[OF H] R obtain r0 where r0: "ct (vck s) u = Some r0" "cwn r = cwn r0" unfolding ckeep2_def by blast
  from vck_row[OF r0(1)] obtain u0 where "xt s u = Some u0" "cwn r0 = (xw u0 \<noteq> None)" by blast
  then show "\<exists>u0. xt s u = Some u0 \<and> cwn r = (xw u0 \<noteq> None)" using r0(2) by auto
qed

section \<open>The invariant without hndc\<close>

definition bound_back :: "nst => bool" where
  "bound_back n == \<forall>m nf b. ntfs n m = Some nf \<longrightarrow> nbound nf = Some b \<longrightarrow> flow (dm b) (nd m)"

definition xinv2 :: "xst => bool" where
  "xinv2 s == inbox_auth ep (vik s) \<and> badge_auth ep (vik s) \<and> nin.ninv (vnk s) \<and> bound_back (vnk s) \<and> nic.cinvc (vck s)"

lemma xinv2D1: "xinv2 s ==> inbox_auth ep (vik s)" unfolding xinv2_def by blast
lemma xinv2D2: "xinv2 s ==> badge_auth ep (vik s)" unfolding xinv2_def by blast
lemma xinv2D3: "xinv2 s ==> nin.ninv (vnk s)" unfolding xinv2_def by blast
lemma xinv2D4: "xinv2 s ==> bound_back (vnk s)" unfolding xinv2_def by blast
lemma xinv2D5: "xinv2 s ==> nic.cinvc (vck s)" unfolding xinv2_def by blast

definition ckrow :: "xtk => ctk" where
  "ckrow u == (| cin = xi u, crun = xr u, ccall = xc u, cslot = xs u, cfault = xf u, cwn = (xw u \<noteq> None), chand = xh u, crest = xrs u, cseq = xq u |)"

lemma ct_vck2: "ct (vck s) t = map_option ckrow (xt s t)" by (cases "xt s t") (simp_all add: ct_vck ckrow_def)

section \<open>The exit keeps the call / fault invariant of the rows it settles\<close>

lemma retire_row_noabort:
  assumes "\<not> (\<exists>sl. xs k = Some sl \<and> srecv sl = x \<and> \<not> sfault sl)"
  shows "xs (retire_row x kx u k) = xs k" "xc (retire_row x kx u k) = xc k" "xr (retire_row x kx u k) = xr k \<or> \<not> (xcheld k \<or> xw k \<noteq> None)"
proof -
  have b: "xs (bounce_row u (undelivered (xi kx)) k) = xs k" "xc (bounce_row u (undelivered (xi kx)) k) = xc k"
    "xw (bounce_row u (undelivered (xi kx)) k) = xw k" "xf (bounce_row u (undelivered (xi kx)) k) = xf k"
    using bounce_row_keeps[of u "undelivered (xi kx)" k] by blast+
  have r: "xr (bounce_row u (undelivered (xi kx)) k) = xr k \<or> \<not> (xcheld k \<or> xw k \<noteq> None)" by (rule bounce_row_run)
  have a: "abort_row x (bounce_row u (undelivered (xi kx)) k(| xi := filter (\<lambda>d. \<not> (\<exists>m. d = DCall x m)) (xi (bounce_row u (undelivered (xi kx)) k)) |))
        = bounce_row u (undelivered (xi kx)) k(| xi := filter (\<lambda>d. \<not> (\<exists>m. d = DCall x m)) (xi (bounce_row u (undelivered (xi kx)) k)) |)"
    using assms b(1) by (auto simp: abort_row_def split: option.splits)
  show "xs (retire_row x kx u k) = xs k" "xc (retire_row x kx u k) = xc k" "xr (retire_row x kx u k) = xr k \<or> \<not> (xcheld k \<or> xw k \<noteq> None)"
    using a b r by (simp_all add: retire_row_def Let_def)
qed

lemma retire_row_abort:
  assumes "xs k = Some sl" "srecv sl = x" "\<not> sfault sl" "xf k = False" "xw k = None"
  shows "xs (retire_row x kx u k) = None" "xc (retire_row x kx u k) = CDone ABORTED" "xr (retire_row x kx u k) = True"
proof -
  have b: "xs (bounce_row u (undelivered (xi kx)) k) = xs k" "xw (bounce_row u (undelivered (xi kx)) k) = xw k" "xf (bounce_row u (undelivered (xi kx)) k) = xf k"
    using bounce_row_keeps[of u "undelivered (xi kx)" k] by blast+
  show "xs (retire_row x kx u k) = None" "xc (retire_row x kx u k) = CDone ABORTED" "xr (retire_row x kx u k) = True"
    using assms b by (simp_all add: retire_row_def Let_def abort_row_def)
qed

lemma retire_row_cinvc:
  assumes ro: "row_ok (ckrow k)" and ra: "nic.rauth u (ckrow k)"
  shows "row_ok (ckrow (retire_row x kx u k))" and "nic.rauth u (ckrow (retire_row x kx u k))"
proof -
  let ?w = "retire_row x kx u k"
  have keeps: "xw ?w = xw k" "xf ?w = xf k" "xq ?w = xq k" using retire_row_keeps[of x kx u k] by blast+
  have sl: "xs ?w = xs k \<or> xs ?w = None" by (rule retire_row_slot)
  have rec: "\<And>sl'. xs ?w = Some sl' ==> xs k = Some sl'" by (rule retire_row_slot_receiver)
  have inb: "\<And>f m. DCall f m \<in> set (xi ?w) ==> DCall f m \<in> set (xi k)" using retire_row_inbox[of _ x kx u k] by auto
  have hnd: "xh ?w = xh k \<or> xh ?w = None" by (rule retire_row_handler)
  show "nic.rauth u (ckrow ?w)"
  proof -
    from ra have r1: "\<forall>sl. xs k = Some sl \<longrightarrow> nic.auth u (srecv sl)" and r2: "\<forall>f m. DCall f m \<in> set (xi k) \<longrightarrow> nic.auth f u"
      and r3: "\<forall>h. xh k = Some h \<longrightarrow> nic.auth u h" unfolding nic.rauth_def ckrow_def by auto
    have "\<forall>sl. xs ?w = Some sl \<longrightarrow> nic.auth u (srecv sl)" using r1 rec by blast
    moreover have "\<forall>f m. DCall f m \<in> set (xi ?w) \<longrightarrow> nic.auth f u" using r2 inb by blast
    moreover have "\<forall>h. xh ?w = Some h \<longrightarrow> nic.auth u h" using r3 hnd by auto
    ultimately show ?thesis unfolding nic.rauth_def ckrow_def by simp
  qed
  show "row_ok (ckrow ?w)"
  proof (cases "\<exists>sl. xs k = Some sl \<and> srecv sl = x \<and> \<not> sfault sl")
    case True
    then obtain sl where s: "xs k = Some sl" "srecv sl = x" "\<not> sfault sl" by blast
    from ro s have w1: "xc k = CWaiting" by (simp add: row_ok_def ckrow_def)
    from ro w1 have w2: "xf k = False" "xw k = None" by (auto simp: row_ok_def ckrow_def)
    have ab: "xs ?w = None" "xc ?w = CDone ABORTED" using retire_row_abort[OF s w2] by simp_all
    show ?thesis using ab keeps by (simp add: row_ok_def ckrow_def w2)
  next
    case False
    note na = retire_row_noabort[OF False]
    show ?thesis
    proof -
      have "xs ?w = xs k" "xc ?w = xc k" using na by blast+
      then show ?thesis using ro keeps na(3) by (auto simp: row_ok_def ckrow_def xcheld_def)
    qed
  qed
qed

section \<open>Rows and objects of the retired state\<close>

lemma xt_retire:
  "xt (xretire s x) u = (case xt s x of None => xt s u | Some kx => if u = x then None else map_option (retire_row x kx u) (xt s u))"
  by (cases "xt s x") (simp_all add: xretire_def)

lemma xn_retire:
  "xn (xretire s x) n = (case xt s x of None => xn s n | Some kx => map_option (unlink_unbind x) (xn s n))"
  by (cases "xt s x") (simp_all add: xretire_def)

lemma wg_retire:
  assumes "xt s x = Some kx"
  shows "wg (vnk (xretire s x)) u = (if u = x then None else wg (vnk s) u)"
  using assms by (cases "xt s u") (auto simp: wg_def tks_vnk xt_retire retire_row_keeps)

lemma vik_row_of: "xt s u = Some u0 ==> \<exists>r. cs (vik s) u = Some r \<and> inbox r = xi u0"
  by (simp add: cs_vik)

lemma retire_inbox_auth:
  assumes I: "inbox_auth ep (vik s)"
  shows "inbox_auth ep (vik (xretire s x))"
  unfolding inbox_auth_def
proof (intro allI impI)
  fix u k f m assume H: "cs (vik (xretire s x)) u = Some k" "DMsg f m \<in> set (inbox k)"
  show "ep f u"
  proof (cases "xt s x")
    case None
    then have e: "xretire s x = s" by (simp add: xretire_def)
    have H1: "cs (vik s) u = Some k" using H(1) e by simp
    show ?thesis using inbox_authD[OF I H1 H(2)] .
  next
    case (Some kx)
    from vik_row[OF H(1)] obtain u1 where u1: "xt (xretire s x) u = Some u1" "inbox k = xi u1" by blast
    from u1(1) Some obtain u0 where u0: "xt s u = Some u0" "u1 = retire_row x kx u u0" by (auto simp: xt_retire split: if_splits)
    have "DMsg f m \<in> set (xi u0)" using H(2) u1(2) u0(2) retire_row_inbox[of "DMsg f m" x kx u u0] by auto
    from vik_row_of[OF u0(1)] obtain r where r: "cs (vik s) u = Some r" "inbox r = xi u0" by blast
    then show ?thesis using inbox_authD[OF I r(1)] `DMsg f m \<in> set (xi u0)` by simp
  qed
qed

lemma retire_badge_auth:
  assumes I: "badge_auth ep (vik s)"
  shows "badge_auth ep (vik (xretire s x))"
  unfolding badge_auth_def
proof (intro allI impI)
  fix u k f m b assume H: "cs (vik (xretire s x)) u = Some k" "DBadged f m b \<in> set (inbox k)"
  show "ep f u"
  proof (cases "xt s x")
    case None
    then have e: "xretire s x = s" by (simp add: xretire_def)
    have H1: "cs (vik s) u = Some k" using H(1) e by simp
    show ?thesis using badge_authD[OF I H1 H(2)] .
  next
    case (Some kx)
    from vik_row[OF H(1)] obtain u1 where u1: "xt (xretire s x) u = Some u1" "inbox k = xi u1" by blast
    from u1(1) Some obtain u0 where u0: "xt s u = Some u0" "u1 = retire_row x kx u u0" by (auto simp: xt_retire split: if_splits)
    have "DBadged f m b \<in> set (xi u0)" using H(2) u1(2) u0(2) retire_row_inbox[of "DBadged f m b" x kx u u0] by auto
    from vik_row_of[OF u0(1)] obtain r where r: "cs (vik s) u = Some r" "inbox r = xi u0" by blast
    then show ?thesis using badge_authD[OF I r(1)] `DBadged f m b \<in> set (xi u0)` by simp
  qed
qed

lemma retire_ninv:
  assumes I: "nin.ninv (vnk s)"
  shows "nin.ninv (vnk (xretire s x))"
proof (cases "xt s x")
  case None then show ?thesis using I by (simp add: xretire_def)
next
  case (Some kx)
  have nt: "\<And>n. ntfs (vnk (xretire s x)) n = map_option (unlink_unbind x) (ntfs (vnk s) n)" using Some by (simp add: xn_retire)
  have wgx: "\<And>u. wg (vnk (xretire s x)) u = (if u = x then None else wg (vnk s) u)" using wg_retire[OF Some] .
  have i1: "inv_n (vnk s)" and iw: "\<forall>n nf w. ntfs (vnk s) n = Some nf \<longrightarrow> w \<in> set (nwaiters nf) \<longrightarrow> wt w n"
    and ib: "\<forall>n nf b. ntfs (vnk s) n = Some nf \<longrightarrow> nbound nf = Some b \<longrightarrow> flow (nd n) (dm b)" using I unfolding nin.ninv_def by blast+
  have a1: "\<forall>n nf. ntfs (vnk (xretire s x)) n = Some nf \<longrightarrow> nwaiters nf \<noteq> [] \<longrightarrow> nword nf = 0"
  proof (intro allI impI)
    fix n nf assume H: "ntfs (vnk (xretire s x)) n = Some nf" "nwaiters nf \<noteq> []"
    from H(1) nt obtain nf0 where nf0: "ntfs (vnk s) n = Some nf0" "nf = unlink_unbind x nf0" by (auto simp: unlink_unbind_def)
    have "nwaiters nf0 \<noteq> []" using H(2) nf0(2) by (auto simp: unlink_unbind_def)
    then show "nword nf = 0" using i1 nf0 unfolding inv_n_def by (auto simp: unlink_unbind_def)
  qed
  have a2: "\<forall>n nf. ntfs (vnk (xretire s x)) n = Some nf \<longrightarrow> distinct (nwaiters nf)"
  proof (intro allI impI)
    fix n nf assume H: "ntfs (vnk (xretire s x)) n = Some nf"
    from H nt obtain nf0 where nf0: "ntfs (vnk s) n = Some nf0" "nf = unlink_unbind x nf0" by (auto simp: unlink_unbind_def)
    then show "distinct (nwaiters nf)" using i1 unfolding inv_n_def by (auto simp: unlink_unbind_def)
  qed
  have a3: "\<forall>n nf w. ntfs (vnk (xretire s x)) n = Some nf \<longrightarrow> w \<in> set (nwaiters nf) \<longrightarrow> wg (vnk (xretire s x)) w = Some (Some n, GWait)"
  proof (intro allI impI)
    fix n nf w assume H: "ntfs (vnk (xretire s x)) n = Some nf" "w \<in> set (nwaiters nf)"
    from H(1) nt obtain nf0 where nf0: "ntfs (vnk s) n = Some nf0" "nf = unlink_unbind x nf0" by (auto simp: unlink_unbind_def)
    have w: "w \<in> set (nwaiters nf0)" "w \<noteq> x" using H(2) nf0(2) by (auto simp: unlink_unbind_def)
    have "wg (vnk s) w = Some (Some n, GWait)" using i1 nf0(1) w(1) unfolding inv_n_def by blast
    then show "wg (vnk (xretire s x)) w = Some (Some n, GWait)" using wgx w(2) by simp
  qed
  have a4: "\<forall>w n g. wg (vnk (xretire s x)) w = Some (Some n, g) \<longrightarrow> (\<exists>nf. ntfs (vnk (xretire s x)) n = Some nf \<and> w \<in> set (nwaiters nf))"
  proof (intro allI impI)
    fix w n g assume H: "wg (vnk (xretire s x)) w = Some (Some n, g)"
    then have wx: "w \<noteq> x" using wgx by (auto split: if_splits)
    then have "wg (vnk s) w = Some (Some n, g)" using H wgx by simp
    then obtain nf0 where nf0: "ntfs (vnk s) n = Some nf0" "w \<in> set (nwaiters nf0)" using i1 unfolding inv_n_def by blast
    show "\<exists>nf. ntfs (vnk (xretire s x)) n = Some nf \<and> w \<in> set (nwaiters nf)" using nt nf0 wx by (auto simp: unlink_unbind_def)
  qed
  have a5: "\<forall>n nf w. ntfs (vnk (xretire s x)) n = Some nf \<longrightarrow> w \<in> set (nwaiters nf) \<longrightarrow> wt w n"
  proof (intro allI impI)
    fix n nf w assume H: "ntfs (vnk (xretire s x)) n = Some nf" "w \<in> set (nwaiters nf)"
    from H(1) nt obtain nf0 where nf0: "ntfs (vnk s) n = Some nf0" "nf = unlink_unbind x nf0" by (auto simp: unlink_unbind_def)
    then show "wt w n" using iw H(2) by (auto simp: unlink_unbind_def)
  qed
  have a6: "\<forall>n nf b. ntfs (vnk (xretire s x)) n = Some nf \<longrightarrow> nbound nf = Some b \<longrightarrow> flow (nd n) (dm b)"
  proof (intro allI impI)
    fix n nf b assume H: "ntfs (vnk (xretire s x)) n = Some nf" "nbound nf = Some b"
    from H(1) nt obtain nf0 where nf0: "ntfs (vnk s) n = Some nf0" "nf = unlink_unbind x nf0" by (auto simp: unlink_unbind_def)
    have "nbound nf0 = Some b" using H(2) nf0(2) by (auto simp: unlink_unbind_def split: if_splits)
    then show "flow (nd n) (dm b)" using ib nf0(1) by blast
  qed
  show ?thesis unfolding nin.ninv_def inv_n_def using a1 a2 a3 a4 a5 a6 by blast
qed

lemma retire_bound_back:
  assumes I: "bound_back (vnk s)"
  shows "bound_back (vnk (xretire s x))"
  unfolding bound_back_def
proof (intro allI impI)
  fix m nf b assume H: "ntfs (vnk (xretire s x)) m = Some nf" "nbound nf = Some b"
  show "flow (dm b) (nd m)"
  proof (cases "xt s x")
    case None then show ?thesis using H I by (simp add: xretire_def bound_back_def)
  next
    case (Some kx)
    from H(1) Some obtain nf0 where nf0: "ntfs (vnk s) m = Some nf0" "nf = unlink_unbind x nf0" by (auto simp: xn_retire unlink_unbind_def)
    have "nbound nf0 = Some b" using H(2) nf0(2) by (auto simp: unlink_unbind_def split: if_splits)
    then show ?thesis using I nf0(1) unfolding bound_back_def by blast
  qed
qed

lemma retire_cinvc:
  assumes I: "nic.cinvc (vck s)"
  shows "nic.cinvc (vck (xretire s x))"
  unfolding nic.cinvc_def inv_c_def
proof (intro conjI allI impI)
  fix t kk assume H: "ct (vck (xretire s x)) t = Some kk"
  show "row_ok kk"
  proof (cases "xt s x")
    case None then show ?thesis using H nic.cinvcD1[OF I] by (simp add: xretire_def inv_c_def)
  next
    case (Some kx)
    from H have "xt (xretire s x) t \<noteq> None" by (auto simp: ct_vck2)
    then obtain u1 where u1: "xt (xretire s x) t = Some u1" by auto
    from u1 Some obtain u0 where u0: "xt s t = Some u0" "u1 = retire_row x kx t u0" by (auto simp: xt_retire split: if_splits)
    have kk: "kk = ckrow u1" using H u1 by (simp add: ct_vck2)
    have ro: "row_ok (ckrow u0)" using nic.cinvcD1[OF I] u0(1) by (auto simp: inv_c_def ct_vck2)
    have ra: "nic.rauth t (ckrow u0)" using nic.cinvcD2[OF I, of t "ckrow u0"] u0(1) by (simp add: ct_vck2)
    show ?thesis using retire_row_cinvc(1)[OF ro ra] kk u0(2) by simp
  qed
next
  fix t kk assume H: "ct (vck (xretire s x)) t = Some kk"
  show "nic.rauth t kk"
  proof (cases "xt s x")
    case None then show ?thesis using H nic.cinvcD2[OF I] by (simp add: xretire_def)
  next
    case (Some kx)
    from H have "xt (xretire s x) t \<noteq> None" by (auto simp: ct_vck2)
    then obtain u1 where u1: "xt (xretire s x) t = Some u1" by auto
    from u1 Some obtain u0 where u0: "xt s t = Some u0" "u1 = retire_row x kx t u0" by (auto simp: xt_retire split: if_splits)
    have kk: "kk = ckrow u1" using H u1 by (simp add: ct_vck2)
    have ro: "row_ok (ckrow u0)" using nic.cinvcD1[OF I] u0(1) by (auto simp: inv_c_def ct_vck2)
    have ra: "nic.rauth t (ckrow u0)" using nic.cinvcD2[OF I, of t "ckrow u0"] u0(1) by (simp add: ct_vck2)
    show ?thesis using retire_row_cinvc(2)[OF ro ra] kk u0(2) by simp
  qed
qed

theorem xretire_inv: "xinv2 s ==> xinv2 (xretire s x)"
  unfolding xinv2_def using retire_inbox_auth retire_badge_auth retire_ninv retire_bound_back retire_cinvc by blast

section \<open>The actions with the exit\<close>

fun kill_of :: "xact => xst => nat option" where
  "kill_of (XC (AFault t)) s = (if killing (vck s) t then Some t else None)"
| "kill_of a s = None"

fun xactor2 :: "xact2 => nat" where
  "xactor2 (XA a) = xactor a" | "xactor2 (XE x) = x"

fun xstep2 :: "xst => xact2 => xst" where
  "xstep2 s (XA a) = (case kill_of a s of Some t => xretire s t | None => xstep s a)"
| "xstep2 s (XE x) = xretire s x"

lemma nokill_hyp:
  assumes "kill_of (XC c) s = None"
  shows "\<forall>t. c = AFault t \<longrightarrow> \<not> killing (vck s) t"
proof (intro allI impI)
  fix t assume "c = AFault t"
  then show "\<not> killing (vck s) t" using assms by (auto split: if_splits)
qed

lemma bound_back_cong: "ntfs a = ntfs b ==> bound_back a = bound_back b"
  by (simp add: bound_back_def)

lemma recv_cases2:
  assumes "recv_k k c obj fp = (r0, k')"
  shows "k' = k \<or> (\<exists>f. k' = release (modk k c (\<lambda>x. x(| inbox := tl (inbox_of k c) |))) f)"
  using assms by (auto simp: recv_k_def split: dlv.splits list.splits if_splits)

lemma ik_badge:
  assumes K: "nik.nstep k a = k'" and I: "badge_auth ep k"
  shows "badge_auth ep k'"
  unfolding badge_auth_def
proof (intro allI impI)
  fix u kk f m b assume H: "cs k' u = Some kk" "DBadged f m b \<in> set (inbox kk)"
  show "ep f u"
  proof (cases a)
    case (ASend x t mm bb)
    show ?thesis
    proof (cases "ep x t")
      case False
      then have e: "k' = k" using K ASend by (simp add: nik.nstep.simps)
      then show ?thesis using badge_authD[OF I] H by simp
    next
      case True
      show ?thesis
      proof (cases "send_k k x t mm bb")
        case (SDone k2)
        have e: "k' = k2" using K ASend True SDone by (simp add: nik.nstep.simps)
        from send_inbox_sets[OF SDone] H e obtain k0 where k0: "cs k u = Some k0" and
          d: "DBadged f m b \<in> set (inbox k0) \<or> (u = t \<and> DBadged f m b = (if bb = 0 then DMsg x mm else DBadged x mm bb))" by blast
        show ?thesis
        proof (cases "DBadged f m b \<in> set (inbox k0)")
          case True then show ?thesis using badge_authD[OF I k0] by blast
        next
          case False
          then have "u = t" "DBadged f m b = (if bb = 0 then DMsg x mm else DBadged x mm bb)" using d by auto
          then show ?thesis using `ep x t` by (cases "bb = 0") auto
        qed
      next
        case SInvalid
        then have e: "k' = k" using K ASend True by (simp add: nik.nstep.simps)
        then show ?thesis using badge_authD[OF I] H by simp
      next
        case SWouldBlock
        then have e: "k' = k" using K ASend True by (simp add: nik.nstep.simps)
        then show ?thesis using badge_authD[OF I] H by simp
      qed
    qed
  next
    case (ARecv c obj fp)
    obtain r0 k2 where R: "recv_k k c obj fp = (r0, k2)" by (cases "recv_k k c obj fp") auto
    have e: "k' = k2" using K ARecv R by (simp add: nik.nstep.simps)
    from recv_cases2[OF R] show ?thesis
    proof
      assume "k2 = k" then have "k' = k" using e by simp
      then show ?thesis using badge_authD[OF I] H by simp
    next
      assume "\<exists>f. k2 = release (modk k c (\<lambda>x. x(| inbox := tl (inbox_of k c) |))) f"
      then obtain g where g: "k2 = release (modk k c (\<lambda>x. x(| inbox := tl (inbox_of k c) |))) g" by blast
      from H e g have H1: "cs (release (modk k c (\<lambda>x. x(| inbox := tl (inbox_of k c) |))) g) u = Some kk" by simp
      then obtain k0 where k0: "cs k u = Some k0" "DBadged f m b \<in> set (inbox kk) ==> DBadged f m b \<in> set (inbox k0)"
        using H(2) by (cases "cs k u") (auto simp: release_cs cs_modk inbox_of_def in_tl split: if_splits list.splits)
      show ?thesis using badge_authD[OF I k0(1)] k0(2) H(2) by blast
    qed
  qed
qed

lemma nnstep_nbound:
  assumes "nin.nnstep n0 a = n1" "ntfs n1 m = Some nf"
  shows "\<exists>nf0. ntfs n0 m = Some nf0 \<and> nbound nf = nbound nf0"
proof (cases a)
  case (NSig x n b)
  show ?thesis
  proof (cases "sig x n")
    case False then show ?thesis using assms NSig by (auto simp: nin.nnstep.simps)
  next
    case True
    have e: "n1 = snd (signal_k n0 x n b True)" using assms(1) NSig True by (simp add: nin.nnstep.simps)
    then show ?thesis using assms(2)
      by (cases "nwaiters (the (ntfs n0 n))")
         (auto simp: signal_k_def raise_k_def handoff_def wake_def ntfs_upd_n split: option.splits list.splits if_splits)
  qed
next
  case (NWait w n)
  show ?thesis
  proof (cases "wt w n")
    case False then show ?thesis using assms NWait by (auto simp: nin.nnstep.simps)
  next
    case True
    have e: "n1 = snd (wait_k n0 w n True)" using assms(1) NWait True by (simp add: nin.nnstep.simps)
    then show ?thesis using assms(2)
      by (auto simp: wait_k_def ntfs_upd_n tks_upd_t split: option.splits if_splits prod.splits)
  qed
qed

section \<open>The invariant is kept by every action\<close>

lemma xstep2_inv_nokill:
  assumes I: "xinv2 s" and nk: "kill_of a s = None"
  shows "xinv2 (xstep s a)"
proof (cases a)
  case (XI a')
  obtain k' where K: "nik.nstep (vik s) a' = k'" by blast
  have V: "vik (wik s k') = k'"
  proof (rule vik_wik)
    fix u show "(cs k' u = None) = (xt s u = None)" using ik_shape(1)[OF K, of u] by (simp add: cs_vik)
  next
    fix u r assume R: "cs k' u = Some r"
    from ik_shape(2)[OF K R] obtain r0 where r0: "cs (vik s) u = Some r0" "held r = held r0" by blast
    from vik_row[OF r0(1)] obtain u0 where "xt s u = Some u0" "held r0 = (xcheld u0 \<or> xw u0 \<noteq> None)" by blast
    then show "\<exists>u0. xt s u = Some u0 \<and> held r = (xcheld u0 \<or> xw u0 \<noteq> None)" using r0(2) by auto
  qed
  have a1: "inbox_auth ep (vik (wik s k'))" using V nik.nstep_inv[OF xinv2D1[OF I], of a'] K by simp
  have a2: "badge_auth ep (vik (wik s k'))" using V ik_badge[OF K xinv2D2[OF I]] by simp
  have a3: "nin.ninv (vnk (wik s k'))"
    by (rule iffD1[OF ninv_cong[of "vnk s" "vnk (wik s k')"]]) (use xinv2D3[OF I] wg_wik in simp_all)
  have a4: "bound_back (vnk (wik s k'))" using xinv2D4[OF I] bound_back_cong[of "vnk s" "vnk (wik s k')"] by simp
  have a5: "nic.cinvc (vck (wik s k'))" by (rule ia_cinvc[OF xinv2D5[OF I] K])
  show ?thesis using a1 a2 a3 a4 a5 XI K unfolding xinv2_def by simp
next
  case (XN a')
  obtain n' where K: "nin.nnstep (vnk s) a' = n'" by blast
  have C: "cross_nk (vnk s)" by (rule cross_from_cinvc[OF xinv2D5[OF I]])
  have V: "vnk (wnk s n') = n'"
  proof (rule vnk_wnk)
    fix u show "(tks n' u = None) = (xt s u = None)" using nk_shape(1)[OF xinv2D3[OF I] C K, of u] by (simp add: tks_vnk)
  next
    fix u r assume R: "tks n' u = Some r"
    from nk_shape(2)[OF xinv2D3[OF I] C K R] obtain r0 where r0: "tks (vnk s) u = Some r0" "theld r = theld r0" by blast
    from vnk_row[OF r0(1)] obtain u0 where "xt s u = Some u0" "theld r0 = xcheld u0" by blast
    then show "\<exists>u0. xt s u = Some u0 \<and> theld r = xcheld u0" using r0(2) by auto
  qed
  have a1: "inbox_auth ep (vik (wnk s n'))"
    by (rule iffD1[OF inbox_auth_cong[of "vik s" "vik (wnk s n')"]]) (use xinv2D1[OF I] inbox_vik_wnk in simp_all)
  have a2: "badge_auth ep (vik (wnk s n'))"
    by (rule iffD1[OF badge_auth_cong[of "vik s" "vik (wnk s n')"]]) (use xinv2D2[OF I] inbox_vik_wnk in simp_all)
  have a3: "nin.ninv (vnk (wnk s n'))" using V nin.nnstep_inv[OF xinv2D3[OF I], of a'] K by simp
  have a4: "bound_back (vnk (wnk s n'))"
  proof -
    have "bound_back n'" unfolding bound_back_def
    proof (intro allI impI)
      fix m nf b assume H: "ntfs n' m = Some nf" "nbound nf = Some b"
      from nnstep_nbound[OF K H(1)] obtain nf0 where nf0: "ntfs (vnk s) m = Some nf0" "nbound nf = nbound nf0" by blast
      show "flow (dm b) (nd m)" using xinv2D4[OF I] nf0 H(2) unfolding bound_back_def by auto
    qed
    then show ?thesis using V by simp
  qed
  have a5: "nic.cinvc (vck (wnk s n'))" by (rule na_cinvc[OF xinv2D5[OF I] K xinv2D3[OF I]])
  show ?thesis using a1 a2 a3 a4 a5 XN K unfolding xinv2_def by simp
next
  case (XC c)
  have H: "\<forall>t. c = AFault t \<longrightarrow> \<not> killing (vck s) t" by (rule nokill_hyp) (use nk XC in simp)
  let ?c = "nic.cstep (vck s) c"
  have V: "vck (wck s ?c) = ?c" by (rule ca_view2[OF H])
  have kp: "ckeep2 (vck s) ?c" by (rule cstep_ckeep2[OF H])
  have a1: "inbox_auth ep (vik (wck s ?c))" unfolding inbox_auth_def
  proof (intro allI impI)
    fix t kk f m assume Hk: "cs (vik (wck s ?c)) t = Some kk" and D: "DMsg f m \<in> set (inbox kk)"
    from vik_row[OF Hk] obtain u1 where u1: "xt (wck s ?c) t = Some u1" "inbox kk = xi u1" by blast
    have cr: "ct (vck (wck s ?c)) t = Some (ckrow u1)" using u1 by (simp add: ct_vck2)
    then have cc: "ct ?c t = Some (ckrow u1)" using V by simp
    have kpt: "\<forall>r. ct ?c t = Some r \<longrightarrow> (\<exists>r0. ct (vck s) t = Some r0 \<and> (\<forall>d. (\<forall>f m. d \<noteq> DCall f m) \<longrightarrow> d \<in> set (cin r) \<longrightarrow> d \<in> set (cin r0)))"
      using kp unfolding ckeep2_def by blast
    from mp[OF spec[OF kpt] cc] obtain r0 where r0: "ct (vck s) t = Some r0" "\<forall>d. (\<forall>f m. d \<noteq> DCall f m) \<longrightarrow> d \<in> set (cin (ckrow u1)) \<longrightarrow> d \<in> set (cin r0)"
      by auto
    from r0(1) obtain u0 where u0: "xt s t = Some u0" "r0 = ckrow u0" by (cases "xt s t") (auto simp: ct_vck2)
    have "DMsg f m \<in> set (xi u0)" using r0(2) u0(2) D u1(2) by (auto simp: ckrow_def)
    from vik_row_of[OF u0(1)] obtain r where r: "cs (vik s) t = Some r" "inbox r = xi u0" by blast
    show "ep f t" using inbox_authD[OF xinv2D1[OF I] r(1)] `DMsg f m \<in> set (xi u0)` r(2) by simp
  qed
  have a2: "badge_auth ep (vik (wck s ?c))" unfolding badge_auth_def
  proof (intro allI impI)
    fix t kk f m b assume Hk: "cs (vik (wck s ?c)) t = Some kk" and D: "DBadged f m b \<in> set (inbox kk)"
    from vik_row[OF Hk] obtain u1 where u1: "xt (wck s ?c) t = Some u1" "inbox kk = xi u1" by blast
    have cr: "ct (vck (wck s ?c)) t = Some (ckrow u1)" using u1 by (simp add: ct_vck2)
    then have cc: "ct ?c t = Some (ckrow u1)" using V by simp
    have kpt: "\<forall>r. ct ?c t = Some r \<longrightarrow> (\<exists>r0. ct (vck s) t = Some r0 \<and> (\<forall>d. (\<forall>f m. d \<noteq> DCall f m) \<longrightarrow> d \<in> set (cin r) \<longrightarrow> d \<in> set (cin r0)))"
      using kp unfolding ckeep2_def by blast
    from mp[OF spec[OF kpt] cc] obtain r0 where r0: "ct (vck s) t = Some r0" "\<forall>d. (\<forall>f m. d \<noteq> DCall f m) \<longrightarrow> d \<in> set (cin (ckrow u1)) \<longrightarrow> d \<in> set (cin r0)"
      by auto
    from r0(1) obtain u0 where u0: "xt s t = Some u0" "r0 = ckrow u0" by (cases "xt s t") (auto simp: ct_vck2)
    have "DBadged f m b \<in> set (xi u0)" using r0(2) u0(2) D u1(2) by (auto simp: ckrow_def)
    from vik_row_of[OF u0(1)] obtain r where r: "cs (vik s) t = Some r" "inbox r = xi u0" by blast
    show "ep f t" using badge_authD[OF xinv2D2[OF I] r(1)] `DBadged f m b \<in> set (xi u0)` r(2) by simp
  qed
  have a3: "nin.ninv (vnk (wck s ?c))"
    by (rule iffD1[OF ninv_cong[of "vnk s" "vnk (wck s ?c)"]]) (use xinv2D3[OF I] wg_wck in simp_all)
  have a4: "bound_back (vnk (wck s ?c))" using xinv2D4[OF I] bound_back_cong[of "vnk s" "vnk (wck s ?c)"] by simp
  have a5: "nic.cinvc (vck (wck s ?c))" using V nic.cstep_inv[OF xinv2D5[OF I], of c] by simp
  show ?thesis using a1 a2 a3 a4 a5 XC unfolding xinv2_def by simp
qed

theorem xstep2_inv: "xinv2 s ==> xinv2 (xstep2 s act)"
proof (cases act)
  case (XA a)
  assume I: "xinv2 s"
  show ?thesis
  proof (cases "kill_of a s")
    case None then show ?thesis using XA xstep2_inv_nokill[OF I None] by simp
  next
    case (Some t) then show ?thesis using XA xretire_inv[OF I] by simp
  qed
next
  case (XE x)
  assume I: "xinv2 s"
  show ?thesis using XE xretire_inv[OF I] by simp
qed
section \<open>Local respect and step consistency of the actions without the exit\<close>

lemma xstep_lr_nokill:
  assumes I: "xinv2 s" and nf: "\<not> flow (dm (xactor act)) D"
  shows "xeqv D s (xstep s act)"
proof (cases act)
  case (XI a)
  have nfa: "\<not> flow (dm (nik.actor a)) D" using nf XI by simp
  have e: "nik.eqv D (vik s) (nik.nstep (vik s) a)" by (rule nik.nstep_local_respect[OF xinv2D1[OF I] nfa])
  show ?thesis unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "cs (nik.nstep (vik s) a) u = cs (vik s) u" using e du by (simp add: nik.eqv_def)
    then have "xt (wik s (nik.nstep (vik s) a)) u = xt s u" by (rule wik_same_row)
    then show "xt s u = xt (xstep s act) u" using XI by simp
  next
    fix m assume "nd m = D" then show "xn s m = xn (xstep s act) m" using XI by simp
  qed
next
  case (XN a)
  have nfa: "\<not> flow (dm (nin.nactor a)) D" using nf XN by simp
  have e: "nin.eqv D (vnk s) (nin.nnstep (vnk s) a)" by (rule nin.nnstep_local_respect[OF xinv2D3[OF I] nfa])
  show ?thesis unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "tks (nin.nnstep (vnk s) a) u = tks (vnk s) u" using e du by (simp add: nin.eqv_def)
    then have "xt (wnk s (nin.nnstep (vnk s) a)) u = xt s u" by (rule wnk_same_row)
    then show "xt s u = xt (xstep s act) u" using XN by simp
  next
    fix m assume dmm: "nd m = D"
    have "ntfs (nin.nnstep (vnk s) a) m = ntfs (vnk s) m" using e dmm by (simp add: nin.eqv_def)
    then show "xn s m = xn (xstep s act) m" using XN by simp
  qed
next
  case (XC a)
  have nfa: "\<not> flow (dm (nic.cactor a)) D" using nf XC by simp
  have e: "nic.ceqv D (vck s) (nic.cstep (vck s) a)" by (rule nic.cstep_local_respect[OF xinv2D5[OF I] nfa])
  show ?thesis unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "ct (nic.cstep (vck s) a) u = ct (vck s) u" using e du by (simp add: nic.ceqv_def)
    then have "xt (wck s (nic.cstep (vck s) a)) u = xt s u" by (rule wck_same_row)
    then show "xt s u = xt (xstep s act) u" using XC by simp
  next
    fix m assume "nd m = D" then show "xn s m = xn (xstep s act) m" using XC by simp
  qed
qed



lemma xstep_sc_nokill:
  assumes I: "xinv2 s" "xinv2 t" and src: "\<forall>v. flow v (dm (xactor act)) \<longrightarrow> xeqv v s t" and eD: "xeqv D s t"
  shows "xeqv D (xstep s act) (xstep t act)"
proof (cases act)
  case (XI a)
  have c1: "nik.eqv D (nik.nstep (vik s) a) (nik.nstep (vik t) a)"
    by (rule nik.nstep_step_consistency[OF xinv2D1[OF I(1)] xinv2D1[OF I(2)] _ xeqv_views(1)[OF eD]])
       (use src XI xeqv_views(1) in simp)
  show ?thesis unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "xt s u = xt t u" using eD du by (simp add: xeqv_def)
    moreover have "cs (nik.nstep (vik s) a) u = cs (nik.nstep (vik t) a) u" using c1 du by (simp add: nik.eqv_def)
    ultimately have "xt (wik s (nik.nstep (vik s) a)) u = xt (wik t (nik.nstep (vik t) a)) u" by (rule wik_det)
    then show "xt (xstep s act) u = xt (xstep t act) u" using XI by simp
  next
    fix m assume dmm: "nd m = D"
    have "xn s m = xn t m" using eD dmm by (simp add: xeqv_def)
    then show "xn (xstep s act) m = xn (xstep t act) m" using XI by simp
  qed
next
  case (XN a)
  have c1: "nin.eqv D (nin.nnstep (vnk s) a) (nin.nnstep (vnk t) a)"
    by (rule nin.nnstep_step_consistency[OF xinv2D3[OF I(1)] xinv2D3[OF I(2)] _ xeqv_views(2)[OF eD]])
       (use src XN xeqv_views(2) in simp)
  show ?thesis unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "xt s u = xt t u" using eD du by (simp add: xeqv_def)
    moreover have "tks (nin.nnstep (vnk s) a) u = tks (nin.nnstep (vnk t) a) u" using c1 du by (simp add: nin.eqv_def)
    ultimately have "xt (wnk s (nin.nnstep (vnk s) a)) u = xt (wnk t (nin.nnstep (vnk t) a)) u" by (rule wnk_det)
    then show "xt (xstep s act) u = xt (xstep t act) u" using XN by simp
  next
    fix m assume dmm: "nd m = D"
    have "ntfs (nin.nnstep (vnk s) a) m = ntfs (nin.nnstep (vnk t) a) m" using c1 dmm by (simp add: nin.eqv_def)
    then show "xn (xstep s act) m = xn (xstep t act) m" using XN by simp
  qed
next
  case (XC a)
  have c1: "nic.ceqv D (nic.cstep (vck s) a) (nic.cstep (vck t) a)"
    by (rule nic.cstep_step_consistency[OF xinv2D5[OF I(1)] xinv2D5[OF I(2)] _ xeqv_views(3)[OF eD]])
       (use src XC xeqv_views(3) in simp)
  show ?thesis unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "xt s u = xt t u" using eD du by (simp add: xeqv_def)
    moreover have "ct (nic.cstep (vck s) a) u = ct (nic.cstep (vck t) a) u" using c1 du by (simp add: nic.ceqv_def)
    ultimately have "xt (wck s (nic.cstep (vck s) a)) u = xt (wck t (nic.cstep (vck t) a)) u" by (rule wck_det)
    then show "xt (xstep s act) u = xt (xstep t act) u" using XC by simp
  next
    fix m assume dmm: "nd m = D"
    have "xn s m = xn t m" using eD dmm by (simp add: xeqv_def)
    then show "xn (xstep s act) m = xn (xstep t act) m" using XC by simp
  qed
qed

section \<open>The exit: local respect, step consistency, the kill guard\<close>

lemma undelivered_mem:
  "(f, m) \<in> set (undelivered l) ==> DMsg f m \<in> set l \<or> (\<exists>b. DBadged f m b \<in> set l)"
proof (induction l)
  case Nil then show ?case by simp
next
  case (Cons d r)
  show ?case using Cons by (cases d) auto
qed

lemma retire_neighbor:
  assumes I: "xinv2 s" and kx: "xt s x = Some kx" and u0: "xt s u = Some u0" and ne: "retire_row x kx u u0 \<noteq> u0"
  shows "flow (dm x) (dm u)"
proof (rule ccontr)
  assume nf: "\<not> flow (dm x) (dm u)"
  have ct0: "ct (vck s) u = Some (ckrow u0)" using u0 by (simp add: ct_vck2)
  have ra: "nic.rauth u (ckrow u0)" using nic.cinvcD2[OF xinv2D5[OF I] ct0] .
  from vik_row_of[OF kx] obtain rx where rx: "cs (vik s) x = Some rx" "inbox rx = xi kx" by blast
  have c1: "u \<notin> fst ` set (undelivered (xi kx))"
  proof
    assume "u \<in> fst ` set (undelivered (xi kx))"
    then obtain m where m: "(u, m) \<in> set (undelivered (xi kx))" by auto
    from undelivered_mem[OF m] show False
    proof
      assume "DMsg u m \<in> set (xi kx)"
      then have "ep u x" using inbox_authD[OF xinv2D1[OF I] rx(1)] rx(2) by simp
      then show False using nik.ep_flow nf by blast
    next
      assume "\<exists>b. DBadged u m b \<in> set (xi kx)"
      then obtain b where "DBadged u m b \<in> set (xi kx)" by blast
      then have "ep u x" using badge_authD[OF xinv2D2[OF I] rx(1)] rx(2) by simp
      then show False using nik.ep_flow nf by blast
    qed
  qed
  have c2: "\<forall>m. DCall x m \<notin> set (xi u0)"
  proof (intro allI notI)
    fix m assume "DCall x m \<in> set (xi u0)"
    then have "nic.auth x u" using ra unfolding nic.rauth_def ckrow_def by auto
    then show False using nf by (simp add: nic.auth_def)
  qed
  have c3: "\<forall>sl. xs u0 = Some sl \<longrightarrow> \<not> (srecv sl = x \<and> \<not> sfault sl)"
  proof (intro allI impI notI)
    fix sl assume "xs u0 = Some sl" "srecv sl = x \<and> \<not> sfault sl"
    then have "nic.auth u x" using ra unfolding nic.rauth_def ckrow_def by auto
    then show False using nf by (simp add: nic.auth_def)
  qed
  have c4: "xh u0 \<noteq> Some x"
  proof
    assume "xh u0 = Some x"
    then have "nic.auth u x" using ra unfolding nic.rauth_def ckrow_def by auto
    then show False using nf by (simp add: nic.auth_def)
  qed
  have "retire_row x kx u u0 = u0" by (rule retire_row_unchanged[OF c1 c2 c3 c4])
  with ne show False by simp
qed

lemma retire_object_neighbor:
  assumes I: "xinv2 s" and nfo: "xn s n = Some nf" and ne: "unlink_unbind x nf \<noteq> nf"
  shows "flow (dm x) (nd n)"
proof -
  have nv: "ntfs (vnk s) n = Some nf" using nfo by simp
  have "x \<in> set (nwaiters nf) \<or> nbound nf = Some x" using ne unlink_unbind_unchanged by blast
  then show ?thesis
  proof
    assume "x \<in> set (nwaiters nf)"
    then have "wt x n" using nin.ninvD2[OF xinv2D3[OF I] nv] by blast
    then show ?thesis using nin.wt_flow by blast
  next
    assume "nbound nf = Some x"
    then show ?thesis using xinv2D4[OF I] nv unfolding bound_back_def by blast
  qed
qed

lemma xretire_local_respect:
  assumes I: "xinv2 s" and nf: "\<not> flow (dm x) D"
  shows "xeqv D s (xretire s x)"
proof (cases "xt s x")
  case None then show ?thesis by (simp add: xretire_def xeqv_def)
next
  case (Some kx)
  show ?thesis unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    show "xt s u = xt (xretire s x) u"
    proof (cases "u = x")
      case True then show ?thesis using du nf nik.flow_refl by auto
    next
      case False
      show ?thesis
      proof (cases "xt s u")
        case None then show ?thesis using Some False by (simp add: xt_retire)
      next
        case (Some u0)
        have "retire_row x kx u u0 = u0"
        proof (rule ccontr)
          assume "retire_row x kx u u0 \<noteq> u0"
          then have "flow (dm x) (dm u)" using retire_neighbor[OF I `xt s x = Some kx` `xt s u = Some u0`] by simp
          then show False using nf du by simp
        qed
        then show ?thesis using `xt s x = Some kx` Some False by (simp add: xt_retire)
      qed
    qed
  next
    fix m assume dmm: "nd m = D"
    show "xn s m = xn (xretire s x) m"
    proof (cases "xn s m")
      case None then show ?thesis using Some by (simp add: xn_retire)
      next
      case (Some nfo)
      have "unlink_unbind x nfo = nfo"
      proof (rule ccontr)
        assume "unlink_unbind x nfo \<noteq> nfo"
        then have "flow (dm x) (nd m)" using retire_object_neighbor[OF I `xn s m = Some nfo`] by simp
        then show False using nf dmm by simp
      qed
      then show ?thesis using `xt s x = Some kx` Some by (simp add: xn_retire)
    qed
  qed
qed

lemma xretire_step_consistency:
  assumes "xt s x = xt t x" and "xeqv D s t"
  shows "xeqv D (xretire s x) (xretire t x)"
proof (cases "xt s x")
  case None
  then have "xt t x = None" using assms(1) by simp
  then show ?thesis using None assms(2) by (simp add: xretire_def)
next
  case (Some kx)
  have tx: "xt t x = Some kx" using assms(1) Some by simp
  show ?thesis unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "xt s u = xt t u" using assms(2) du by (simp add: xeqv_def)
    then show "xt (xretire s x) u = xt (xretire t x) u" using Some tx by (simp add: xt_retire)
  next
    fix m assume dmm: "nd m = D"
    have "xn s m = xn t m" using assms(2) dmm by (simp add: xeqv_def)
    then show "xn (xretire s x) m = xn (xretire t x) m" using Some tx by (simp add: xn_retire)
  qed
qed

lemma killing_transfer:
  assumes e: "xt s tk = xt t tk" "\<And>h. (\<exists>k. ct (vck s) tk = Some k \<and> chand k = Some h) ==> xt s h = xt t h" and K: "killing (vck s) tk"
  shows "killing (vck t) tk"
proof -
  from K obtain k where k: "ct (vck s) tk = Some k" "\<not> cheld k"
    and kc: "chand k = None \<or> (\<exists>h. chand k = Some h \<and> \<not> (h \<in> dom (ct (vck s)) \<and> h \<noteq> tk))" unfolding killing_def by blast
  have kt: "ct (vck t) tk = Some k" using k(1) e(1) by (simp add: ct_vck2)
  show ?thesis unfolding killing_def
  proof (rule exI[of _ k], intro conjI)
    show "ct (vck t) tk = Some k" by (rule kt)
    show "\<not> cheld k" by (rule k(2))
    show "chand k = None \<or> (\<exists>h. chand k = Some h \<and> \<not> (h \<in> dom (ct (vck t)) \<and> h \<noteq> tk))"
    proof (cases "chand k")
      case None then show ?thesis by simp
    next
      case (Some h)
      have eh: "xt s h = xt t h" using e(2) k(1) Some by blast
      have "\<not> (h \<in> dom (ct (vck s)) \<and> h \<noteq> tk)" using kc Some by auto
      then have "\<not> (h \<in> dom (ct (vck t)) \<and> h \<noteq> tk)" using eh by (auto simp: dom_def ct_vck2)
      then show ?thesis using Some by auto
    qed
  qed
qed

lemma kill_of_SomeD: "kill_of a s = Some t ==> a = XC (AFault t)"
proof (cases a)
  case (XI x) then show "kill_of a s = Some t ==> ?thesis" by simp
next
  case (XN x) then show "kill_of a s = Some t ==> ?thesis" by simp
next
  case (XC c)
  show "kill_of a s = Some t ==> ?thesis" using XC by (cases c) (auto split: if_splits)
qed

lemma kill_of_eq:
  assumes I: "xinv2 s" "xinv2 t" and src: "\<forall>v. flow v (dm (xactor a)) \<longrightarrow> xeqv v s t"
  shows "kill_of a s = kill_of a t"
proof (cases a)
  case (XI x) then show ?thesis by simp
next
  case (XN x) then show ?thesis by simp
next
  case (XC c)
  show ?thesis
  proof (cases c)
    case (AFault tk)
    have a: "a = XC (AFault tk)" using XC AFault by simp
    have row: "xt s tk = xt t tk" using src a nik.flow_refl by (auto simp: xeqv_def)
    have hs: "\<And>h. (\<exists>k. ct (vck s) tk = Some k \<and> chand k = Some h) ==> xt s h = xt t h"
    proof -
      fix h assume "\<exists>k. ct (vck s) tk = Some k \<and> chand k = Some h"
      then obtain k where k: "ct (vck s) tk = Some k" "chand k = Some h" by blast
      have "nic.auth tk h" using nic.cinvcD2[OF xinv2D5[OF I(1)] k(1)] k(2) by (auto simp: nic.rauth_def)
      then have "flow (dm h) (dm tk)" by (simp add: nic.auth_def)
      then show "xt s h = xt t h" using src a by (auto simp: xeqv_def)
    qed
    have ht: "\<And>h. (\<exists>k. ct (vck t) tk = Some k \<and> chand k = Some h) ==> xt t h = xt s h"
    proof -
      fix h assume "\<exists>k. ct (vck t) tk = Some k \<and> chand k = Some h"
      then obtain k where k: "ct (vck t) tk = Some k" "chand k = Some h" by blast
      have "nic.auth tk h" using nic.cinvcD2[OF xinv2D5[OF I(2)] k(1)] k(2) by (auto simp: nic.rauth_def)
      then have "flow (dm h) (dm tk)" by (simp add: nic.auth_def)
      then show "xt t h = xt s h" using src a by (auto simp: xeqv_def)
    qed
    have "killing (vck s) tk = killing (vck t) tk"
      using killing_transfer[of s tk t] killing_transfer[of t tk s] row hs ht by metis
    then show ?thesis using AFault XC by simp
  qed (use XC in simp_all)
qed

section \<open>Local respect and step consistency with the exit\<close>

lemma xstep2_local_respect:
  assumes I: "xinv2 s" and nf: "\<not> flow (dm (xactor2 act)) D"
  shows "xeqv D s (xstep2 s act)"
proof (cases act)
  case (XA a)
  show ?thesis
  proof (cases "kill_of a s")
    case None
    have "\<not> flow (dm (xactor a)) D" using nf XA by simp
    then show ?thesis using xstep_lr_nokill[OF I] None XA by simp
  next
    case (Some t)
    have a: "a = XC (AFault t)" by (rule kill_of_SomeD[OF Some])
    have "\<not> flow (dm t) D" using nf XA a by simp
    then show ?thesis using xretire_local_respect[OF I] Some XA by simp
  qed
next
  case (XE x)
  have "\<not> flow (dm x) D" using nf XE by simp
  then show ?thesis using xretire_local_respect[OF I] XE by simp
qed

lemma xstep2_step_consistency:
  assumes I: "xinv2 s" "xinv2 t" and src: "\<forall>v. flow v (dm (xactor2 act)) \<longrightarrow> xeqv v s t" and eD: "xeqv D s t"
  shows "xeqv D (xstep2 s act) (xstep2 t act)"
proof (cases act)
  case (XA a)
  have src1: "\<forall>v. flow v (dm (xactor a)) \<longrightarrow> xeqv v s t" using src XA by simp
  have ke: "kill_of a s = kill_of a t" by (rule kill_of_eq[OF I src1])
  show ?thesis
  proof (cases "kill_of a s")
    case None
    then have "kill_of a t = None" using ke by simp
    then show ?thesis using xstep_sc_nokill[OF I src1 eD] None XA by simp
  next
    case (Some tk)
    have a: "a = XC (AFault tk)" by (rule kill_of_SomeD[OF Some])
    have "kill_of a t = Some tk" using ke Some by simp
    have row: "xt s tk = xt t tk" using src1 a nik.flow_refl by (auto simp: xeqv_def)
    show ?thesis using xretire_step_consistency[OF row eD] Some `kill_of a t = Some tk` XA by simp
  qed
next
  case (XE x)
  have row: "xt s x = xt t x" using src XE nik.flow_refl by (auto simp: xeqv_def)
  show ?thesis using xretire_step_consistency[OF row eD] XE by simp
qed

section \<open>The unwinding instance and the theorem\<close>

sublocale xnx: unwinding2 xstep2 "\<lambda>act. dm (xactor2 act)" flow xeqv xinv2
proof (unfold_locales)
  fix d show "flow d d" by (rule nik.flow_refl)
next
  fix d1 d2 d3 show "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3" by (rule nik.flow_trans)
next
  fix u s show "xeqv u s s" by (simp add: xeqv_def)
next
  fix u s t show "xeqv u s t ==> xeqv u t s" by (simp add: xeqv_def)
next
  fix u s t r show "xeqv u s t ==> xeqv u t r ==> xeqv u s r" by (simp add: xeqv_def)
next
  fix s a show "xinv2 s ==> xinv2 (xstep2 s a)" by (rule xstep2_inv)
next
  fix s a u show "xinv2 s ==> \<not> flow (dm (xactor2 a)) u ==> xeqv u s (xstep2 s a)" by (rule xstep2_local_respect)
next
  fix s t a u
  show "xinv2 s ==> xinv2 t ==> (\<forall>v. flow v (dm (xactor2 a)) \<longrightarrow> xeqv v s t) ==> xeqv u s t ==> xeqv u (xstep2 s a) (xstep2 t a)"
    by (rule xstep2_step_consistency)
qed

text \<open>THE THEOREM.  Run any list of actions (send, receive, signal, wait, call, reply, collect, fault, restart, receive-call, and the EXIT of a task; a fault of a task without a live handler is the exit)
  from two combined states that agree on every domain that may flow to [u]: the rows of [u]'s tasks and its notification objects are the same as after running only the actions of domains that may
  flow to [u].  NO assumption that tasks have live fault handlers.\<close>
theorem xexit_noninterference:
  assumes "xinv2 s" "xinv2 t" "\<forall>v. flow v u \<longrightarrow> xeqv v s t"
  shows "xeqv u (xnx.run s as) (xnx.run t (xnx.purge u as))"
  using xnx.noninterference[OF assms] .

corollary xexit_actions_that_cannot_flow_are_invisible:
  assumes "xinv2 s"
  shows "xeqv u (xnx.run s as) (xnx.run s (xnx.purge u as))"
proof -
  have "\<forall>v. flow v u \<longrightarrow> xeqv v s s" by (simp add: xeqv_def)
  from xexit_noninterference[OF assms assms this] show ?thesis .
qed

end

end

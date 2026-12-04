(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: INTEGRITY of the kernel-faithful IPC, notification and IRQ models (PROOF-ISABELLE, after step 3;
   coordinator order: integrity before step 4).  Imports Synthyrion_InboxK, Synthyrion_NtfnK, Synthyrion_IrqK; the older Synthyrion_Integrity*
   theories are untouched and are NOT claimed here.

   WHAT "INTEGRITY" MEANS HERE.  A user operation by task [a] changes ONLY the objects its capabilities authorise:
   every task row (or notification, or IRQ line) that differs between the state before and after is the actor
   itself or an object named by a capability the actor holds.  The capability check is done by the kernel BEFORE
   the model's operation runs (the model's operations take the result of that check as input), so each theorem
   is stated for an authority predicate and proves  changed objects  <=  actor  U  authorised objects.

   KERNEL ASSUMPTIONS, each theorem names its own:
   * send: the actor holds an Endpoint capability with WRITE whose object is the target task (cspace.rs:940-946,
     send_ids; badge = the capability's badge, cspace.rs:946-954).  [ep_auth a t]
   * recv: the endpoint object is the caller itself, i.e. no authority over any other task is used (lib.rs:1345);
     the only other row touched is the SENDER of the message read (release_sent, lib.rs:1797-1801), and a message
     from f sits in c's inbox only because f held an endpoint WRITE capability to c when it sent it
     (invariant inbox_auth below, preserved by send and recv).
   * signal: Notification capability with WRITE, non-zero badge (ipcx.rs:1004-1010); the tasks touched are the
     oldest waiter (nq_pop, 1516) and the bound task (ipcx.rs:1850-1853).  A task is in a waiter queue only
     because it held a READ capability on that notification when it waited (cs_wait, ipcx.rs:1893-1896); the
     bound task was bound with a Task WRITE and a Notification READ capability (cs_bind_notification, 1928).
   * wait: Notification capability with READ (ipcx.rs:1893-1896): only the caller's row and the notification.
   * IRQ: the handler capability names ONE line (irqctl.rs:316-321); delivery touches the bound notification only.
   NOT covered: capabilities themselves (CSpaceK), scheduling effects beyond the runnable flag, the hardware.
   No row F13b/F14/F16/F17 text is justified by this theory alone; see the NI theory and the row units. *)
theory Synthyrion_IntegK
  imports Synthyrion_InboxK Synthyrion_InboxKExit Synthyrion_NtfnK Synthyrion_IrqK
begin

unbundle bit_operations_syntax

section \<open>Send\<close>

definition changed_ik :: "kst => kst => nat set" where
  "changed_ik s s' = {u. cs s' u \<noteq> cs s u}"

text \<open>SEND changes only the sender's row and the target's row (cspace.rs:940-956 send_ids, lib.rs:1713-1749).\<close>
theorem send_integrity:
  assumes "send_k s a t m b = SDone s'"
  shows "changed_ik s s' \<subseteq> {a, t}"
  using assms by (auto simp: send_k_def changed_ik_def cs_modk split: option.splits if_splits)

text \<open>Under an endpoint-WRITE authority predicate, every changed row is the actor or a task the actor may send to.\<close>
corollary send_integrity_authorised:
  assumes "ep_auth a t" "send_k s a t m b = SDone s'"
  shows "changed_ik s s' \<subseteq> {u. u = a \<or> ep_auth a u}"
  using send_integrity[OF assms(2)] assms(1) by blast

text \<open>The target's row only GROWS by one delivery at the tail and may become runnable; the sender's row only
  gains one outstanding send.  No existing delivery is removed or rewritten.\<close>
theorem send_target_row:
  assumes "send_k s a t m b = SDone s'" "a \<noteq> t"
  shows "\<exists>k k'. cs s t = Some k \<and> cs s' t = Some k' \<and> (\<exists>d. inbox k' = inbox k @ [d] \<and> \<not> is_bounce d)
           \<and> outst k' = outst k \<and> held k' = held k"
  using assms by (auto simp: send_k_def cs_modk split: option.splits if_splits)

theorem send_sender_row:
  assumes "send_k s a t m b = SDone s'" "a \<noteq> t"
  shows "\<exists>k k'. cs s a = Some k \<and> cs s' a = Some k' \<and> inbox k' = inbox k \<and> outst k' = outst k + 1
           \<and> runnable k' = runnable k \<and> held k' = held k"
  using assms by (auto simp: send_k_def cs_modk split: option.splits if_splits)

section \<open>Receive\<close>

definition front_sender :: "dlv list => nat set" where
  "front_sender l = (case l of DMsg f m # r => {f} | _ => {})"

text \<open>RECV changes only the caller's row and, for a word message, the row of the task that sent it
  (lib.rs:1343-1364: pop_front, release_sent(from)).\<close>
theorem recv_integrity:
  assumes "recv_k s c obj fp = (r, s')"
  shows "changed_ik s s' \<subseteq> {c} \<union> front_sender (inbox_of s c)"
proof (cases "obj \<noteq> c \<or> fp \<or> front_rich (inbox_of s c)")
  case True then have "s' = s" using assms by (simp add: recv_k_def)
  then show ?thesis by (simp add: changed_ik_def)
next
  case False
  show ?thesis
  proof (cases "inbox_of s c")
    case Nil then have "s' = s" using assms False by (simp add: recv_k_def)
    then show ?thesis by (simp add: changed_ik_def)
  next
    case (Cons d rest)
    show ?thesis
    proof (cases d)
      case (DMsg f m)
      have e: "s' = release (modk s c (\<lambda>k. k(| inbox := rest |))) f" using assms False Cons DMsg by (simp add: recv_k_def)
      show ?thesis using e Cons DMsg by (auto simp: changed_ik_def release_cs cs_modk front_sender_def split: if_splits)
    next
      case (DBounce m)
      have e: "s' = release (modk s c (\<lambda>k. k(| inbox := rest |))) c" using assms False Cons DBounce by (simp add: recv_k_def)
      show ?thesis using e by (auto simp: changed_ik_def release_cs cs_modk split: if_splits)
    next
      case (DBadged x y z) then show ?thesis using assms False Cons by (simp add: front_rich_def)
    next
      case (DCall x y) then show ?thesis using assms False Cons by (simp add: front_rich_def)
    qed
  qed
qed

text \<open>A delivery in c's inbox from f exists only because f was authorised to send to c: this invariant is preserved
  by send (the actor is authorised) and by recv (it only removes deliveries).\<close>
definition inbox_auth :: "(nat => nat => bool) => kst => bool" where
  "inbox_auth ep s == \<forall>u k f m. cs s u = Some k \<longrightarrow> DMsg f m \<in> set (inbox k) \<longrightarrow> ep f u"

lemma inbox_authD: "inbox_auth ep s ==> cs s u = Some k ==> DMsg f m \<in> set (inbox k) ==> ep f u"
  unfolding inbox_auth_def by blast

theorem send_keeps_inbox_auth:
  assumes I: "inbox_auth ep s" and A: "ep a t" and S: "send_k s a t m 0 = SDone s'"
  shows "inbox_auth ep s'"
proof -
  from S obtain ks kt where ks: "cs s a = Some ks" and kt: "cs s t = Some kt"
    by (auto simp: send_k_def split: option.splits)
  show ?thesis unfolding inbox_auth_def
  proof (intro allI impI)
    fix u k f mm assume H: "cs s' u = Some k" "DMsg f mm \<in> set (inbox k)"
    from S have e: "s' = modk (modk s t (\<lambda>k. k(| inbox := inbox k @ [DMsg a m], runnable := (if held k then runnable k else True) |)))
                          a (\<lambda>k. k(| outst := outst k + 1 |))"
      using ks kt by (auto simp: send_k_def split: option.splits if_splits)
    show "ep f u"
    proof (cases "u = t")
      case True
      show ?thesis
      proof (cases "u = a")
        case True2: True
        have "cs s' u = Some (kt(| inbox := inbox kt @ [DMsg a m], runnable := (if held kt then runnable kt else True) |)(| outst := outst kt + 1 |))"
          using e True True2 kt by (simp add: cs_modk)
        then have "inbox k = inbox kt @ [DMsg a m]" using H(1) by simp
        then have "DMsg f mm \<in> set (inbox kt) \<or> (f = a \<and> mm = m)" using H(2) by auto
        then show ?thesis using I kt True A True2 by (auto simp: inbox_auth_def)
      next
        case False2: False
        have "cs s' u = Some (kt(| inbox := inbox kt @ [DMsg a m], runnable := (if held kt then runnable kt else True) |))"
          using e True False2 kt by (simp add: cs_modk)
        then have "inbox k = inbox kt @ [DMsg a m]" using H(1) by simp
        then have "DMsg f mm \<in> set (inbox kt) \<or> (f = a \<and> mm = m)" using H(2) by auto
        then show ?thesis using I kt True A by (auto simp: inbox_auth_def)
      qed
    next
      case False
      have ee: "cs s' u = (if u = a then map_option (\<lambda>k. k(| outst := outst k + 1 |)) (cs s u) else cs s u)"
        using e False by (simp add: cs_modk)
      have "\<exists>k0. cs s u = Some k0 \<and> inbox k = inbox k0"
      proof (cases "u = a")
        case True then show ?thesis using H(1) ee by (cases "cs s a") auto
      next
        case False then show ?thesis using H(1) ee by auto
      qed
      then obtain k0 where k0: "cs s u = Some k0" and ik: "inbox k = inbox k0" by blast
      have "DMsg f mm \<in> set (inbox k0)" using H(2) ik by simp
      then show ?thesis using inbox_authD[OF I k0] by blast
    qed
  qed
qed

theorem recv_keeps_inbox_auth:
  assumes I: "inbox_auth ep s" and R: "recv_k s c obj fp = (r, s')"
  shows "inbox_auth ep s'"
proof -
  have sub: "\<And>u k'. cs s' u = Some k' ==> \<exists>k. cs s u = Some k \<and> set (inbox k') \<subseteq> set (inbox k)"
  proof -
    fix u k' assume H: "cs s' u = Some k'"
    show "\<exists>k. cs s u = Some k \<and> set (inbox k') \<subseteq> set (inbox k)"
    proof (cases "obj \<noteq> c \<or> fp \<or> front_rich (inbox_of s c)")
      case True then have "s' = s" using R by (simp add: recv_k_def)
      then show ?thesis using H by auto
    next
      case False
      show ?thesis
      proof (cases "inbox_of s c")
        case Nil then have "s' = s" using R False by (simp add: recv_k_def)
        then show ?thesis using H by auto
      next
        case (Cons d rest)
        show ?thesis
        proof (cases d)
          case (DMsg f m)
          have e: "s' = release (modk s c (\<lambda>k. k(| inbox := rest |))) f" using R False Cons DMsg by (simp add: recv_k_def)
          show ?thesis using H e Cons by (cases "u = c") (auto simp: release_cs cs_modk inbox_of_def split: if_splits option.splits)
        next
          case (DBounce m)
          have e: "s' = release (modk s c (\<lambda>k. k(| inbox := rest |))) c" using R False Cons DBounce by (simp add: recv_k_def)
          show ?thesis using H e Cons by (cases "u = c") (auto simp: release_cs cs_modk inbox_of_def split: if_splits option.splits)
        next
          case (DBadged x y z) then show ?thesis using R False Cons by (simp add: front_rich_def)
        next
          case (DCall x y) then show ?thesis using R False Cons by (simp add: front_rich_def)
        qed
      qed
    qed
  qed
  show ?thesis unfolding inbox_auth_def
  proof (intro allI impI)
    fix u k f mm assume H: "cs s' u = Some k" "DMsg f mm \<in> set (inbox k)"
    from sub[OF H(1)] obtain k0 where "cs s u = Some k0" "set (inbox k) \<subseteq> set (inbox k0)" by blast
    moreover have "DMsg f mm \<in> set (inbox k0)" if "cs s u = Some k0" "set (inbox k) \<subseteq> set (inbox k0)" for k0 using that H(2) by blast
    ultimately show "ep f u" using inbox_authD[OF I] by blast
  qed
qed

text \<open>RECV integrity under the invariant: the changed rows are the caller and a task authorised to send to the caller.\<close>
corollary recv_integrity_authorised:
  assumes "inbox_auth ep s" "recv_k s c obj fp = (r, s')"
  shows "changed_ik s s' \<subseteq> {u. u = c \<or> ep u c}"
proof -
  have "changed_ik s s' \<subseteq> {c} \<union> front_sender (inbox_of s c)" by (rule recv_integrity[OF assms(2)])
  moreover have "front_sender (inbox_of s c) \<subseteq> {u. ep u c}"
  proof
    fix x assume "x \<in> front_sender (inbox_of s c)"
    then obtain m r' where "inbox_of s c = DMsg x m # r'" by (auto simp: front_sender_def split: list.splits dlv.splits)
    then show "x \<in> {u. ep u c}" using assms(1) by (cases "cs s c") (auto simp: inbox_of_def dest: inbox_authD)
  qed
  ultimately show ?thesis by blast
qed

section \<open>Signal and wait (Synthyrion_NtfnK)\<close>

definition changed_tks :: "nst => nst => nat set" where
  "changed_tks s s' = {u. tks s' u \<noteq> tks s u}"
definition changed_ntfs :: "nst => nst => nat set" where
  "changed_ntfs s s' = {m. ntfs s' m \<noteq> ntfs s m}"

lemma wake_changes: "changed_tks s (wake s t) \<subseteq> {t}" "changed_ntfs s (wake s t) = {}"
  by (auto simp: changed_tks_def changed_ntfs_def wake_def tks_upd_t)

lemma wake_bound_changes: "changed_tks s (wake_bound s b) \<subseteq> (case b of Some x => {x} | None => {})"
  "changed_ntfs s (wake_bound s b) = {}"
  by (cases b) (auto simp: changed_tks_def changed_ntfs_def wake_def tks_upd_t)

text \<open>SIGNAL (ipcx.rs:1832-1857 raise): only the notification, the oldest waiter and the bound task change.\<close>
theorem signal_integrity:
  "changed_ntfs s (raise_k s n b) \<subseteq> {n}"
  "changed_tks s (raise_k s n b) \<subseteq> (case ntfs s n of
        None => {}
      | Some nf => (case nwaiters nf of [] => {} | w # r => {w}) \<union> (case nbound nf of None => {} | Some x => {x}))"
proof -
  show "changed_ntfs s (raise_k s n b) \<subseteq> {n}"
    by (auto simp: changed_ntfs_def raise_k_def handoff_def ntfs_upd_n wake_def split: option.splits list.splits if_splits)
  show "changed_tks s (raise_k s n b) \<subseteq> (case ntfs s n of
        None => {}
      | Some nf => (case nwaiters nf of [] => {} | w # r => {w}) \<union> (case nbound nf of None => {} | Some x => {x}))"
    by (auto simp: changed_tks_def raise_k_def handoff_def wake_def tks_upd_t ntfs_upd_n
             split: option.splits list.splits if_splits)
qed

text \<open>WAIT (ipcx.rs:1893-1920): only the caller's row and the notification change.\<close>
theorem wait_integrity:
  assumes "wait_k s who n rd = (r, s')"
  shows "changed_tks s s' \<subseteq> {who}" "changed_ntfs s s' \<subseteq> {n}"
  using assms
  by (auto simp: wait_k_def changed_tks_def changed_ntfs_def ntfs_upd_n tks_upd_t split: option.splits if_splits prod.splits)

text \<open>A refused signal or wait changes NOTHING.\<close>
theorem refusals_change_nothing:
  "signal_k s caller n badge wr = (NDenied, s') ==> s' = s"
  "signal_k s caller n badge wr = (NInvalid, s') ==> s' = s"
  "wait_k s who n rd = (NDenied, s') ==> s' = s"
  "wait_k s who n rd = (NInvalid, s') ==> s' = s"
  by (auto simp: signal_k_def wait_k_def split: option.splits if_splits prod.splits)

section \<open>IRQ (Synthyrion_IrqK)\<close>

text \<open>An IRQ operation through a handler capability touches ONE line (the capability names it, irqctl.rs:316-321);
  revoke needs the control capability (irqctl.rs:353).\<close>
theorem irq_set_integrity:
  assumes "set_k s rw line gen sg n b = (r, s')"
  shows "\<forall>l. l \<noteq> line \<longrightarrow> ent s' l = ent s l \<and> bnd s' l = bnd s l" "msk s' = msk s" "ns s' = ns s" "ent s' = ent s"
  using assms by (auto simp: set_k_def hline_def split: hl.splits if_splits)

theorem irq_clear_ack_integrity:
  assumes "clear_k s rw line gen = (r, s')"
  shows "\<forall>l. l \<noteq> line \<longrightarrow> bnd s' l = bnd s l \<and> (l \<in> msk s') = (l \<in> msk s)" "ns s' = ns s"
  using assms by (auto simp: clear_k_def hline_def split: hl.splits if_splits)

theorem irq_fired_integrity:
  assumes "fired_k s line = (r, s')"
  shows "ent s' = ent s" "\<forall>l. l \<noteq> line \<longrightarrow> bnd s' l = bnd s l \<and> (l \<in> msk s') = (l \<in> msk s)"
        "changed_ntfs (ns s) (ns s') \<subseteq> (case bnd s line of None => {} | Some (n, b) => {n})"
        "changed_tks (ns s) (ns s') \<subseteq> (case bnd s line of None => {} | Some (n, b) =>
            (case ntfs (ns s) n of None => {} | Some nf => (case nwaiters nf of [] => {} | w # r => {w}) \<union> (case nbound nf of None => {} | Some x => {x})))"
proof -
  show "ent s' = ent s" using assms by (auto simp: fired_k_def split: option.splits prod.splits if_splits)
  show "\<forall>l. l \<noteq> line \<longrightarrow> bnd s' l = bnd s l \<and> (l \<in> msk s') = (l \<in> msk s)"
    using assms by (auto simp: fired_k_def split: option.splits prod.splits if_splits)
  show "changed_ntfs (ns s) (ns s') \<subseteq> (case bnd s line of None => {} | Some (n, b) => {n})"
  proof (cases "bnd s line")
    case None then show ?thesis using assms by (auto simp: fired_k_def changed_ntfs_def)
  next
    case (Some p)
    obtain n b where p: "p = (n, b)" by (cases p)
    show ?thesis
    proof (cases "line \<in> msk s \<or> ntfs (ns s) n = None")
      case True then show ?thesis using assms Some p by (auto simp: fired_k_def changed_ntfs_def split: if_splits)
    next
      case False
      then have "s' = s(| ns := raise_k (ns s) n b, msk := insert line (msk s) |)" using assms Some p by (auto simp: fired_k_def)
      then show ?thesis using signal_integrity(1)[of "ns s" n b] Some p by (auto simp: changed_ntfs_def)
    qed
  qed
  show "changed_tks (ns s) (ns s') \<subseteq> (case bnd s line of None => {} | Some (n, b) =>
            (case ntfs (ns s) n of None => {} | Some nf => (case nwaiters nf of [] => {} | w # r => {w}) \<union> (case nbound nf of None => {} | Some x => {x})))"
  proof (cases "bnd s line")
    case None then show ?thesis using assms by (auto simp: fired_k_def changed_tks_def)
  next
    case (Some p)
    obtain n b where p: "p = (n, b)" by (cases p)
    show ?thesis
    proof (cases "line \<in> msk s \<or> ntfs (ns s) n = None")
      case True then show ?thesis using assms Some p by (auto simp: fired_k_def changed_tks_def split: if_splits)
    next
      case False
      then have "s' = s(| ns := raise_k (ns s) n b, msk := insert line (msk s) |)" using assms Some p by (auto simp: fired_k_def)
      then show ?thesis using signal_integrity(2)[of "ns s" n b] Some p by simp
    qed
  qed
qed

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: NOTIFICATIONS AS THE KERNEL IS ON MAIN (PROOF-ISABELLE step 2, SCALE-TONIGHT-1,
   SPEC-FOLLOWS-KERNEL-1; Lean item (10) of the divergence list, audit D-SIG / D-WAIT).  Written from
   crates/microkernel/src/ipcx.rs, not from seL4 text.  Self-contained (imports Main).

   KERNEL LINES MIRRORED
   * cs_signal (ipcx.rs:1004): the capability must be a Notification capability with WRITE and a NON-ZERO badge
     (badge 0 or a notification that no longer exists = Denied), an unknown signaller = Invalid; then raise.
   * raise (ipcx.rs:1832-1857): the word becomes word OR badge (bitwise OR: signals do not queue or count;
     the same bit twice is one bit); the OLDEST waiter leaves the queue (nq_pop, 1516); a waiter blocked in the
     gate's wait (gate_wait entry = None) is HANDED the word directly and the notification word is cleared
     (nf_take_word, 1450); the waiter is woken (wake_task, 711 -> set_runnable: a task held for a reply or
     suspended is NOT made runnable); ALSO the task the notification is BOUND to is woken.
   * cs_wait (ipcx.rs:1893-1920): needs READ; unknown task / notification = Invalid; a pending word is returned
     and cleared FIRST, even when the task is not idle; otherwise a task that is held (call outstanding,
     suspended, or already waiting) = Invalid; else it joins the TAIL of the waiter queue (nq_push, 1459), is not
     runnable, and a blocked wait is recorded (gate_wait.insert(who, None)); the result is WouldBlock.
   MODEL CHOICES: a task's [held] flag stands for "call outstanding or suspended" (the kernel's held_by_other
   minus the notification wait, which is [twait]); is_held = held or waiting.  The scheduling-context lending
   (sc_lend_notification), the run queue and stride join are not modelled.
   SUPERSEDES (claims about the kernel's signal/wait; old theories untouched): Synthyrion_Ipc.signal_op (max b bd, no
   bound wake, badge 0 allowed) and Synthyrion_Ipc.wait_op, Synthyrion_IpcInv2.signal_op_ipc_inv / wait_op_ipc_inv.  The
   integrity / NI statements over signal/wait are NOT restated here: no row F13b/F14/F16/F17 citation yet. *)
theory Synthyrion_NtfnK
  imports Main
begin

unbundle bit_operations_syntax

section \<open>State\<close>

datatype gwst = GNone | GWait | GGot nat

record ntf =
  nword    :: nat
  nwaiters :: "nat list"
  nbound   :: "nat option"

record tkn =
  trun  :: bool
  theld :: bool
  twait :: "nat option"
  tgw   :: gwst

record nst =
  ntfs :: "nat => ntf option"
  tks  :: "nat => tkn option"

definition is_held :: "tkn => bool" where
  "is_held k == theld k \<or> twait k \<noteq> None"

definition upd_n :: "nst => nat => (ntf => ntf) => nst" where
  "upd_n s n f = s(| ntfs := (ntfs s)(n := map_option f (ntfs s n)) |)"

definition upd_t :: "nst => nat => (tkn => tkn) => nst" where
  "upd_t s t f = s(| tks := (tks s)(t := map_option f (tks s t)) |)"

lemma ntfs_upd_n: "ntfs (upd_n s n f) m = (if m = n then map_option f (ntfs s n) else ntfs s m)"
  by (simp add: upd_n_def)
lemma tks_upd_n [simp]: "tks (upd_n s n f) = tks s" by (simp add: upd_n_def)
lemma ntfs_upd_t [simp]: "ntfs (upd_t s t f) = ntfs s" by (simp add: upd_t_def)
lemma tks_upd_t: "tks (upd_t s t f) u = (if u = t then map_option f (tks s t) else tks s u)"
  by (simp add: upd_t_def)

definition wake :: "nst => nat => nst" where
  "wake s t = upd_t s t (\<lambda>k. if is_held k then k else k(| trun := True |))"

fun wake_bound :: "nst => nat option => nst" where
  "wake_bound s None = s" | "wake_bound s (Some b) = wake s b"

section \<open>Operations\<close>

datatype nres = NDenied | NInvalid | NWouldBlock | NOk nat

(* the hand-over to a waiter blocked in the gate wait: the notification word is cleared, the waiter holds the word *)
definition handoff :: "nst => nat => nat => nat => nst" where
  "handoff s n w w1 =
     (case tks s w of
        Some k => if tgw k = GWait then upd_n (upd_t s w (\<lambda>k. k(| tgw := GGot w1 |))) n (\<lambda>x. x(| nword := 0 |)) else s
      | None => s)"

definition raise_k :: "nst => nat => nat => nst" where
  "raise_k s n b =
     (case ntfs s n of
        None => s
      | Some nf =>
          (case nwaiters nf of
             [] => wake_bound (upd_n s n (\<lambda>x. x(| nword := nword nf OR b |))) (nbound nf)
           | w # r =>
               wake_bound
                 (wake (handoff (upd_t (upd_n s n (\<lambda>x. x(| nword := nword nf OR b, nwaiters := r |))) w (\<lambda>k. k(| twait := None |)))
                          n w (nword nf OR b)) w)
                 (nbound nf)))"

definition signal_k :: "nst => nat => nat => nat => bool => nres * nst" where
  "signal_k s caller n badge wr =
     (if \<not> wr then (NDenied, s)
      else if badge = 0 \<or> ntfs s n = None then (NDenied, s)
      else if tks s caller = None then (NInvalid, s)
      else (NOk 0, raise_k s n badge))"

definition wait_k :: "nst => nat => nat => bool => nres * nst" where
  "wait_k s who n rd =
     (if \<not> rd then (NDenied, s)
      else case (tks s who, ntfs s n) of
        (Some k, Some nf) =>
          if nword nf \<noteq> 0 then (NOk (nword nf), upd_n s n (\<lambda>x. x(| nword := 0 |)))
          else if is_held k then (NInvalid, s)
          else (NWouldBlock,
                upd_t (upd_n s n (\<lambda>x. x(| nwaiters := nwaiters x @ [who] |))) who
                      (\<lambda>k. k(| trun := False, twait := Some n, tgw := GWait |)))
      | _ => (NInvalid, s))"

section \<open>Invariant (kernel AUDIT OBSERVATION F6/F7-g: the waiter queue is exactly the waiting tasks)\<close>

definition wg :: "nst => nat => (nat option * gwst) option" where
  "wg s u = map_option (\<lambda>k. (twait k, tgw k)) (tks s u)"

definition inv_n :: "nst => bool" where
  "inv_n s == (\<forall>n nf. ntfs s n = Some nf \<longrightarrow> nwaiters nf \<noteq> [] \<longrightarrow> nword nf = 0)
    \<and> (\<forall>n nf. ntfs s n = Some nf \<longrightarrow> distinct (nwaiters nf))
    \<and> (\<forall>n nf w. ntfs s n = Some nf \<longrightarrow> w \<in> set (nwaiters nf) \<longrightarrow> wg s w = Some (Some n, GWait))
    \<and> (\<forall>w n g. wg s w = Some (Some n, g) \<longrightarrow> (\<exists>nf. ntfs s n = Some nf \<and> w \<in> set (nwaiters nf)))"

lemma inv_nD1: "inv_n s ==> ntfs s n = Some nf ==> nwaiters nf \<noteq> [] ==> nword nf = 0" unfolding inv_n_def by blast
lemma inv_nD2: "inv_n s ==> ntfs s n = Some nf ==> distinct (nwaiters nf)" unfolding inv_n_def by blast
lemma inv_nD3: "inv_n s ==> ntfs s n = Some nf ==> w \<in> set (nwaiters nf) ==> wg s w = Some (Some n, GWait)"
  unfolding inv_n_def by blast
lemma inv_nD4: "inv_n s ==> wg s w = Some (Some n, g) ==> \<exists>nf. ntfs s n = Some nf \<and> w \<in> set (nwaiters nf)"
  unfolding inv_n_def by blast
lemma inv_nI:
  "(\<And>n nf. ntfs s n = Some nf ==> nwaiters nf \<noteq> [] ==> nword nf = 0) ==>
   (\<And>n nf. ntfs s n = Some nf ==> distinct (nwaiters nf)) ==>
   (\<And>n nf w. ntfs s n = Some nf ==> w \<in> set (nwaiters nf) ==> wg s w = Some (Some n, GWait)) ==>
   (\<And>w n g. wg s w = Some (Some n, g) ==> \<exists>nf. ntfs s n = Some nf \<and> w \<in> set (nwaiters nf)) ==> inv_n s"
  unfolding inv_n_def by blast

lemma wg_upd_n [simp]: "wg (upd_n s n f) u = wg s u" by (simp add: wg_def)
lemma wg_fn: "map_option (\<lambda>k. (twait k, tgw k)) (map_option (\<lambda>k. if is_held k then k else k(| trun := True |)) m)
              = map_option (\<lambda>k. (twait k, tgw k)) m"
  by (cases m) auto

lemma wg_wake: "wg (wake s t) u = wg s u"
  by (simp add: wg_def wake_def tks_upd_t wg_fn)
lemma ntfs_wake [simp]: "ntfs (wake s t) = ntfs s" by (simp add: wake_def)
lemma wg_wake_bound: "wg (wake_bound s b) u = wg s u"
  by (cases b) (simp_all add: wg_wake)
lemma ntfs_wake_bound [simp]: "ntfs (wake_bound s b) = ntfs s" by (cases b) simp_all

lemma inv_n_cong:
  assumes "ntfs s' = ntfs s" "\<And>u. wg s' u = wg s u"
  shows "inv_n s' = inv_n s"
  using assms unfolding inv_n_def by simp

lemma inv_n_wake_bound:
  "inv_n s ==> inv_n (wake_bound s b)"
  using inv_n_cong[of "wake_bound s b" s] by (simp add: wg_wake_bound)

section \<open>Signal\<close>

lemma signal_badge0_denied: "signal_k s caller n 0 wr = (NDenied, s)"
  by (simp add: signal_k_def)

lemma signal_needs_write: "signal_k s caller n badge False = (NDenied, s)"
  by (simp add: signal_k_def)

lemma signal_gone_denied: "ntfs s n = None ==> signal_k s caller n badge True = (NDenied, s)"
  by (simp add: signal_k_def)

lemma signal_unknown_caller_invalid:
  "ntfs s n \<noteq> None ==> badge \<noteq> 0 ==> tks s caller = None ==> signal_k s caller n badge True = (NInvalid, s)"
  by (simp add: signal_k_def)

(* the word is ORed, never replaced by max: with no waiter the new word IS word OR badge *)
lemma signal_ors_word:
  assumes "ntfs s n = Some nf" "nwaiters nf = []"
  shows "\<exists>nf'. ntfs (raise_k s n b) n = Some nf' \<and> nword nf' = nword nf OR b"
  using assms by (simp add: raise_k_def ntfs_upd_n)

(* signals neither queue nor count: the same bit twice is one bit *)
lemma or_twice: "(w OR b) OR b = w OR (b::nat)"
  by (rule bit_eqI) (auto simp: bit_or_iff)

lemma signal_twice_is_once:
  assumes "ntfs s n = Some nf" "nwaiters nf = []" "nbound nf = None"
  shows "ntfs (raise_k (raise_k s n b) n b) n = ntfs (raise_k s n b) n"
  using assms by (simp add: raise_k_def ntfs_upd_n or_twice)

(* the OR keeps every bit that was set: a signal never loses a pending bit (max would) *)
lemma signal_keeps_bits:
  assumes "ntfs s n = Some nf" "nwaiters nf = []" "bit (nword nf) i"
  shows "\<exists>nf'. ntfs (raise_k s n b) n = Some nf' \<and> bit (nword nf') i"
  using assms by (simp add: raise_k_def ntfs_upd_n bit_or_iff)

(* the notification's bound task is woken too (unless held for a reply / suspended / waiting) *)
lemma signal_wakes_bound_task:
  assumes "ntfs s n = Some nf" "nbound nf = Some b" "tks s b = Some kb" "\<not> is_held kb" "nwaiters nf = []"
  shows "\<exists>k. tks (raise_k s n x) b = Some k \<and> trun k"
  using assms by (simp add: raise_k_def wake_def tks_upd_t)

(* a blocked waiter is handed the word directly (the word is the badge: the notification word was empty), and the
   notification word is cleared, the oldest waiter leaves the queue *)
theorem signal_hands_word_to_waiter:
  assumes I: "inv_n s" and nf: "ntfs s n = Some nf" and q: "nwaiters nf = w # r"
  shows "wg (raise_k s n b) w = Some (None, GGot b)
         \<and> ntfs (raise_k s n b) n = Some (nf(| nword := 0, nwaiters := r |))"
proof -
  have w0: "nword nf = 0" using inv_nD1[OF I nf] q by simp
  have wgw: "wg s w = Some (Some n, GWait)" using inv_nD3[OF I nf, of w] q by simp
  then obtain k where k: "tks s w = Some k" and kw: "twait k = Some n" "tgw k = GWait" by (auto simp: wg_def)
  define s1 where "s1 = upd_n s n (\<lambda>x. x(| nword := nword nf OR b, nwaiters := r |))"
  define s2 where "s2 = upd_t s1 w (\<lambda>k. k(| twait := None |))"
  define s3 where "s3 = handoff s2 n w (nword nf OR b)"
  have e: "raise_k s n b = wake_bound (wake s3 w) (nbound nf)" using nf q by (simp add: raise_k_def s1_def s2_def s3_def)
  have s2w: "tks s2 w = Some (k(| twait := None |))" using k by (simp add: s2_def s1_def tks_upd_t)
  have s3e: "s3 = upd_n (upd_t s2 w (\<lambda>k. k(| tgw := GGot (nword nf OR b) |))) n (\<lambda>x. x(| nword := 0 |))"
    using s2w kw by (simp add: s3_def handoff_def)
  have "wg s3 w = Some (None, GGot (nword nf OR b))" using s2w by (simp add: s3e wg_def tks_upd_t)
  moreover have "ntfs s3 n = Some (nf(| nword := 0, nwaiters := r |))" using nf by (simp add: s3e s2_def s1_def ntfs_upd_n)
  ultimately show ?thesis using w0 by (simp add: e wg_wake_bound wg_wake)
qed

section \<open>Preservation of the invariant by signal\<close>

lemma raise_inv:
  assumes I: "inv_n s"
  shows "inv_n (raise_k s n b)"
proof (cases "ntfs s n")
  case None then show ?thesis using I by (simp add: raise_k_def)
next
  case (Some nf)
  show ?thesis
  proof (cases "nwaiters nf")
    case Nil
    define s1 where "s1 = upd_n s n (\<lambda>x. x(| nword := nword nf OR b |))"
    have e: "raise_k s n b = wake_bound s1 (nbound nf)" using Some Nil by (simp add: raise_k_def s1_def)
    have "inv_n s1"
    proof (rule inv_nI)
      fix m g assume "ntfs s1 m = Some g" "nwaiters g \<noteq> []"
      then show "nword g = 0" using inv_nD1[OF I] Nil Some by (auto simp: s1_def ntfs_upd_n split: if_splits)
    next
      fix m g assume "ntfs s1 m = Some g" then show "distinct (nwaiters g)" using inv_nD2[OF I] by (auto simp: s1_def ntfs_upd_n split: if_splits)
    next
      fix m g u assume "ntfs s1 m = Some g" "u \<in> set (nwaiters g)"
      then show "wg s1 u = Some (Some m, GWait)" using inv_nD3[OF I] Nil Some by (auto simp: s1_def ntfs_upd_n split: if_splits)
    next
      fix u m g assume "wg s1 u = Some (Some m, g)"
      then show "\<exists>nf. ntfs s1 m = Some nf \<and> u \<in> set (nwaiters nf)"
        using inv_nD4[OF I] Nil Some by (fastforce simp: s1_def ntfs_upd_n split: if_splits)
    qed
    then show ?thesis unfolding e by (rule inv_n_wake_bound)
  next
    case (Cons w r)
    define s1 where "s1 = upd_n s n (\<lambda>x. x(| nword := nword nf OR b, nwaiters := r |))"
    define s2 where "s2 = upd_t s1 w (\<lambda>k. k(| twait := None |))"
    define s3 where "s3 = handoff s2 n w (nword nf OR b)"
    have e: "raise_k s n b = wake_bound (wake s3 w) (nbound nf)"
      using Some Cons by (simp add: raise_k_def s1_def s2_def s3_def)
    have wgw: "wg s w = Some (Some n, GWait)" using inv_nD3[OF I Some, of w] Cons by simp
    then obtain k where k: "tks s w = Some k" and kw: "twait k = Some n" "tgw k = GWait" by (auto simp: wg_def)
    have dist: "distinct (w # r)" using inv_nD2[OF I Some] Cons by simp
    have wr: "w \<notin> set r" using dist by simp
    have s2w: "tks s2 w = Some (k(| twait := None |))" using k by (simp add: s2_def s1_def tks_upd_t)
    have s3e: "s3 = upd_n (upd_t s2 w (\<lambda>k. k(| tgw := GGot (nword nf OR b) |))) n (\<lambda>x. x(| nword := 0 |))"
      using s2w kw by (simp add: s3_def handoff_def)
    have ntf3: "\<And>m. ntfs s3 m = (if m = n then Some (nf(| nword := 0, nwaiters := r |)) else ntfs s m)"
      using Some by (auto simp: s3e s2_def s1_def ntfs_upd_n)
    have wg3w: "wg s3 w = Some (None, GGot (nword nf OR b))" using s2w by (simp add: s3e wg_def tks_upd_t)
    have wg3o: "\<And>u. u \<noteq> w ==> wg s3 u = wg s u" by (simp add: s3e s2_def s1_def wg_def tks_upd_t)
    have "inv_n s3"
    proof (rule inv_nI)
      fix m g assume "ntfs s3 m = Some g" "nwaiters g \<noteq> []"
      then show "nword g = 0" using ntf3 inv_nD1[OF I] by (auto split: if_splits)
    next
      fix m g assume H: "ntfs s3 m = Some g"
      show "distinct (nwaiters g)"
      proof (cases "m = n")
        case True
        then have "g = nf(| nword := 0, nwaiters := r |)" using H ntf3 by simp
        moreover have "distinct r" using dist by simp
        ultimately show ?thesis by simp
      next
        case False then show ?thesis using H ntf3 inv_nD2[OF I] by simp
      qed
    next
      fix m g u assume H: "ntfs s3 m = Some g" "u \<in> set (nwaiters g)"
      show "wg s3 u = Some (Some m, GWait)"
      proof (cases "m = n")
        case True
        then have gg: "g = nf(| nword := 0, nwaiters := r |)" using H ntf3 by simp
        have ur: "u \<in> set r" using H gg by simp
        then have uw: "u \<noteq> w" using wr by auto
        have "wg s u = Some (Some n, GWait)" using inv_nD3[OF I Some, of u] ur Cons by simp
        then show ?thesis using wg3o[OF uw] True by simp
      next
        case False
        then have gs: "ntfs s m = Some g" using H ntf3 by simp
        have "wg s u = Some (Some m, GWait)" using inv_nD3[OF I gs H(2)] .
        moreover have "u \<noteq> w"
        proof
          assume "u = w"
          then have "wg s w = Some (Some m, GWait)" using calculation by simp
          then show False using wgw False by simp
        qed
        ultimately show ?thesis using wg3o by simp
      qed
    next
      fix u m g assume H: "wg s3 u = Some (Some m, g)"
      have uw: "u \<noteq> w" using H wg3w by auto
      then have "wg s u = Some (Some m, g)" using H wg3o by simp
      from inv_nD4[OF I this] obtain nf2 where nf2: "ntfs s m = Some nf2" and un: "u \<in> set (nwaiters nf2)" by blast
      show "\<exists>nf3. ntfs s3 m = Some nf3 \<and> u \<in> set (nwaiters nf3)"
      proof (cases "m = n")
        case True
        then have "nf2 = nf" using nf2 Some by simp
        then have "u \<in> set (w # r)" using un Cons by simp
        then have "u \<in> set r" using uw by simp
        then show ?thesis using ntf3 True by simp
      next
        case False then show ?thesis using ntf3 nf2 un by simp
      qed
    qed
    then have "inv_n (wake s3 w)"
      using inv_n_cong[of "wake s3 w" s3] by (simp add: wg_wake)
    then show ?thesis unfolding e by (rule inv_n_wake_bound)
  qed
qed

theorem signal_inv:
  assumes "inv_n s" "signal_k s caller n badge wr = (r, s')"
  shows "inv_n s'"
  using assms raise_inv by (auto simp: signal_k_def split: if_splits)

section \<open>Wait\<close>

lemma wait_needs_read: "wait_k s who n False = (NDenied, s)" by (simp add: wait_k_def)

lemma wait_returns_pending_word_even_if_held:
  assumes "tks s who = Some k" "ntfs s n = Some nf" "nword nf \<noteq> 0"
  shows "fst (wait_k s who n True) = NOk (nword nf)"
  using assms by (simp add: wait_k_def)

lemma wait_clears_word:
  assumes "tks s who = Some k" "ntfs s n = Some nf" "nword nf \<noteq> 0" "wait_k s who n True = (r, s')"
  shows "\<exists>nf'. ntfs s' n = Some nf' \<and> nword nf' = 0"
  using assms by (auto simp: wait_k_def ntfs_upd_n)

lemma wait_held_task_invalid:
  assumes "tks s who = Some k" "ntfs s n = Some nf" "nword nf = 0" "is_held k"
  shows "wait_k s who n True = (NInvalid, s)"
  using assms by (simp add: wait_k_def)

lemma wait_blocks_at_tail:
  assumes "tks s who = Some k" "ntfs s n = Some nf" "nword nf = 0" "\<not> is_held k" "wait_k s who n True = (r, s')"
  shows "r = NWouldBlock \<and> (\<exists>nf'. ntfs s' n = Some nf' \<and> nwaiters nf' = nwaiters nf @ [who])
         \<and> (\<exists>k'. tks s' who = Some k' \<and> \<not> trun k' \<and> twait k' = Some n \<and> tgw k' = GWait)"
  using assms by (auto simp: wait_k_def ntfs_upd_n tks_upd_t)

theorem wait_inv:
  assumes I: "inv_n s" and W: "wait_k s who n rd = (r, s')"
  shows "inv_n s'"
proof (cases "rd")
  case False then show ?thesis using W I by (simp add: wait_k_def)
next
  case True
  note rdt = True
  show ?thesis
  proof (cases "tks s who")
    case None then show ?thesis using W I rdt by (simp add: wait_k_def)
  next
    case (Some k)
    from Some have Sk: "tks s who = Some k" .
    show ?thesis
    proof (cases "ntfs s n")
      case None then show ?thesis using W I rdt Sk by (simp add: wait_k_def)
    next
      case (Some nf)
      from Some have Sn: "ntfs s n = Some nf" .
      show ?thesis
      proof (cases "nword nf = 0")
        case False
        have e: "s' = upd_n s n (\<lambda>x. x(| nword := 0 |))" using W rdt Sk Sn False by (simp add: wait_k_def)
        show ?thesis unfolding e
        proof (rule inv_nI)
          fix m g assume "ntfs (upd_n s n (\<lambda>x. x(| nword := 0 |))) m = Some g" "nwaiters g \<noteq> []"
          then show "nword g = 0" using inv_nD1[OF I] by (auto simp: ntfs_upd_n split: if_splits)
        next
          fix m g assume "ntfs (upd_n s n (\<lambda>x. x(| nword := 0 |))) m = Some g" then show "distinct (nwaiters g)"
            using inv_nD2[OF I] by (auto simp: ntfs_upd_n split: if_splits)
        next
          fix m g u assume "ntfs (upd_n s n (\<lambda>x. x(| nword := 0 |))) m = Some g" "u \<in> set (nwaiters g)"
          then show "wg (upd_n s n (\<lambda>x. x(| nword := 0 |))) u = Some (Some m, GWait)"
            using inv_nD3[OF I] by (auto simp: ntfs_upd_n split: if_splits)
        next
          fix u m g assume "wg (upd_n s n (\<lambda>x. x(| nword := 0 |))) u = Some (Some m, g)"
          then show "\<exists>nf. ntfs (upd_n s n (\<lambda>x. x(| nword := 0 |))) m = Some nf \<and> u \<in> set (nwaiters nf)"
            using inv_nD4[OF I] by (fastforce simp: ntfs_upd_n split: if_splits)
        qed
      next
        case True
        show ?thesis
        proof (cases "is_held k")
          case True2: True
          have "s' = s" using W rdt True True2 Sk Sn by (simp add: wait_k_def)
          then show ?thesis using I by simp
        next
          case False
          define s1 where "s1 = upd_n s n (\<lambda>x. x(| nwaiters := nwaiters x @ [who] |))"
          define F where "F = (\<lambda>k::tkn. k(| trun := False, twait := Some n, tgw := GWait |))"
          have e: "s' = upd_t s1 who F" using W rdt True False Sk Sn by (simp add: wait_k_def s1_def F_def)
          have kw: "twait k = None" using False by (simp add: is_held_def)
          have wgs: "wg s who = Some (None, tgw k)" using Sk kw by (simp add: wg_def)
          have notin: "\<And>m g. ntfs s m = Some g ==> who \<notin> set (nwaiters g)"
          proof
            fix m g assume "ntfs s m = Some g" "who \<in> set (nwaiters g)"
            then show False using inv_nD3[OF I] wgs by fastforce
          qed
          have nt1: "\<And>m. ntfs s1 m = (if m = n then Some (nf(| nwaiters := nwaiters nf @ [who] |)) else ntfs s m)"
            using Sn by (auto simp: s1_def ntfs_upd_n)
          have ntp: "\<And>m. ntfs s' m = ntfs s1 m" by (simp add: e)
          have wgp: "\<And>u. wg s' u = (if u = who then Some (Some n, GWait) else wg s u)"
            using Sk by (auto simp: e wg_def tks_upd_t s1_def F_def)
          show ?thesis
          proof (rule inv_nI)
            fix m g assume H: "ntfs s' m = Some g" "nwaiters g \<noteq> []"
            show "nword g = 0"
            proof (cases "m = n")
              case True
              then have "g = nf(| nwaiters := nwaiters nf @ [who] |)" using H ntp nt1 by simp
              then show ?thesis using \<open>nword nf = 0\<close> by simp
              next case False then show ?thesis using H ntp nt1 inv_nD1[OF I] by simp
            qed
          next
            fix m g assume H: "ntfs s' m = Some g"
            show "distinct (nwaiters g)"
            proof (cases "m = n")
              case True
              then have "g = nf(| nwaiters := nwaiters nf @ [who] |)" using H ntp nt1 by simp
              then show ?thesis using inv_nD2[OF I Sn] notin[OF Sn] by simp
              next case False then show ?thesis using H ntp nt1 inv_nD2[OF I] by simp
            qed
          next
            fix m g u assume H: "ntfs s' m = Some g" "u \<in> set (nwaiters g)"
            show "wg s' u = Some (Some m, GWait)"
            proof (cases "m = n")
              case True
              then have gg: "g = nf(| nwaiters := nwaiters nf @ [who] |)" using H ntp nt1 by simp
              show ?thesis
              proof (cases "u = who")
                case True2: True
                then show ?thesis using wgp True by simp
              next
                case False2: False
                then have "u \<in> set (nwaiters nf)" using H gg by simp
                then show ?thesis using wgp False2 inv_nD3[OF I Sn] True by simp
              qed
            next
              case False
              then have gs: "ntfs s m = Some g" using H ntp nt1 by simp
              have uw: "u \<noteq> who" using notin[OF gs] H(2) by auto
              show ?thesis using wgp uw inv_nD3[OF I gs H(2)] by simp
            qed
          next
            fix u m g assume H: "wg s' u = Some (Some m, g)"
            show "\<exists>nf2. ntfs s' m = Some nf2 \<and> u \<in> set (nwaiters nf2)"
            proof (cases "u = who")
              case True
              then have "m = n" using H wgp by simp
              then show ?thesis using True ntp nt1 by simp
            next
              case False
              then have "wg s u = Some (Some m, g)" using H wgp by simp
              from inv_nD4[OF I this] obtain nf2 where "ntfs s m = Some nf2" "u \<in> set (nwaiters nf2)" by blast
              then show ?thesis using ntp nt1 by (cases "m = n") (auto simp: Sn)
            qed
          qed
        qed
      qed
    qed
  qed
qed

section \<open>Non-vacuity\<close>

definition nx0 :: nst where
  "nx0 = (| ntfs = (\<lambda>n. if n = 0 then Some (| nword = 0, nwaiters = [], nbound = None |) else None),
            tks = (\<lambda>t. if t < 2 then Some (| trun = True, theld = False, twait = None, tgw = GNone |) else None) |)"

lemma nx0_inv: "inv_n nx0"
  by (rule inv_nI) (auto simp: nx0_def wg_def split: if_splits)

lemma nx_wait_then_signal:
  "\<exists>s1 r2 s2. wait_k nx0 1 0 True = (NWouldBlock, s1) \<and> signal_k s1 0 0 5 True = (r2, s2) \<and> inv_n s1 \<and> inv_n s2
      \<and> (\<exists>k. tks s2 1 = Some k \<and> tgw k = GGot 5)"
proof -
  obtain s1 where W: "wait_k nx0 1 0 True = (NWouldBlock, s1)"
    by (simp add: wait_k_def nx0_def is_held_def)
  have i1: "inv_n s1" by (rule wait_inv[OF nx0_inv W])
  obtain r2 s2 where S: "signal_k s1 0 0 5 True = (r2, s2)" by (cases "signal_k s1 0 0 5 True") auto
  have i2: "inv_n s2" by (rule signal_inv[OF i1 S])
  have nf1: "ntfs s1 0 = Some (| nword = 0, nwaiters = [1], nbound = None |)"
    using W by (auto simp: wait_k_def nx0_def is_held_def ntfs_upd_n)
  have t0: "tks s1 0 \<noteq> None" using W by (auto simp: wait_k_def nx0_def is_held_def tks_upd_t)
  have s2e: "s2 = raise_k s1 0 5" using S t0 nf1 by (simp add: signal_k_def)
  have q1: "nwaiters (| nword = 0, nwaiters = [1], nbound = None |) = 1 # []" by simp
  from signal_hands_word_to_waiter[OF i1 nf1 q1, where b = 5] have h: "wg (raise_k s1 0 5) 1 = Some (None, GGot 5)" by blast
  have "\<exists>k. tks s2 1 = Some k \<and> tgw k = GGot 5" using h s2e by (cases "tks (raise_k s1 0 5) 1") (auto simp: wg_def)
  then show ?thesis using W S i1 i2 by auto
qed

end

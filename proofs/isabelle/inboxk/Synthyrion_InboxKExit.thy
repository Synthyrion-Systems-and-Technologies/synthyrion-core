(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: EXIT / BOUNCE of the kernel inbox (PROOF-ISABELLE step 1b).  Written from lib.rs:1859-1880
   (bounce_inbox_of) and lib.rs:1804-1817 (deliver), on top of Synthyrion_InboxK.

   Kernel: when task x leaves, its inbox is drained.  Every word message in it (Msg, or a Rich::Msg: its word)
   goes back, in queue order, to its sender as a Bounce -- unless the sender is x itself or no longer exists, in
   which case only the sender's outstanding count is released.  x's call / bounce entries are not bounced.  The
   bounce is pushed with [deliver]: a bounce is never counted as incoming, but IS refused when the target inbox
   already holds INBOX_SLOTS entries (the kernel ignores the refusal: `let _ = self.deliver(..)`).
   Modelled: the drain (bounce1, drain), then the removal of x's row (the task is gone afterwards).
   THE CLAIM: under inv_k the push is NEVER refused (bounce_never_refused): the slots reserved by the
   outstanding-sends limit always leave room, so the refusal branch is dead.  Also: exit_k preserves inv_k.
   Not modelled: the reply-slot / abort side of exit (forget_task_ipcx), calls, the run queue. *)
theory Synthyrion_InboxKExit
  imports Synthyrion_InboxK
begin

fun undelivered :: "dlv list => (nat * nat) list" where
  "undelivered [] = []"
| "undelivered (DMsg f m # r) = (f, m) # undelivered r"
| "undelivered (DBadged f m b # r) = (f, m) # undelivered r"
| "undelivered (DCall a b # r) = undelivered r"
| "undelivered (DBounce m # r) = undelivered r"

definition pend :: "nat => (nat * nat) list => nat" where
  "pend t L = length (filter (\<lambda>p. fst p = t) L)"

definition bounce1 :: "kst => nat => nat => nat => kst" where
  "bounce1 s x f m =
     (if f \<noteq> x \<and> cs s f \<noteq> None
      then (if INBOX_SLOTS <= length (inbox_of s f) then s
            else modk s f (\<lambda>k. k(| inbox := inbox k @ [DBounce m], runnable := (if held k then runnable k else True) |)))
      else release s f)"

fun drain :: "kst => nat => (nat * nat) list => kst" where
  "drain s x [] = s"
| "drain s x ((f, m) # r) = drain (bounce1 s x f m) x r"

definition exit_k :: "kst => nat => kst" where
  "exit_k s x =
     (let s1 = drain (modk s x (\<lambda>k. k(| inbox := [] |))) x (undelivered (inbox_of s x))
      in s1(| cs := (cs s1)(x := None) |))"

(* the invariant while the drained messages are still in flight (list L) *)
definition inv_L :: "kst => nat => (nat * nat) list => bool" where
  "inv_L s x L == finite (dom (cs s)) \<and> inbox_of s x = [] \<and>
     (\<forall>t k. cs s t = Some k \<longrightarrow> t \<noteq> x \<longrightarrow>
        outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
        \<and> outst k = sent s t + pend t L + cntb (inbox k))"

lemma inv_LD:
  "inv_L s x L ==> cs s t = Some k ==> t \<noteq> x ==>
     outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
     \<and> outst k = sent s t + pend t L + cntb (inbox k)"
  unfolding inv_L_def by blast

lemma kst_eta: "s(| cs := cs s |) = s" by (cases s) simp

lemma inv_LI:
  "finite (dom (cs s)) ==> inbox_of s x = [] ==>
   (\<And>t k. cs s t = Some k ==> t \<noteq> x ==>
     outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
     \<and> outst k = sent s t + pend t L + cntb (inbox k)) ==> inv_L s x L"
  unfolding inv_L_def by blast

lemma inv_kI:
  "finite (dom (cs s)) ==>
   (\<And>t k. cs s t = Some k ==>
     outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
     \<and> outst k = sent s t + cntb (inbox k)) ==> inv_k s"
  unfolding inv_k_def by blast

lemma len_split: "length l = incoming l + cntb l"
  by (simp add: incoming_def cntb_def sum_length_filter_compl[symmetric] add.commute)

lemma pend_Cons: "pend t ((f, m) # r) = pend t r + (if f = t then 1 else 0)"
  by (simp add: pend_def)

lemma pend_Nil [simp]: "pend t [] = 0" by (simp add: pend_def)

lemma cntm_Cons: "cntm t (d # r) = cntm t r + (if from_is t d then 1 else 0)"
  by (simp add: cntm_def)

lemma cntm_undelivered: "cntm t l = pend t (undelivered l)"
proof (induction l)
  case Nil then show ?case by (simp add: cntm_def)
next
  case (Cons d r)
  show ?case by (cases d) (simp_all add: cntm_Cons pend_Cons Cons.IH)
qed

lemma release_none: "cs s f = None ==> release s f = s"
  by (simp add: release_def modk_def fun_upd_idem)

lemma cs_release_other: "t \<noteq> f ==> cs (release s f) t = cs s t"
  by (simp add: release_cs)

lemma inbox_of_release: "inbox_of (release s f) v = inbox_of s v"
proof (cases "cs s f")
  case None then show ?thesis by (simp add: release_none)
next
  case (Some k)
  show ?thesis
  proof (cases "v = f")
    case True then show ?thesis using Some by (simp add: release_def inbox_of_def cs_modk)
    next
    case False then show ?thesis by (simp add: release_def inbox_of_modk_other)
  qed
qed

lemma bounce1_step:
  assumes I: "inv_L s x ((f, m) # r)"
  shows "inv_L (bounce1 s x f m) x r"
    and "f \<noteq> x ==> cs s f \<noteq> None ==> \<not> INBOX_SLOTS <= length (inbox_of s f)"
proof -
  have fin: "finite (dom (cs s))" using I by (simp add: inv_L_def)
  have ix: "inbox_of s x = []" using I by (simp add: inv_L_def)
  have guard: "f \<noteq> x ==> cs s f \<noteq> None ==> \<not> INBOX_SLOTS <= length (inbox_of s f)"
  proof -
    assume fx: "f \<noteq> x" and nn: "cs s f \<noteq> None"
    then obtain kf where kf: "cs s f = Some kf" by auto
    from inv_LD[OF I kf fx] have b: "outst kf <= MAX_OUT" "incoming (inbox kf) <= INBOX_CAP"
      "outst kf = sent s f + pend f ((f, m) # r) + cntb (inbox kf)" by (blast+)
    have "length (inbox kf) = incoming (inbox kf) + cntb (inbox kf)" by (rule len_split)
    moreover have "1 <= pend f ((f, m) # r)" by (simp add: pend_Cons)
    ultimately show "\<not> INBOX_SLOTS <= length (inbox_of s f)"
      using b kf by (simp add: inbox_of_def INBOX_SLOTS_def INBOX_CAP_def MAX_OUT_def)
  qed
  show "f \<noteq> x ==> cs s f \<noteq> None ==> \<not> INBOX_SLOTS <= length (inbox_of s f)" by (rule guard)
  show "inv_L (bounce1 s x f m) x r"
  proof (cases "f \<noteq> x \<and> cs s f \<noteq> None")
    case True
    then obtain kf where kf: "cs s f = Some kf" and fx: "f \<noteq> x" by auto
    have ng: "\<not> INBOX_SLOTS <= length (inbox_of s f)" using guard True by blast
    define F where "F = (\<lambda>k::tk. k(| inbox := inbox k @ [DBounce m], runnable := (if held k then runnable k else True) |))"
    have b1: "bounce1 s x f m = modk s f F" using True ng by (simp add: bounce1_def F_def)
    have sm: "\<And>t. sent (modk s f F) t = sent s t"
    proof -
      fix t
      have "sent (modk s f F) t + cntm t (inbox kf) = sent s t + cntm t (inbox (F kf))"
        by (rule sent_modk[OF fin kf])
      then show "sent (modk s f F) t = sent s t" by (simp add: F_def cntm_def)
    qed
    show ?thesis unfolding b1
    proof (rule inv_LI)
      show "finite (dom (cs (modk s f F)))" using fin by simp
      show "inbox_of (modk s f F) x = []" using ix fx by (simp add: inbox_of_modk_other)
    next
      fix t k assume H: "cs (modk s f F) t = Some k" and tx: "t \<noteq> x"
      show "outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
            \<and> outst k = sent (modk s f F) t + pend t r + cntb (inbox k)"
      proof (cases "t = f")
        case True
        then have ke: "k = F kf" using H kf by (simp add: cs_modk)
        from inv_LD[OF I kf fx] have b: "outst kf <= MAX_OUT" "incoming (inbox kf) <= INBOX_CAP"
          "length (inbox kf) <= INBOX_SLOTS" "outst kf = sent s f + pend f ((f, m) # r) + cntb (inbox kf)" by (blast+)
        have ln: "length (inbox kf) < INBOX_SLOTS" using ng kf by (simp add: inbox_of_def)
        show ?thesis using ke True b ln sm[of t] pend_Cons[of f f m r]
          by (simp add: F_def incoming_append cntb_append)
      next
        case False
        then have ke: "cs s t = Some k" using H by (simp add: cs_modk)
        from inv_LD[OF I ke tx] show ?thesis using False sm[of t] pend_Cons[of t f m r]
          by (simp add: cs_modk)
      qed
    qed
  next
    case False
    then have b1: "bounce1 s x f m = release s f" unfolding bounce1_def by (rule if_not_P)
    have fxor: "f = x \<or> cs s f = None" using False by auto
    show ?thesis unfolding b1
    proof (rule inv_LI)
      show "finite (dom (cs (release s f)))" using fin by (simp add: release_def)
      show "inbox_of (release s f) x = []" using ix by (simp add: inbox_of_release)
    next
      fix t k assume H: "cs (release s f) t = Some k" and tx: "t \<noteq> x"
      have tf: "t \<noteq> f" using fxor tx H by (auto simp: release_none)
      then have ke: "cs s t = Some k" using H by (simp add: release_cs)
      from inv_LD[OF I ke tx] show "outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
            \<and> outst k = sent (release s f) t + pend t r + cntb (inbox k)"
        using tf sent_release[OF fin] pend_Cons[of t f m r] by simp
    qed
  qed
qed

lemma drain_inv: "inv_L s x L ==> inv_L (drain s x L) x []"
proof (induction L arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons p r)
  obtain f m where p: "p = (f, m)" by (cases p)
  from Cons.prems p have "inv_L s x ((f, m) # r)" by simp
  from bounce1_step(1)[OF this] have "inv_L (bounce1 s x f m) x r" .
  from Cons.IH[OF this] show ?case using p by simp
qed

(* THE BOUNCE IS NEVER REFUSED: at every step of the drain, every bounce that is pushed finds room *)
theorem bounce_never_refused:
  assumes "inv_L s x ((f, m) # r)" "f \<noteq> x" "cs s f \<noteq> None"
  shows "\<not> INBOX_SLOTS <= length (inbox_of s f)"
  using bounce1_step(2)[OF assms(1) assms(2) assms(3)] .

theorem exit_inv:
  assumes I: "inv_k s"
  shows "inv_k (exit_k s x)"
proof (cases "cs s x")
  case None
  then have "exit_k s x = s" by (simp add: exit_k_def Let_def inbox_of_def modk_def fun_upd_idem kst_eta)
  then show ?thesis using I by simp
next
  case (Some kx)
  have fin: "finite (dom (cs s))" using I by (simp add: inv_k_def)
  define s0 where "s0 = modk s x (\<lambda>k. k(| inbox := [] |))"
  define L where "L = undelivered (inbox kx)"
  have sent0: "\<And>t. sent s0 t + pend t L = sent s t"
  proof -
    fix t
    have "sent s0 t + cntm t (inbox kx) = sent s t + cntm t []"
      using sent_modk[OF fin Some, of "\<lambda>k. k(| inbox := [] |)" t] by (simp add: s0_def)
    then show "sent s0 t + pend t L = sent s t" using cntm_undelivered[of t "inbox kx"] by (simp add: L_def cntm_def)
  qed
  have I0: "inv_L s0 x L"
  proof (rule inv_LI)
    show "finite (dom (cs s0))" using fin by (simp add: s0_def)
    show "inbox_of s0 x = []" using Some by (simp add: s0_def inbox_of_modk_same)
  next
    fix t k assume H: "cs s0 t = Some k" and tx: "t \<noteq> x"
    then have ke: "cs s t = Some k" by (simp add: s0_def cs_modk)
    from inv_kD[OF I ke] show "outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
            \<and> outst k = sent s0 t + pend t L + cntb (inbox k)"
      using sent0[of t] by simp
  qed
  define s1 where "s1 = drain s0 x L"
  have I1: "inv_L s1 x []" unfolding s1_def by (rule drain_inv[OF I0])
  have ex: "exit_k s x = s1(| cs := (cs s1)(x := None) |)"
    by (simp add: exit_k_def Let_def s0_def s1_def L_def Some inbox_of_def)
  define s2 where "s2 = s1(| cs := (cs s1)(x := None) |)"
  have ib1: "inbox_of s1 x = []" using I1 by (simp add: inv_L_def)
  have fin1: "finite (dom (cs s1))" using I1 by (simp add: inv_L_def)
  have sent2: "\<And>t. sent s2 t = sent s1 t"
  proof -
    fix t
    have dm: "dom (cs s2) = dom (cs s1) - {x}" by (auto simp: s2_def dom_def)
    have "\<And>v. v \<in> dom (cs s1) - {x} ==> cntm t (inbox_of s2 v) = cntm t (inbox_of s1 v)"
      by (auto simp: s2_def inbox_of_def)
    then have "(\<Sum>v\<in>dom (cs s1) - {x}. cntm t (inbox_of s2 v)) = (\<Sum>v\<in>dom (cs s1) - {x}. cntm t (inbox_of s1 v))"
      by (rule sum.cong[OF refl])
    then have "sent s2 t = (\<Sum>v\<in>dom (cs s1) - {x}. cntm t (inbox_of s1 v))"
      by (simp add: sent_def dm)
    also have "\<dots> = sent s1 t"
    proof (cases "x \<in> dom (cs s1)")
      case True
      have "sent s1 t = cntm t (inbox_of s1 x) + (\<Sum>v\<in>dom (cs s1) - {x}. cntm t (inbox_of s1 v))"
        unfolding sent_def by (rule sum.remove[OF fin1 True])
      then show ?thesis using ib1 by (simp add: cntm_def)
    next
      case False then show ?thesis by (simp add: sent_def)
    qed
    finally show "sent s2 t = sent s1 t" .
  qed
  show ?thesis unfolding ex
  proof (rule inv_kI)
    show "finite (dom (cs (s1(| cs := (cs s1)(x := None) |))))" using fin1 by simp
  next
    fix t k assume H: "cs (s1(| cs := (cs s1)(x := None) |)) t = Some k"
    then have tx: "t \<noteq> x" and k1: "cs s1 t = Some k" by (auto split: if_splits)
    from inv_LD[OF I1 k1 tx] show "outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
            \<and> outst k = sent (s1(| cs := (cs s1)(x := None) |)) t + cntb (inbox k)"
      using sent2[of t] by (simp add: s2_def)
  qed
qed

(* the drain with an empty slot table is the identity on the other tasks' messages: example *)
lemma exit_example:
  "inv_k (exit_k ex0 0) \<and> cs (exit_k ex0 0) 0 = None"
  using exit_inv[OF ex0_inv, of 0] by (simp add: exit_k_def Let_def)

end

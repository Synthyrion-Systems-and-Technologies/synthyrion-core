(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: the word-IPC INBOX AS THE KERNEL IS ON MAIN (PROOF-ISABELLE step 1, SCALE-TONIGHT-1,
   SPEC-FOLLOWS-KERNEL-1, ISABELLE-IPC-MISMATCH-1).  Written from the kernel source, not from seL4 text.
   Self-contained (imports Main), so it does not depend on the older Synthyrion_Ipc / Synthyrion_State models.

   KERNEL LINES MIRRORED (crates/microkernel/src)
   * Delivery (lib.rs:42-48): Msg{from,msg}, Bounce{msg}, Rich(..).  Here: DMsg, DBounce, DBadged (Rich::Msg: a
     message sent through a BADGED endpoint capability, cspace.rs:950-954) and DCall (Rich::Call: counts as
     incoming, is not a word message).  The capability list / reply right of a Rich entry is NOT modelled.
   * send (cspace.rs:940-956 send_ids -> lib.rs queue_word 1713-1724 -> deliver 1804-1817): both tasks must exist
     (Invalid); the sender refuses at MAX_OUTSTANDING_SENDS = 32 (WouldBlock, nothing changes); the target refuses
     when its inbox holds INBOX_SLOTS = 64 entries or INBOX_CAP = 32 incoming (non-Bounce) deliveries (inbox_has_room
     1692-1710); otherwise push_back, wake_receiver (runnable unless held, 1836-1850), outstanding of the sender + 1.
     SEND NEVER BLOCKS.  The endpoint capability names a TASK (target = capability object).
   * recv (lib.rs:1343-1364, the word-only receive): Denied unless the endpoint object is the caller itself; Denied
     when a fault report is pending (an INPUT here) or the inbox front is Rich; else pop_front: Msg -> release_sent(from)
     (outstanding - 1), Bounce -> release_sent(caller); empty -> WouldBlock.  RECV NEVER BLOCKS.
   WHAT IS NOT MODELLED (disclosed): the rich receive (ipcx.rs:1078, order of service signal/fault/inbox, reply
   capability), call/reply, capability transfer, exit/bounce_inbox_of (lib.rs:1859-1880: a separate step, next),
   scheduler effects beyond the runnable flag, resource accounting (Limit counters), the sealed host API.

   SUPERSEDES (for the claims about the kernel word IPC; the old theories stay untouched): Synthyrion_Ipc.send_op /
   recv_op (blocking queues, endpoint objects), Synthyrion_IpcInv* (inv_ipc endpoint half), Synthyrion_NIIpc* send/recv cases.
   It does NOT yet supersede the integrity / non-interference statements: those are restated in later steps and no
   row F13b/F14/F16/F17 may cite a theorem until the re-based statement has landed. *)
theory Synthyrion_InboxK
  imports Main
begin

section \<open>State\<close>

datatype dlv = DMsg nat nat | DBadged nat nat nat | DCall nat nat | DBounce nat

record tk =
  inbox    :: "dlv list"
  outst    :: nat
  runnable :: bool
  held     :: bool

record kst =
  cs :: "nat => tk option"

definition INBOX_CAP :: nat where "INBOX_CAP = 32"
definition INBOX_SLOTS :: nat where "INBOX_SLOTS = 64"
definition MAX_OUT :: nat where "MAX_OUT = 32"

fun is_bounce :: "dlv => bool" where
  "is_bounce (DBounce _) = True" | "is_bounce _ = False"

fun is_rich :: "dlv => bool" where
  "is_rich (DBadged _ _ _) = True" | "is_rich (DCall _ _) = True" | "is_rich _ = False"

definition incoming :: "dlv list => nat" where
  "incoming l = length (filter (\<lambda>d. \<not> is_bounce d) l)"

definition cntb :: "dlv list => nat" where
  "cntb l = length (filter is_bounce l)"

fun from_is :: "nat => dlv => bool" where
  "from_is t (DMsg f _) = (f = t)" | "from_is t (DBadged f _ _) = (f = t)" | "from_is t _ = False"

definition cntm :: "nat => dlv list => nat" where
  "cntm t l = length (filter (from_is t) l)"

definition inbox_of :: "kst => nat => dlv list" where
  "inbox_of s u = (case cs s u of None => [] | Some k => inbox k)"

definition modk :: "kst => nat => (tk => tk) => kst" where
  "modk s u f = s(| cs := (cs s)(u := map_option f (cs s u)) |)"

definition sent :: "kst => nat => nat" where
  "sent s t = (\<Sum>u\<in>dom (cs s). cntm t (inbox_of s u))"

section \<open>Operations\<close>

datatype sres = SInvalid | SWouldBlock | SDone kst
datatype rres = RDenied | RWouldBlock | ROk nat | RBounced nat

definition send_k :: "kst => nat => nat => nat => nat => sres" where
  "send_k s sdr tgt msg bdg =
     (case (cs s sdr, cs s tgt) of
        (Some ks, Some kt) =>
          if MAX_OUT <= outst ks then SWouldBlock
          else if INBOX_SLOTS <= length (inbox kt) \<or> INBOX_CAP <= incoming (inbox kt) then SWouldBlock
          else SDone (modk (modk s tgt (\<lambda>k. k(| inbox := inbox k @ [if bdg = 0 then DMsg sdr msg else DBadged sdr msg bdg],
                                                     runnable := (if held k then runnable k else True) |)))
                          sdr (\<lambda>k. k(| outst := outst k + 1 |)))
      | _ => SInvalid)"

definition release :: "kst => nat => kst" where
  "release s f = modk s f (\<lambda>k. k(| outst := outst k - 1 |))"

definition front_rich :: "dlv list => bool" where
  "front_rich l = (case l of d # _ => is_rich d | [] => False)"

definition recv_k :: "kst => nat => nat => bool => rres * kst" where
  "recv_k s c obj fp =
     (if obj \<noteq> c \<or> fp \<or> front_rich (inbox_of s c) then (RDenied, s)
      else case inbox_of s c of
             [] => (RWouldBlock, s)
           | DMsg f m # r => (ROk m, release (modk s c (\<lambda>k. k(| inbox := r |))) f)
           | DBounce m # r => (RBounced m, release (modk s c (\<lambda>k. k(| inbox := r |))) c)
           | _ # _ => (RWouldBlock, s))"

section \<open>Invariant\<close>

definition inv_k :: "kst => bool" where
  "inv_k s == finite (dom (cs s)) \<and>
     (\<forall>t k. cs s t = Some k \<longrightarrow>
        outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
        \<and> outst k = sent s t + cntb (inbox k))"

lemma inv_kD:
  "inv_k s ==> cs s t = Some k ==>
     outst k <= MAX_OUT \<and> incoming (inbox k) <= INBOX_CAP \<and> length (inbox k) <= INBOX_SLOTS
     \<and> outst k = sent s t + cntb (inbox k)"
  unfolding inv_k_def by blast

section \<open>Frame lemmas\<close>

lemma dom_modk [simp]: "dom (cs (modk s u f)) = dom (cs s)"
  by (auto simp: modk_def dom_def)

lemma cs_modk: "cs (modk s u f) t = (if t = u then map_option f (cs s u) else cs s t)"
  by (simp add: modk_def)

lemma inbox_of_modk_other: "v \<noteq> u ==> inbox_of (modk s u f) v = inbox_of s v"
  by (simp add: inbox_of_def cs_modk)

lemma inbox_of_modk_same: "cs s u = Some k ==> inbox_of (modk s u f) u = inbox (f k)"
  by (simp add: inbox_of_def cs_modk)

lemma sent_modk:
  assumes fin: "finite (dom (cs s))" and u: "cs s u = Some k"
  shows "sent (modk s u f) t + cntm t (inbox k) = sent s t + cntm t (inbox (f k))"
proof -
  have uin: "u \<in> dom (cs s)" using u by auto
  have eq: "\<And>v. v \<in> dom (cs s) - {u} ==> cntm t (inbox_of (modk s u f) v) = cntm t (inbox_of s v)"
    by (simp add: inbox_of_modk_other)
  have sm: "(\<Sum>v\<in>dom (cs s) - {u}. cntm t (inbox_of (modk s u f) v)) = (\<Sum>v\<in>dom (cs s) - {u}. cntm t (inbox_of s v))"
    by (rule sum.cong[OF refl eq])
  have r1: "(\<Sum>v\<in>dom (cs s). cntm t (inbox_of (modk s u f) v)) =
            cntm t (inbox_of (modk s u f) u) + (\<Sum>v\<in>dom (cs s) - {u}. cntm t (inbox_of (modk s u f) v))"
    by (rule sum.remove[OF fin uin])
  have r2: "(\<Sum>v\<in>dom (cs s). cntm t (inbox_of s v)) =
            cntm t (inbox_of s u) + (\<Sum>v\<in>dom (cs s) - {u}. cntm t (inbox_of s v))"
    by (rule sum.remove[OF fin uin])
  have iu: "inbox_of (modk s u f) u = inbox (f k)" by (rule inbox_of_modk_same[OF u])
  have iu0: "inbox_of s u = inbox k" using u by (simp add: inbox_of_def)
  have s1: "sent (modk s u f) t = cntm t (inbox (f k)) + (\<Sum>v\<in>dom (cs s) - {u}. cntm t (inbox_of s v))"
    using r1 sm iu by (simp add: sent_def)
  have s2: "sent s t = cntm t (inbox k) + (\<Sum>v\<in>dom (cs s) - {u}. cntm t (inbox_of s v))"
    using r2 iu0 by (simp add: sent_def)
  show ?thesis using s1 s2 by simp
qed

lemma sent_modk_same_inbox:
  assumes "\<And>k. inbox (f k) = inbox k" "finite (dom (cs s))"
  shows "sent (modk s u f) t = sent s t"
proof (cases "cs s u")
  case None
  then have "modk s u f = s" by (simp add: modk_def fun_upd_idem)
  then show ?thesis by simp
next
  case (Some k)
  show ?thesis using sent_modk[OF assms(2) Some, of f t] assms(1) by simp
qed

section \<open>Send\<close>

lemma send_refusals:
  "cs s sdr = None \<or> cs s tgt = None ==> send_k s sdr tgt msg bdg = SInvalid"
  by (auto simp: send_k_def split: option.splits)

lemma send_full_sender_unchanged:
  assumes "cs s sdr = Some ks" "cs s tgt = Some kt" "MAX_OUT <= outst ks"
  shows "send_k s sdr tgt msg bdg = SWouldBlock"
  using assms by (simp add: send_k_def)

lemma send_full_inbox_unchanged:
  assumes "cs s sdr = Some ks" "cs s tgt = Some kt" "outst ks < MAX_OUT"
          "INBOX_CAP <= incoming (inbox kt) \<or> INBOX_SLOTS <= length (inbox kt)"
  shows "send_k s sdr tgt msg bdg = SWouldBlock"
  using assms by (auto simp: send_k_def)

lemma incoming_append: "incoming (l @ [d]) = incoming l + (if is_bounce d then 0 else 1)"
  by (simp add: incoming_def)

lemma cntb_append: "cntb (l @ [d]) = cntb l + (if is_bounce d then 1 else 0)"
  by (simp add: cntb_def)

lemma cntm_append: "cntm t (l @ [d]) = cntm t l + (if from_is t d then 1 else 0)"
  by (simp add: cntm_def)

lemma send_inv:
  assumes I: "inv_k s" and S: "send_k s sdr tgt msg bdg = SDone s'"
  shows "inv_k s'"
proof -
  from S obtain ks kt where ks: "cs s sdr = Some ks" and kt: "cs s tgt = Some kt"
    and g1: "\<not> MAX_OUT <= outst ks" and g2: "\<not> (INBOX_SLOTS <= length (inbox kt) \<or> INBOX_CAP <= incoming (inbox kt))"
    by (auto simp: send_k_def split: option.splits if_splits)
  define d where "d = (if bdg = 0 then DMsg sdr msg else DBadged sdr msg bdg)"
  define F1 where "F1 = (\<lambda>k::tk. k(| inbox := inbox k @ [d], runnable := (if held k then runnable k else True) |))"
  define F2 where "F2 = (\<lambda>k::tk. k(| outst := outst k + 1 |))"
  define s1 where "s1 = modk s tgt F1"
  have S': "s' = modk s1 sdr F2" using S ks kt g1 g2
    by (simp add: send_k_def d_def F1_def F2_def s1_def)
  have fin: "finite (dom (cs s))" using I by (simp add: inv_k_def)
  have nb: "\<not> is_bounce d" by (simp add: d_def)
  have sent1: "\<And>t. sent s1 t = sent s t + (if t = sdr then 1 else 0)"
  proof -
    fix t
    have "sent s1 t + cntm t (inbox kt) = sent s t + cntm t (inbox (F1 kt))"
      unfolding s1_def by (rule sent_modk[OF fin kt])
    moreover have "cntm t (inbox (F1 kt)) = cntm t (inbox kt) + (if from_is t d then 1 else 0)"
      by (simp add: F1_def cntm_append)
    moreover have "from_is t d = (t = sdr)" by (auto simp: d_def)
    ultimately show "sent s1 t = sent s t + (if t = sdr then 1 else 0)" by simp
  qed
  have fin1: "finite (dom (cs s1))" using fin by (simp add: s1_def)
  have sent2: "\<And>t. sent s' t = sent s1 t"
    unfolding S' by (rule sent_modk_same_inbox[OF _ fin1]) (simp add: F2_def)
  have cs1: "\<And>t k. cs s1 t = Some k ==> \<exists>k0. cs s t = Some k0 \<and> k = (if t = tgt then F1 k0 else k0)"
    by (auto simp: s1_def cs_modk split: if_splits)
  have cs2: "\<And>t k. cs s' t = Some k ==> \<exists>k1. cs s1 t = Some k1 \<and> k = (if t = sdr then F2 k1 else k1)"
    by (auto simp: S' cs_modk split: if_splits)
  show ?thesis unfolding inv_k_def
  proof (intro conjI allI impI)
    show "finite (dom (cs s'))" using fin by (simp add: S' s1_def)
  next
    fix t k assume H: "cs s' t = Some k"
    from cs2[OF H] obtain k1 where k1: "cs s1 t = Some k1" and kk: "k = (if t = sdr then F2 k1 else k1)" by blast
    from cs1[OF k1] obtain k0 where k0: "cs s t = Some k0" and k1e: "k1 = (if t = tgt then F1 k0 else k0)" by blast
    from I k0 have inv0: "outst k0 <= MAX_OUT" "incoming (inbox k0) <= INBOX_CAP" "length (inbox k0) <= INBOX_SLOTS"
      "outst k0 = sent s t + cntb (inbox k0)" using inv_kD[OF I k0] by (blast+)
    have ob: "outst k1 = outst k0" using k1e by (simp add: F1_def)
    have ib: "cntb (inbox k1) = cntb (inbox k0)"
      using k1e nb by (simp add: F1_def cntb_append)
    have ko: "outst k = outst k1 + (if t = sdr then 1 else 0)" using kk by (simp add: F2_def)
    have ki: "inbox k = inbox k1" using kk by (simp add: F2_def)
    have ink: "incoming (inbox k1) <= INBOX_CAP \<and> length (inbox k1) <= INBOX_SLOTS"
    proof (cases "t = tgt")
      case True
      then have "k0 = kt" using k0 kt by simp
      then show ?thesis using True k1e g2 nb by (simp add: F1_def incoming_append INBOX_CAP_def INBOX_SLOTS_def)
    next
      case False then show ?thesis using k1e inv0 by simp
    qed
    have osnd: "t = sdr ==> outst k0 < MAX_OUT" using ks k0 g1 by simp
    show "outst k <= MAX_OUT"
    proof (cases "t = sdr")
      case True then show ?thesis using ko ob osnd by simp
    next
      case False then show ?thesis using ko ob inv0(1) by simp
    qed
    show "incoming (inbox k) <= INBOX_CAP" using ki ink by simp
    show "length (inbox k) <= INBOX_SLOTS" using ki ink by simp
    show "outst k = sent s' t + cntb (inbox k)" using ko ob inv0(4) sent2 sent1 ki ib by simp
  qed
qed

lemma send_wakes_target:
  assumes "send_k s sdr tgt msg bdg = SDone s'" "cs s tgt = Some kt"
  shows "\<exists>k'. cs s' tgt = Some k' \<and> (\<not> held kt \<longrightarrow> runnable k')"
  using assms
  by (auto simp: send_k_def cs_modk split: option.splits if_splits)

lemma send_queues_at_target_tail:
  assumes "send_k s sdr tgt msg 0 = SDone s'" "sdr \<noteq> tgt"
  shows "inbox_of s' tgt = inbox_of s tgt @ [DMsg sdr msg]"
  using assms
  by (auto simp: send_k_def cs_modk inbox_of_def split: option.splits if_splits)

section \<open>Receive\<close>

lemma recv_own_endpoint_only: "obj \<noteq> c ==> recv_k s c obj fp = (RDenied, s)"
  by (simp add: recv_k_def)

lemma recv_fault_pending_denied: "recv_k s c c True = (RDenied, s)"
  by (simp add: recv_k_def)

lemma recv_rich_front_denied:
  "inbox_of s c = d # r ==> is_rich d ==> recv_k s c c False = (RDenied, s)"
  by (simp add: recv_k_def front_rich_def)

lemma recv_empty_would_block: "inbox_of s c = [] ==> recv_k s c c False = (RWouldBlock, s)"
  by (simp add: recv_k_def front_rich_def)

lemma recv_reads_front_word:
  "inbox_of s c = DMsg f m # r ==> fst (recv_k s c c False) = ROk m"
  by (simp add: recv_k_def front_rich_def)

lemma recv_reads_front_bounce:
  "inbox_of s c = DBounce m # r ==> fst (recv_k s c c False) = RBounced m"
  by (simp add: recv_k_def front_rich_def)

lemma release_cs: "cs (release s f) t = (if t = f then map_option (\<lambda>k. k(| outst := outst k - 1 |)) (cs s f) else cs s t)"
  by (simp add: release_def cs_modk)

lemma sent_release: "finite (dom (cs s)) ==> sent (release s f) t = sent s t"
  by (simp add: release_def sent_modk_same_inbox)

lemma recv_inv:
  assumes I: "inv_k s" and R: "recv_k s c obj fp = (r, s')"
  shows "inv_k s'"
proof (cases "obj \<noteq> c \<or> fp \<or> front_rich (inbox_of s c)")
  case True
  with R have "s' = s" by (simp add: recv_k_def)
  with I show ?thesis by simp
next
  case False
  have fin: "finite (dom (cs s))" using I by (simp add: inv_k_def)
  show ?thesis
  proof (cases "cs s c")
    case None
    then have "inbox_of s c = []" by (simp add: inbox_of_def)
    with False R have "s' = s" by (simp add: recv_k_def)
    with I show ?thesis by simp
  next
    case (Some kc)
    then have ibc: "inbox_of s c = inbox kc" by (simp add: inbox_of_def)
    show ?thesis
    proof (cases "inbox kc")
      case Nil
      with False R ibc have "s' = s" by (simp add: recv_k_def)
      with I show ?thesis by simp
    next
      case (Cons d rest)
      define P where "P = modk s c (\<lambda>k. k(| inbox := rest |))"
      have finP': "finite (dom (cs P))" using fin by (simp add: P_def)
      have csP': "\<And>t. cs P t = (if t = c then Some (kc(| inbox := rest |)) else cs s t)"
        using Some by (simp add: P_def cs_modk)
      have sentP: "\<And>t. sent P t + cntm t (inbox kc) = sent s t + cntm t rest"
        unfolding P_def using sent_modk[OF fin Some, of "\<lambda>k. k(| inbox := rest |)"] by simp
      show ?thesis
      proof (cases d)
        case (DMsg f m)
        have s'e: "s' = release P f"
          using False R ibc Cons DMsg by (simp add: recv_k_def front_rich_def P_def)
        have cm: "\<And>t. cntm t (inbox kc) = cntm t rest + (if t = f then 1 else 0)"
          using Cons DMsg by (simp add: cntm_def)
        have sentS': "\<And>t. sent s' t + (if t = f then 1 else 0) = sent s t"
          using sentP cm s'e sent_release[of P f] finP' by simp
        show ?thesis unfolding inv_k_def
        proof (intro conjI allI impI)
          show "finite (dom (cs s'))" using finP' by (simp add: s'e release_def)
        next
          fix t k assume H: "cs s' t = Some k"
          from H have H2: "cs (release P f) t = Some k" using s'e by simp
          then obtain k0 where k0: "cs P t = Some k0"
            and kk: "k = (if t = f then k0(| outst := outst k0 - 1 |) else k0)"
            by (auto simp: release_cs split: if_splits)
          have ex: "\<exists>ks. cs s t = Some ks \<and> k0 = (if t = c then kc(| inbox := rest |) else ks)"
            using k0 csP' Some by (cases "t = c") auto
          then obtain ks where ks: "cs s t = Some ks"
            and k0e: "k0 = (if t = c then kc(| inbox := rest |) else ks)" by blast
          from I ks have i0: "outst ks <= MAX_OUT" "incoming (inbox ks) <= INBOX_CAP"
            "length (inbox ks) <= INBOX_SLOTS" "outst ks = sent s t + cntb (inbox ks)"
            using inv_kD[OF I ks] by (blast+)
          have tc: "t = c ==> ks = kc" using ks Some by simp
          have rest_in: "incoming rest <= incoming (inbox kc) \<and> length rest <= length (inbox kc)
                         \<and> cntb (inbox kc) = cntb rest"
            using Cons DMsg by (simp add: incoming_def cntb_def)
          have out_k0: "outst k0 = outst ks" using k0e tc by (cases "t = c") auto
          have ibk: "inbox k = (if t = c then rest else inbox ks)" using kk k0e tc by (cases "t = c") auto
          have ol: "outst k <= outst ks" using kk out_k0 by (cases "t = f") auto
          show "outst k <= MAX_OUT" using ol i0(1) by simp
          show "incoming (inbox k) <= INBOX_CAP" using ibk i0 rest_in tc by (cases "t = c") auto
          show "length (inbox k) <= INBOX_SLOTS" using ibk i0 rest_in tc by (cases "t = c") auto
          show "outst k = sent s' t + cntb (inbox k)"
          proof (cases "t = f")
            case True
            have "1 <= sent s f"
            proof -
              show ?thesis using sentP[of f] cm[of f] by simp
            qed
            then show ?thesis using kk out_k0 i0(4) sentS'[of t] True ibk rest_in tc by (cases "t = c") auto
          next
            case False
            then show ?thesis using kk out_k0 i0(4) sentS'[of t] ibk rest_in tc by (cases "t = c") auto
          qed
        qed
      next
        case (DBadged a b e)
        with False R ibc Cons show ?thesis by (simp add: front_rich_def)
      next
        case (DCall a b)
        with False R ibc Cons show ?thesis by (simp add: front_rich_def)
      next
        case (DBounce m)
        have s'e: "s' = release P c"
          using False R ibc Cons DBounce by (simp add: recv_k_def front_rich_def P_def)
        have sentP2: "\<And>t. sent P t = sent s t"
          using sentP Cons DBounce by (simp add: cntm_def)
        have sentS': "\<And>t. sent s' t = sent s t" using sentP2 s'e sent_release[of P c] finP' by simp
        show ?thesis unfolding inv_k_def
        proof (intro conjI allI impI)
          show "finite (dom (cs s'))" using finP' by (simp add: s'e release_def)
        next
          fix t k assume H: "cs s' t = Some k"
          from H have H2: "cs (release P c) t = Some k" using s'e by simp
          then obtain k0 where k0: "cs P t = Some k0"
            and kk: "k = (if t = c then k0(| outst := outst k0 - 1 |) else k0)"
            by (auto simp: release_cs split: if_splits)
          have ex: "\<exists>ks. cs s t = Some ks \<and> k0 = (if t = c then kc(| inbox := rest |) else ks)"
            using k0 csP' Some by (cases "t = c") auto
          then obtain ks where ks: "cs s t = Some ks"
            and k0e: "k0 = (if t = c then kc(| inbox := rest |) else ks)" by blast
          from I ks have i0: "outst ks <= MAX_OUT" "incoming (inbox ks) <= INBOX_CAP"
            "length (inbox ks) <= INBOX_SLOTS" "outst ks = sent s t + cntb (inbox ks)"
            using inv_kD[OF I ks] by (blast+)
          have tc: "t = c ==> ks = kc" using ks Some by simp
          have rest_in: "incoming rest <= incoming (inbox kc) \<and> length rest <= length (inbox kc)
                         \<and> cntb (inbox kc) = cntb rest + 1"
            using Cons DBounce by (simp add: incoming_def cntb_def)
          have ibk: "inbox k = (if t = c then rest else inbox ks)" using kk k0e tc by (cases "t = c") auto
          have outk: "outst k = (if t = c then outst ks - 1 else outst ks)" using kk k0e tc by (cases "t = c") auto
          have ol2: "outst k <= outst ks" using outk by (cases "t = c") auto
          show "outst k <= MAX_OUT" using ol2 i0(1) by simp
          show "incoming (inbox k) <= INBOX_CAP" using ibk i0 rest_in tc by (cases "t = c") auto
          show "length (inbox k) <= INBOX_SLOTS" using ibk i0 rest_in tc by (cases "t = c") auto
          show "outst k = sent s' t + cntb (inbox k)"
            using outk ibk i0(4) sentS'[of t] rest_in tc by (cases "t = c") auto
        qed
      qed
    qed
  qed
qed

section \<open>Non-vacuity\<close>

definition ex0 :: kst where
  "ex0 = (| cs = (\<lambda>t. if t < 2 then Some (| inbox = [], outst = 0, runnable = False, held = False |) else None) |)"

lemma ex0_cs: "cs ex0 t = (if t < 2 then Some (| inbox = [], outst = 0, runnable = False, held = False |) else None)"
  by (simp add: ex0_def)

lemma ex0_inv: "inv_k ex0"
proof -
  have d: "dom (cs ex0) = {0, 1}" by (auto simp: ex0_cs split: if_splits)
  have z: "\<And>t u. cntm t (inbox_of ex0 u) = 0" by (simp add: inbox_of_def ex0_cs cntm_def split: if_splits)
  have s0: "\<And>t. sent ex0 t = 0" by (simp add: sent_def z)
  show ?thesis
    by (auto simp: inv_k_def d s0 ex0_cs cntb_def incoming_def INBOX_CAP_def INBOX_SLOTS_def MAX_OUT_def split: if_splits)
qed

lemma ex_send_recv:
  "\<exists>s1 s2. send_k ex0 0 1 7 0 = SDone s1 \<and> recv_k s1 1 1 False = (ROk 7, s2) \<and> inv_k s1 \<and> inv_k s2"
proof -
  have "send_k ex0 0 1 7 0 \<noteq> SInvalid \<and> send_k ex0 0 1 7 0 \<noteq> SWouldBlock"
    by (simp add: send_k_def ex0_cs MAX_OUT_def INBOX_SLOTS_def INBOX_CAP_def incoming_def)
  then obtain s1 where S: "send_k ex0 0 1 7 0 = SDone s1" by (cases "send_k ex0 0 1 7 0") auto
  have i1: "inv_k s1" by (rule send_inv[OF ex0_inv S])
  have ib: "inbox_of s1 1 = [DMsg 0 7]"
    using send_queues_at_target_tail[of ex0 0 1 7 s1] S by (simp add: inbox_of_def ex0_cs)
  obtain r s2 where R: "recv_k s1 1 1 False = (r, s2)" by (cases "recv_k s1 1 1 False") auto
  have r7: "r = ROk 7" using recv_reads_front_word[OF ib] R by simp
  have i2: "inv_k s2" by (rule recv_inv[OF i1 R])
  show ?thesis using S R r7 i1 i2 by auto
qed

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: NON-INTERFERENCE OF THE COMBINED SYSTEM WITH CALL / REPLY / FAULT (PROOF-CSPACE-2, coordinator order 2).  ONE state (Synthyrion_ComposeCK: every task row once, with the inbox, outstanding sends,
   runnable, the notification wait and hand-over, and the call / reply slot / fault fields; the notification objects), ONE action set of EIGHT kinds (send, receive-word, signal, wait, call, reply,
   fault, restart; plus collect and receive-call of the call component), ONE policy, ONE theorem, the unwinding theorem of Synthyrion_NIK.  The operations are those of Synthyrion_InboxK, Synthyrion_NtfnK and Synthyrion_CallK run on
   views of the combined state and written back, so the flags the kernel shares are shared here: a call's block of its caller, a fault's suspension, a notification wait and a send's wake of its target all read and
   write the same fields, and the call component reads the inbox the send component writes (a Call delivery is an entry of the one inbox).
   THE POLICY is the conjunction of the three component policies over ONE assignment of domains to tasks: endpoint WRITE (ep) gives flow both ways (send and call), notification WRITE / READ (sig, wt) give
   flow both ways, Task WRITE (rs) gives flow both ways (restart); the invariants are the three component invariants (inbox authority; waiter and bound-task authority; call / fault authority, with the reply
   slot, the Calls in an inbox and the fault handler all authorised) on the three views, and the SETUP ASSUMPTION hnd (every task has a live fault handler: a fault never takes the Kill branch).
   WHAT IS PROVED: xcomp_noninterference: from two combined states that agree on every domain that may flow to u, any run of the actions gives u the view it gets from only the actions of domains that may flow
   to u; the view of a domain is its complete task rows (all eleven fields) and its notification objects.  The three facts it rests on: xstep_inv (each component's step keeps the OTHER components'
   invariants, through the shapes of Section 2), xstep_local_respect, xstep_step_consistency (lifted from the components through the view / write-back functions).
   PLANTS (sessions SYNTHYRION_Plants_ConvictNICompCK, SYNTHYRION_Plant_NICompCKCallWakesNtfn_Attempt, SYNTHYRION_Plant_NICompCKSendWakesHeld_Attempt): a call whose combined step also signals the target's bound notification (an
   interference through the notification objects, which only exist in the combined state) and a send whose wake ignores the call-held flag (it wakes a caller blocked on its reply; breaks the invariant): each
   convicted on a concrete combined state; the attempt to prove the real property for them FAILS.
   NOT COVERED: the Kill of a task without a live handler (needs the exit protocol of Synthyrion_InboxKExit over the whole state), capability transfer and the GRANT right, scheduling-context donation, timeout
   faults, TCB suspension, IRQ (the follow-up unit), timing channels, any refinement.  Model proof. *)
theory Synthyrion_NICompCK
  imports Synthyrion_ComposeCK SYNTHYRION_InboxK.Synthyrion_NINtfnK
begin

datatype xact = XI nact | XN nnact | XC cact

section \<open>Generic facts\<close>

lemma in_tl: "(y::'a) \<in> set (tl (ys::'a list)) ==> y \<in> set ys" by (cases ys) auto

lemma inbox_auth_cong:
  assumes "\<And>u. map_option inbox (cs a u) = map_option inbox (cs b u)"
  shows "inbox_auth ep a = inbox_auth ep b"
proof -
  have dir: "\<And>a b. (\<And>u. map_option inbox (cs a u) = map_option inbox (cs b u)) ==> inbox_auth ep a ==> inbox_auth ep b"
  proof -
    fix a b :: kst
    assume H: "\<And>u. map_option inbox (cs a u) = map_option inbox (cs b u)" and I: "inbox_auth ep a"
    show "inbox_auth ep b" unfolding inbox_auth_def
    proof (intro allI impI)
      fix u k f m assume Hk: "cs b u = Some k" "DMsg f m \<in> set (inbox k)"
      from H[of u] Hk(1) obtain k0 where k0: "cs a u = Some k0" "inbox k0 = inbox k" by (cases "cs a u") auto
      have "DMsg f m \<in> set (inbox k0)" using Hk(2) k0(2) by simp
      then show "ep f u" using inbox_authD[OF I k0(1)] by blast
    qed
  qed
  show ?thesis using dir[of a b] dir[of b a] assms by metis
qed

definition hndc :: "cst => bool" where
  "hndc c == \<forall>t k. ct c t = Some k \<longrightarrow> (\<exists>h. chand k = Some h \<and> h \<in> dom (ct c) \<and> h \<noteq> t)"

lemma hndc_transfer:
  assumes "\<And>u. (ct c' u = None) = (ct c u = None)"
      and "\<And>u r. ct c' u = Some r ==> \<exists>r0. ct c u = Some r0 \<and> chand r = chand r0"
      and "hndc c"
  shows "hndc c'"
  unfolding hndc_def
proof (intro allI impI)
  fix t k assume H: "ct c' t = Some k"
  from assms(2)[OF H] obtain r0 where r0: "ct c t = Some r0" "chand k = chand r0" by blast
  from assms(3) r0(1) obtain h where hh: "chand r0 = Some h" "h \<in> dom (ct c)" "h \<noteq> t" unfolding hndc_def by blast
  have "h \<in> dom (ct c')" using hh(2) assms(1)[of h] by (auto simp: dom_def)
  then show "\<exists>h. chand k = Some h \<and> h \<in> dom (ct c') \<and> h \<noteq> t" using r0(2) hh by auto
qed

section \<open>Shapes of the component steps: what each leaves alone of the fields the others own\<close>

lemma send_shape2:
  assumes "send_k k a t m b = SDone k'"
  shows "(cs k' u = None) = (cs k u = None)"
        "cs k' u = Some r ==> \<exists>r0. cs k u = Some r0 \<and> held r = held r0 \<and> (held r0 \<longrightarrow> runnable r = runnable r0)
             \<and> (\<forall>f mm. DCall f mm \<in> set (inbox r) \<longrightarrow> DCall f mm \<in> set (inbox r0))"
  using assms by (auto simp: send_k_def cs_modk split: option.splits if_splits)

lemma recv_shape2:
  assumes "recv_k k c obj fp = (r0, k')"
  shows "(cs k' u = None) = (cs k u = None)"
        "cs k' u = Some r ==> \<exists>r1. cs k u = Some r1 \<and> held r = held r1 \<and> (held r1 \<longrightarrow> runnable r = runnable r1)
             \<and> (\<forall>f mm. DCall f mm \<in> set (inbox r) \<longrightarrow> DCall f mm \<in> set (inbox r1))"
proof -
  have x: "k' = k \<or> (\<exists>f. k' = release (modk k c (\<lambda>x. x(| inbox := tl (inbox_of k c) |))) f)"
    using assms by (auto simp: recv_k_def split: dlv.splits list.splits if_splits)
  show "(cs k' u = None) = (cs k u = None)"
    using x by (auto simp: release_cs cs_modk split: if_splits option.splits)
  show "cs k' u = Some r ==> \<exists>r1. cs k u = Some r1 \<and> held r = held r1 \<and> (held r1 \<longrightarrow> runnable r = runnable r1)
             \<and> (\<forall>f mm. DCall f mm \<in> set (inbox r) \<longrightarrow> DCall f mm \<in> set (inbox r1))"
    using x by (auto simp: release_cs cs_modk inbox_of_def in_tl split: if_splits option.splits list.splits)
qed

section \<open>The combined policy\<close>

locale xcomp_policy = nik: nik_policy dm flow ep + nin: nin_policy dm nd flow sig wt + nic: nic_policy dm flow ep rs
  for dm :: "nat => 'd" and nd :: "nat => 'd" and flow :: "'d => 'd => bool"
  and ep :: "nat => nat => bool" and sig :: "nat => nat => bool" and wt :: "nat => nat => bool" and rs :: "nat => nat => bool"
begin

fun xactor :: "xact => nat" where
  "xactor (XI a) = nik.actor a" | "xactor (XN a) = nin.nactor a" | "xactor (XC a) = nic.cactor a"

fun xstep :: "xst => xact => xst" where
  "xstep s (XI a) = wik s (nik.nstep (vik s) a)"
| "xstep s (XN a) = wnk s (nin.nnstep (vnk s) a)"
| "xstep s (XC a) = wck s (nic.cstep (vck s) a)"

definition xeqv :: "'d => xst => xst => bool" where
  "xeqv D s t == (\<forall>u. dm u = D \<longrightarrow> xt s u = xt t u) \<and> (\<forall>m. nd m = D \<longrightarrow> xn s m = xn t m)"

definition xinv :: "xst => bool" where
  "xinv s == inbox_auth ep (vik s) \<and> nin.ninv (vnk s) \<and> nic.cinvc (vck s) \<and> hndc (vck s)"

lemma xinvD1: "xinv s ==> inbox_auth ep (vik s)" unfolding xinv_def by blast
lemma xinvD2: "xinv s ==> nin.ninv (vnk s)" unfolding xinv_def by blast
lemma xinvD3: "xinv s ==> nic.cinvc (vck s)" unfolding xinv_def by blast
lemma xinvD4: "xinv s ==> hndc (vck s)" unfolding xinv_def by blast

lemma ninv_cong:
  assumes "ntfs a = ntfs b" "\<And>u. wg a u = wg b u"
  shows "nin.ninv a = nin.ninv b"
proof -
  have dir: "\<And>a b. ntfs a = ntfs b ==> (\<And>u. wg a u = wg b u) ==> nin.ninv a ==> nin.ninv b"
    unfolding nin.ninv_def inv_n_def by simp
  show ?thesis using dir[of a b] dir[of b a] assms by metis
qed

section \<open>The shapes of the three components, lifted to rows of the combined state\<close>

lemma ik_shape:
  assumes "nik.nstep k a = k'"
  shows "(cs k' u = None) = (cs k u = None)"
        "cs k' u = Some r ==> \<exists>r0. cs k u = Some r0 \<and> held r = held r0 \<and> (held r0 \<longrightarrow> runnable r = runnable r0)
             \<and> (\<forall>f mm. DCall f mm \<in> set (inbox r) \<longrightarrow> DCall f mm \<in> set (inbox r0))"
proof -
  have both: "(cs k' u = None) = (cs k u = None) \<and> (cs k' u = Some r \<longrightarrow> (\<exists>r0. cs k u = Some r0 \<and> held r = held r0 \<and> (held r0 \<longrightarrow> runnable r = runnable r0)
             \<and> (\<forall>f mm. DCall f mm \<in> set (inbox r) \<longrightarrow> DCall f mm \<in> set (inbox r0))))"
  proof (cases a)
    case (ASend x t m b)
    show ?thesis
    proof (cases "ep x t")
      case False then show ?thesis using assms ASend by (auto simp: nik.nstep.simps)
    next
      case True
      show ?thesis
      proof (cases "send_k k x t m b")
        case (SDone k2) then show ?thesis using assms ASend True send_shape2[OF SDone] by (auto simp: nik.nstep.simps)
      next
        case SInvalid then show ?thesis using assms ASend True by (auto simp: nik.nstep.simps)
      next
        case SWouldBlock then show ?thesis using assms ASend True by (auto simp: nik.nstep.simps)
      qed
    qed
  next
    case (ARecv c obj fp)
    obtain r0 k2 where R: "recv_k k c obj fp = (r0, k2)" by (cases "recv_k k c obj fp") auto
    show ?thesis using assms ARecv R recv_shape2[OF R] by (auto simp: nik.nstep.simps)
  qed
  show "(cs k' u = None) = (cs k u = None)" using both by blast
  show "cs k' u = Some r ==> \<exists>r0. cs k u = Some r0 \<and> held r = held r0 \<and> (held r0 \<longrightarrow> runnable r = runnable r0)
             \<and> (\<forall>f mm. DCall f mm \<in> set (inbox r) \<longrightarrow> DCall f mm \<in> set (inbox r0))" using both by blast
qed

definition cross_nk :: "nst => bool" where
  "cross_nk n == \<forall>u r. tks n u = Some r \<longrightarrow> theld r \<longrightarrow> twait r = None \<and> \<not> trun r"

lemma raise_cross:
  assumes I: "nin.ninv n0" and C: "cross_nk n0" and "raise_k n0 n b = n1"
  shows "(tks n1 u = None) = (tks n0 u = None)"
        "tks n1 u = Some r ==> \<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)"
proof -
  have Ii: "inv_n n0" using I unfolding nin.ninv_def by blast
  have main: "(tks n1 u = None) = (tks n0 u = None) \<and> (tks n1 u = Some r \<longrightarrow>
        (\<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)))"
  proof (cases "ntfs n0 n")
    case None then show ?thesis using assms(3) by (simp add: raise_k_def)
  next
    case (Some nf)
    show ?thesis
    proof (cases "nwaiters nf")
      case Nil
      then show ?thesis using Some assms(3)
        by (cases "nbound nf") (auto simp: raise_k_def wake_def is_held_def tks_upd_t ntfs_upd_n split: option.splits if_splits)
    next
      case (Cons w rest)
      have g: "wg n0 w = Some (Some n, GWait)" using inv_nD3[OF Ii Some, of w] Cons by simp
      then obtain kw where kw: "tks n0 w = Some kw" "twait kw = Some n" by (auto simp: wg_def)
      have nh: "\<not> theld kw" using C kw by (auto simp: cross_nk_def)
      show ?thesis using Some Cons assms(3) kw nh
        by (cases "nbound nf") (auto simp: raise_k_def handoff_def wake_def is_held_def tks_upd_t ntfs_upd_n split: option.splits if_splits)
    qed
  qed
  show "(tks n1 u = None) = (tks n0 u = None)" using main by blast
  show "tks n1 u = Some r ==> \<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)" using main by blast
qed

lemma nk_shape:
  assumes I: "nin.ninv n0" and C: "cross_nk n0" and "nin.nnstep n0 a = n1"
  shows "(tks n1 u = None) = (tks n0 u = None)"
        "tks n1 u = Some r ==> \<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)"
proof -
  have both: "(tks n1 u = None) = (tks n0 u = None) \<and> (tks n1 u = Some r \<longrightarrow>
        (\<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)))"
  proof (cases a)
    case (NSig x n b)
    show ?thesis
    proof (cases "sig x n")
      case False then show ?thesis using assms(3) NSig by (auto simp: nin.nnstep.simps)
    next
      case True
      have e: "n1 = snd (signal_k n0 x n b True)" using assms(3) NSig True by (simp add: nin.nnstep.simps)
      obtain r1 where S: "signal_k n0 x n b True = (r1, n1)" using e by (cases "signal_k n0 x n b True") simp
      from nin.signal_k_result[OF S] show ?thesis
      proof
        assume "n1 = n0" then show ?thesis by auto
      next
        assume H: "n1 = raise_k n0 n b \<and> ntfs n0 n \<noteq> None"
        have h1: "(tks (raise_k n0 n b) u = None) = (tks n0 u = None)" by (rule raise_cross(1)[OF I C refl])
        have h2: "tks (raise_k n0 n b) u = Some r ==> \<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)"
          by (rule raise_cross(2)[OF I C refl])
        from H have e1: "n1 = raise_k n0 n b" by simp
        show ?thesis using e1 h1 h2 by simp
      qed
    qed
  next
    case (NWait w n)
    show ?thesis
    proof (cases "wt w n")
      case False then show ?thesis using assms(3) NWait by (auto simp: nin.nnstep.simps)
    next
      case True
      have e: "n1 = snd (wait_k n0 w n True)" using assms(3) NWait True by (simp add: nin.nnstep.simps)
      show ?thesis using e
        by (auto simp: wait_k_def is_held_def tks_upd_t ntfs_upd_n split: option.splits if_splits prod.splits)
    qed
  qed
  show "(tks n1 u = None) = (tks n0 u = None)" using both by blast
  show "tks n1 u = Some r ==> \<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)" using both by blast
qed


section \<open>Shapes of the call component\<close>

definition ckeep :: "cst => cst => bool" where
  "ckeep c1 c2 == \<forall>u. ((ct c2 u = None) = (ct c1 u = None)) \<and>
      (\<forall>r. ct c2 u = Some r \<longrightarrow> (\<exists>r0. ct c1 u = Some r0 \<and> cwn r = cwn r0 \<and> chand r = chand r0
            \<and> (\<forall>f m. DMsg f m \<in> set (cin r) \<longrightarrow> DMsg f m \<in> set (cin r0))))"

lemma ckeep_refl: "ckeep c c" unfolding ckeep_def by (auto intro: exI)

lemma ckeep_trans2:
  assumes "ckeep c1 c2" "ckeep c2 c3" shows "ckeep c1 c3"
  unfolding ckeep_def
proof (intro allI conjI impI)
  fix u show "(ct c3 u = None) = (ct c1 u = None)" using assms unfolding ckeep_def by metis
next
  fix u r assume H: "ct c3 u = Some r"
  from assms(2) H obtain r1 where r1: "ct c2 u = Some r1" "cwn r = cwn r1" "chand r = chand r1"
    "\<forall>f m. DMsg f m \<in> set (cin r) \<longrightarrow> DMsg f m \<in> set (cin r1)" unfolding ckeep_def by blast
  from assms(1) r1(1) obtain r0 where r0: "ct c1 u = Some r0" "cwn r1 = cwn r0" "chand r1 = chand r0"
    "\<forall>f m. DMsg f m \<in> set (cin r1) \<longrightarrow> DMsg f m \<in> set (cin r0)" unfolding ckeep_def by blast
  show "\<exists>r0. ct c1 u = Some r0 \<and> cwn r = cwn r0 \<and> chand r = chand r0 \<and> (\<forall>f m. DMsg f m \<in> set (cin r) \<longrightarrow> DMsg f m \<in> set (cin r0))"
    using r0 r1 by metis
qed

lemma ckeep_modc:
  assumes "\<And>kk. ct s v = Some kk ==> cwn (f kk) = cwn kk \<and> chand (f kk) = chand kk \<and> (\<forall>fr m. DMsg fr m \<in> set (cin (f kk)) \<longrightarrow> DMsg fr m \<in> set (cin kk))"
  shows "ckeep s (modc s v f)"
  unfolding ckeep_def
proof (intro allI conjI impI)
  fix u show "(ct (modc s v f) u = None) = (ct s u = None)" by (auto simp: ct_modc)
next
  fix u r assume H: "ct (modc s v f) u = Some r"
  show "\<exists>r0. ct s u = Some r0 \<and> cwn r = cwn r0 \<and> chand r = chand r0 \<and> (\<forall>fr m. DMsg fr m \<in> set (cin r) \<longrightarrow> DMsg fr m \<in> set (cin r0))"
  proof (cases "u = v")
    case True
    then obtain kk where kk: "ct s v = Some kk" "r = f kk" using H by (auto simp: ct_modc)
    show ?thesis using assms[OF kk(1)] kk True by auto
  next
    case False then show ?thesis using H by (auto simp: ct_modc)
  qed
qed

lemma cstep_ckeep:
  assumes H: "hndc c"
  shows "ckeep c (nic.cstep c a)"
proof (cases a)
  case (ACall x t m g)
  show ?thesis
  proof (cases "ep x t")
    case False then show ?thesis using ACall by (simp add: ckeep_refl)
  next
    case True
    from call_cases[of c x t m g] show ?thesis
    proof
      assume "snd (call_k c x t m g) = c" then show ?thesis using ACall True by (simp add: ckeep_refl)
    next
      assume "\<exists>kc kt. ct c x = Some kc \<and> ct c t = Some kt \<and> t \<noteq> x \<and> snd (call_k c x t m g) = modc (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |)))) x
        (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |))"
      then obtain E: "snd (call_k c x t m g) = modc (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |)))) x
        (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |))" by blast
      have k1: "ckeep c (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |))))"
        by (rule ckeep_modc) (auto simp: cwake_def)
      have k2: "ckeep (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |)))) (modc (modc c t (\<lambda>k. cwake (k(| cin := cin k @ [DCall x m] |)))) x
        (\<lambda>k. k(| ccall := CWaiting, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = t, sgrant = g, sfault = False, srep = False, sseq = cseq k + 1 |) |)))"
        by (rule ckeep_modc) simp
      show ?thesis using ACall True E ckeep_trans2[OF k1 k2] by simp
    qed
  qed
next
  case (AReply w cl sq m)
  from reply_cases[of c w cl sq m] show ?thesis
  proof
    assume "snd (reply_k c w cl sq m True) = c" then show ?thesis using AReply by (simp add: ckeep_refl)
  next
    assume "\<exists>kc sl. ct c cl = Some kc \<and> cslot kc = Some sl \<and> sseq sl = sq \<and> srecv sl = w \<and> snd (reply_k c w cl sq m True) =
       modc c cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))"
    then obtain kc sl where kc0: "ct c cl = Some kc" and sl0: "cslot kc = Some sl" and E: "snd (reply_k c w cl sq m True) = modc c cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |)))" by blast
    have "ckeep c (modc c cl (\<lambda>k. cwake (if sfault sl then k(| cslot := None, cfault := False |) else k(| cslot := None, ccall := CDone m |))))"
      by (rule ckeep_modc) (auto simp: cwake_def)
    then show ?thesis using AReply E by simp
  qed
next
  case (ACollect x)
  from collect_cases[of c x] show ?thesis
  proof
    assume "snd (collect_k c x) = c" then show ?thesis using ACollect by (simp add: ckeep_refl)
  next
    assume "\<exists>k m. ct c x = Some k \<and> ccall k = CDone m \<and> snd (collect_k c x) = modc c x (\<lambda>k. k(| ccall := CIdle |))"
    then obtain E: "snd (collect_k c x) = modc c x (\<lambda>k. k(| ccall := CIdle |))" by blast
    have "ckeep c (modc c x (\<lambda>k. k(| ccall := CIdle |)))" by (rule ckeep_modc) simp
    then show ?thesis using ACollect E by simp
  qed
next
  case (AFault tk)
  from fault_cases[of c tk] show ?thesis
  proof (elim disjE)
    assume "snd (raise_fault_k c tk) = c" then show ?thesis using AFault by (simp add: ckeep_refl)
  next
    assume "\<exists>k. ct c tk = Some k \<and> \<not> cheld k \<and> (chand k = None \<or> (\<exists>h. chand k = Some h \<and> \<not> (h \<in> dom (ct c) \<and> h \<noteq> tk))) \<and> snd (raise_fault_k c tk) = c(| ct := (ct c)(tk := None) |)"
    then obtain k where kk: "ct c tk = Some k" and kc: "chand k = None \<or> (\<exists>h. chand k = Some h \<and> \<not> (h \<in> dom (ct c) \<and> h \<noteq> tk))" by blast
    from H kk obtain h where "chand k = Some h" "h \<in> dom (ct c)" "h \<noteq> tk" unfolding hndc_def by blast
    with kc show ?thesis by auto
  next
    assume "\<exists>k h. ct c tk = Some k \<and> \<not> cheld k \<and> chand k = Some h \<and> h \<in> dom (ct c) \<and> h \<noteq> tk \<and> snd (raise_fault_k c tk) =
      modc (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake"
    then obtain h where E: "snd (raise_fault_k c tk) = modc (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1,
         cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake" by blast
    have k1: "ckeep c (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |)))"
      by (rule ckeep_modc) simp
    have k2: "ckeep (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |)))
        (modc (modc c tk (\<lambda>k. k(| cfault := True, crun := False, cseq := cseq k + 1, cslot := Some (| srecv = h, sgrant = False, sfault = True, srep = False, sseq = cseq k + 1 |) |))) h cwake)"
      by (rule ckeep_modc) (simp add: cwake_def)
    show ?thesis using AFault E ckeep_trans2[OF k1 k2] by simp
  qed
next
  case (ARestart r tk)
  show ?thesis
  proof (cases "rs r tk")
    case False then show ?thesis using ARestart by (simp add: ckeep_refl)
  next
    case True
    from restart_cases[of c tk] show ?thesis
    proof
      assume "snd (restart_k c tk True) = c" then show ?thesis using ARestart True by (simp add: ckeep_refl)
    next
      assume "\<exists>k. ct c tk = Some k \<and> cfault k \<and> snd (restart_k c tk True) =
        modc c tk (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest k + 1 |)))"
      then obtain E: "snd (restart_k c tk True) = modc c tk (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest k + 1 |)))" by blast
      have "ckeep c (modc c tk (\<lambda>k. cwake (k(| cslot := (case cslot k of Some sl => if sfault sl then None else Some sl | None => None), cfault := False, crest := crest k + 1 |))))"
        by (rule ckeep_modc) (simp add: cwake_def)
      then show ?thesis using ARestart True E by simp
    qed
  qed
next
  case (ARecv w ft)
  from receive_cases[of c w ft] show ?thesis
  proof (elim disjE)
    assume "snd (receive_k c w ft) = c" then show ?thesis using ARecv by (simp add: ckeep_refl)
  next
    assume "\<exists>k. ct c w = Some k \<and> oldest_fault c w ft \<and> snd (receive_k c w ft) = modc c ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))"
    then obtain E: "snd (receive_k c w ft) = modc c ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |))" by blast
    have "ckeep c (modc c ft (\<lambda>k. k(| cslot := map_option (\<lambda>sl. sl(| srep := True |)) (cslot k) |)))" by (rule ckeep_modc) simp
    then show ?thesis using ARecv E by simp
  next
    assume "\<exists>k fr msg r kf sl. ct c w = Some k \<and> \<not> oldest_fault c w ft \<and> cin k = DCall fr msg # r \<and> ct c fr = Some kf \<and> cslot kf = Some sl \<and>
       snd (receive_k c w ft) = modc c w (\<lambda>k. k(| cin := r |))"
    then obtain k fr msg r where kk: "ct c w = Some k" and ci: "cin k = DCall fr msg # r" and E: "snd (receive_k c w ft) = modc c w (\<lambda>k. k(| cin := r |))" by blast
    have "ckeep c (modc c w (\<lambda>k. k(| cin := r |)))"
      by (rule ckeep_modc) (use kk ci in auto)
    then show ?thesis using ARecv E by simp
  qed
qed


section \<open>Rows of the three views\<close>

lemma xt_none_wik: "(xt (wik s k') t = None) = (xt s t = None)"
  by (cases "xt s t"; cases "cs k' t") (simp_all add: xt_wik)

lemma xt_none_wnk: "(xt (wnk s n') t = None) = (xt s t = None)"
  by (cases "xt s t"; cases "tks n' t") (simp_all add: xt_wnk)

lemma xt_none_wck: "(xt (wck s c') t = None) = (xt s t = None)"
  by (cases "xt s t"; cases "ct c' t") (simp_all add: xt_wck)

lemma ct_none_vck: "(ct (vck s) t = None) = (xt s t = None)" by (simp add: ct_vck)
lemma cs_none_vik: "(cs (vik s) t = None) = (xt s t = None)" by (simp add: cs_vik)
lemma tks_none_vnk: "(tks (vnk s) t = None) = (xt s t = None)" by (simp add: tks_vnk)

lemma vck_row:
  assumes "ct (vck s) t = Some c0"
  shows "\<exists>u0. xt s t = Some u0 \<and> ccall c0 = xc u0 \<and> cfault c0 = xf u0 \<and> crun c0 = xr u0 \<and> cwn c0 = (xw u0 \<noteq> None)
         \<and> cin c0 = xi u0 \<and> chand c0 = xh u0"
  using assms by (cases "xt s t") (auto simp: ct_vck)

lemma vik_row:
  assumes "cs (vik s) t = Some r0"
  shows "\<exists>u0. xt s t = Some u0 \<and> held r0 = (xcheld u0 \<or> xw u0 \<noteq> None) \<and> runnable r0 = xr u0 \<and> inbox r0 = xi u0"
  using assms by (cases "xt s t") (auto simp: cs_vik)

lemma vnk_row:
  assumes "tks (vnk s) t = Some r0"
  shows "\<exists>u0. xt s t = Some u0 \<and> theld r0 = xcheld u0 \<and> trun r0 = xr u0 \<and> twait r0 = xw u0 \<and> tgw r0 = xg u0"
  using assms by (cases "xt s t") (auto simp: tks_vnk)

lemma vck_wik_row:
  assumes "ct (vck s) t = Some c0" "cs k' t = Some kk"
  shows "ct (vck (wik s k')) t = Some (c0(| cin := inbox kk, crun := runnable kk |))"
proof -
  from assms(1) obtain u0 where u0: "xt s t = Some u0" "c0 = (| cin = xi u0, crun = xr u0, ccall = xc u0, cslot = xs u0, cfault = xf u0,
       cwn = (xw u0 \<noteq> None), chand = xh u0, crest = xrs u0, cseq = xq u0 |)" by (cases "xt s t") (auto simp: ct_vck)
  show ?thesis using u0 assms(2) by (simp add: ct_vck xt_wik)
qed

lemma vck_wnk_row:
  assumes "ct (vck s) t = Some c0" "tks n' t = Some kk"
  shows "ct (vck (wnk s n')) t = Some (c0(| crun := trun kk, cwn := (twait kk \<noteq> None) |))"
proof -
  from assms(1) obtain u0 where u0: "xt s t = Some u0" "c0 = (| cin = xi u0, crun = xr u0, ccall = xc u0, cslot = xs u0, cfault = xf u0,
       cwn = (xw u0 \<noteq> None), chand = xh u0, crest = xrs u0, cseq = xq u0 |)" by (cases "xt s t") (auto simp: ct_vck)
  show ?thesis using u0 assms(2) by (simp add: ct_vck xt_wnk)
qed

lemma chand_wik: "ct (vck (wik s k')) t = Some r ==> \<exists>r0. ct (vck s) t = Some r0 \<and> chand r = chand r0"
  by (cases "xt s t"; cases "cs k' t") (auto simp: ct_vck xt_wik)

lemma chand_wnk: "ct (vck (wnk s n')) t = Some r ==> \<exists>r0. ct (vck s) t = Some r0 \<and> chand r = chand r0"
  by (cases "xt s t"; cases "tks n' t") (auto simp: ct_vck xt_wnk)

lemma inbox_vik_wnk: "map_option inbox (cs (vik (wnk s n')) u) = map_option inbox (cs (vik s) u)"
  by (cases "xt s u"; cases "tks n' u") (simp_all add: cs_vik xt_wnk)

lemma wg_wik: "wg (vnk (wik s k')) u = wg (vnk s) u"
  by (cases "xt s u"; cases "cs k' u") (simp_all add: wg_def tks_vnk xt_wik)

lemma wg_wck: "wg (vnk (wck s c')) u = wg (vnk s) u"
  by (cases "xt s u"; cases "ct c' u") (simp_all add: wg_def tks_vnk xt_wck)

lemma row_ok_adj1:
  assumes "row_ok c0" "ccall c0 = CWaiting \<or> cfault c0 ==> b = crun c0"
  shows "row_ok (c0(| cin := x, crun := b |))"
  using assms by (auto simp: row_ok_def)

lemma row_ok_adj2:
  assumes "row_ok c0" "ccall c0 = CWaiting \<or> cfault c0 ==> b = crun c0 \<and> d = cwn c0"
  shows "row_ok (c0(| crun := b, cwn := d |))"
  using assms by (auto simp: row_ok_def)

lemma rauth_adj1:
  assumes "nic.rauth u c0" "\<forall>f m. DCall f m \<in> set x \<longrightarrow> DCall f m \<in> set (cin c0)"
  shows "nic.rauth u (c0(| cin := x, crun := b |))"
proof -
  have p1: "\<forall>f m. DCall f m \<in> set x \<longrightarrow> nic.auth f u" using assms unfolding nic.rauth_def by blast
  show ?thesis using p1 assms(1) by (auto simp: nic.rauth_def)
qed

lemma rauth_adj2: "nic.rauth u c0 ==> nic.rauth u (c0(| crun := b, cwn := d |))"
  by (simp add: nic.rauth_def)

lemma cross_from_cinvc:
  assumes I: "nic.cinvc (vck s)"
  shows "cross_nk (vnk s)"
  unfolding cross_nk_def
proof (intro allI impI)
  fix u r assume H: "tks (vnk s) u = Some r" and th: "theld r"
  from vnk_row[OF H] obtain u0 where u0: "xt s u = Some u0" "theld r = xcheld u0" "trun r = xr u0" "twait r = xw u0" by blast
  then obtain c0 where c0: "ct (vck s) u = Some c0" by (auto simp: ct_vck)
  from vck_row[OF c0] u0 have c1: "ccall c0 = xc u0" "cfault c0 = xf u0" "crun c0 = xr u0" "cwn c0 = (xw u0 \<noteq> None)" by auto
  have ro: "row_ok c0" using nic.cinvcD1[OF I] c0 by (simp add: inv_c_def)
  have "ccall c0 = CWaiting \<or> cfault c0" using th u0(2) c1 by (auto simp: xcheld_def)
  then have "\<not> crun c0 \<and> \<not> cwn c0" using ro by (auto simp: row_ok_def)
  then show "twait r = None \<and> \<not> trun r" using c1 u0 by auto
qed

section \<open>Each component's step keeps the other components' invariants\<close>

lemma ia_cinvc:
  assumes Ic: "nic.cinvc (vck s)" and K: "nik.nstep (vik s) a = k'"
  shows "nic.cinvc (vck (wik s k'))"
  unfolding nic.cinvc_def inv_c_def
proof (intro conjI allI impI)
  fix t kk assume H: "ct (vck (wik s k')) t = Some kk"
  then have "ct (vck s) t \<noteq> None" using xt_none_wik[of s k' t] by (auto simp: ct_vck)
  then obtain c0 where c0: "ct (vck s) t = Some c0" by auto
  from vck_row[OF c0] obtain u0 where u0: "xt s t = Some u0" "ccall c0 = xc u0" "cfault c0 = xf u0" "crun c0 = xr u0" by blast
  have r0e: "cs (vik s) t \<noteq> None" using u0 by (simp add: cs_vik)
  then obtain r0 where r0: "cs (vik s) t = Some r0" by auto
  have "cs k' t \<noteq> None" using ik_shape(1)[OF K, of t] r0e by simp
  then obtain k2 where k2: "cs k' t = Some k2" by auto
  from ik_shape(2)[OF K k2] r0 obtain r1 where r1: "cs (vik s) t = Some r1" "held k2 = held r1" "held r1 \<longrightarrow> runnable k2 = runnable r1"
    "\<forall>f m. DCall f m \<in> set (inbox k2) \<longrightarrow> DCall f m \<in> set (inbox r1)" by auto
  have r1e: "r1 = r0" using r1(1) r0 by simp
  from vik_row[OF r0] obtain u1 where u1: "xt s t = Some u1" "held r0 = (xcheld u1 \<or> xw u1 \<noteq> None)" "runnable r0 = xr u1" "inbox r0 = xi u1" by blast
  have u01: "u1 = u0" using u1(1) u0(1) by simp
  have kk: "kk = c0(| cin := inbox k2, crun := runnable k2 |)" using H vck_wik_row[OF c0 k2] by simp
  have ro: "row_ok c0" using nic.cinvcD1[OF Ic] c0 by (simp add: inv_c_def)
  have "ccall c0 = CWaiting \<or> cfault c0 ==> runnable k2 = crun c0"
  proof -
    assume h: "ccall c0 = CWaiting \<or> cfault c0"
    then have "xcheld u0" using u0 by (auto simp: xcheld_def)
    then have "held r0" using u1 u01 by simp
    then show "runnable k2 = crun c0" using r1 r1e u1 u01 u0 by simp
  qed
  then show "row_ok kk" using kk row_ok_adj1[OF ro] by simp
next
  fix t kk assume H: "ct (vck (wik s k')) t = Some kk"
  then have "ct (vck s) t \<noteq> None" using xt_none_wik[of s k' t] by (auto simp: ct_vck)
  then obtain c0 where c0: "ct (vck s) t = Some c0" by auto
  from vck_row[OF c0] obtain u0 where u0: "xt s t = Some u0" by blast
  have r0e: "cs (vik s) t \<noteq> None" using u0 by (simp add: cs_vik)
  then obtain r0 where r0: "cs (vik s) t = Some r0" by auto
  have "cs k' t \<noteq> None" using ik_shape(1)[OF K, of t] r0e by simp
  then obtain k2 where k2: "cs k' t = Some k2" by auto
  from ik_shape(2)[OF K k2] r0 obtain r1 where r1: "cs (vik s) t = Some r1" "\<forall>f m. DCall f m \<in> set (inbox k2) \<longrightarrow> DCall f m \<in> set (inbox r1)" by auto
  have r1e: "r1 = r0" using r1(1) r0 by simp
  from vik_row[OF r0] obtain u1 where u1: "xt s t = Some u1" "inbox r0 = xi u1" by blast
  have u01: "u1 = u0" using u1(1) u0 by simp
  from vck_row[OF c0] u0 have cin0: "cin c0 = xi u0" by auto
  have kk: "kk = c0(| cin := inbox k2, crun := runnable k2 |)" using H vck_wik_row[OF c0 k2] by simp
  have "nic.rauth t c0" using nic.cinvcD2[OF Ic c0] .
  moreover have "\<forall>f m. DCall f m \<in> set (inbox k2) \<longrightarrow> DCall f m \<in> set (cin c0)" using r1 r1e u1 u01 cin0 by auto
  ultimately show "nic.rauth t kk" using kk rauth_adj1 by simp
qed

lemma na_cinvc:
  assumes Ic: "nic.cinvc (vck s)" and K: "nin.nnstep (vnk s) a = n'" and I: "nin.ninv (vnk s)"
  shows "nic.cinvc (vck (wnk s n'))"
  unfolding nic.cinvc_def inv_c_def
proof (intro conjI allI impI)
  fix t kk assume H: "ct (vck (wnk s n')) t = Some kk"
  then have "ct (vck s) t \<noteq> None" using xt_none_wnk[of s n' t] by (auto simp: ct_vck)
  then obtain c0 where c0: "ct (vck s) t = Some c0" by auto
  from vck_row[OF c0] obtain u0 where u0: "xt s t = Some u0" "ccall c0 = xc u0" "cfault c0 = xf u0" "crun c0 = xr u0" "cwn c0 = (xw u0 \<noteq> None)" by blast
  have r0e: "tks (vnk s) t \<noteq> None" using u0 by (simp add: tks_vnk)
  then obtain r0 where r0: "tks (vnk s) t = Some r0" by auto
  have "tks n' t \<noteq> None" using nk_shape(1)[OF I cross_from_cinvc[OF Ic] K, of t] r0e by simp
  then obtain k2 where k2: "tks n' t = Some k2" by auto
  from nk_shape(2)[OF I cross_from_cinvc[OF Ic] K k2] r0 obtain r1 where r1: "tks (vnk s) t = Some r1" "theld k2 = theld r1"
    "theld r1 \<longrightarrow> twait k2 = twait r1 \<and> trun k2 = trun r1" by auto
  have r1e: "r1 = r0" using r1(1) r0 by simp
  from vnk_row[OF r0] obtain u1 where u1: "xt s t = Some u1" "theld r0 = xcheld u1" "trun r0 = xr u1" "twait r0 = xw u1" by blast
  have u01: "u1 = u0" using u1(1) u0(1) by simp
  have kk: "kk = c0(| crun := trun k2, cwn := (twait k2 \<noteq> None) |)" using H vck_wnk_row[OF c0 k2] by simp
  have ro: "row_ok c0" using nic.cinvcD1[OF Ic] c0 by (simp add: inv_c_def)
  have "ccall c0 = CWaiting \<or> cfault c0 ==> trun k2 = crun c0 \<and> (twait k2 \<noteq> None) = cwn c0"
  proof -
    assume h: "ccall c0 = CWaiting \<or> cfault c0"
    then have "xcheld u0" using u0 by (auto simp: xcheld_def)
    then have "theld r0" using u1 u01 by simp
    then show "trun k2 = crun c0 \<and> (twait k2 \<noteq> None) = cwn c0" using r1 r1e u1 u01 u0 by simp
  qed
  then show "row_ok kk" using kk row_ok_adj2[OF ro] by simp
next
  fix t kk assume H: "ct (vck (wnk s n')) t = Some kk"
  then have "ct (vck s) t \<noteq> None" using xt_none_wnk[of s n' t] by (auto simp: ct_vck)
  then obtain c0 where c0: "ct (vck s) t = Some c0" by auto
  from vck_row[OF c0] obtain u0 where u0: "xt s t = Some u0" by blast
  have r0e: "tks (vnk s) t \<noteq> None" using u0 by (simp add: tks_vnk)
  then obtain r0 where r0: "tks (vnk s) t = Some r0" by auto
  have "tks n' t \<noteq> None" using nk_shape(1)[OF I cross_from_cinvc[OF Ic] K, of t] r0e by simp
  then obtain k2 where k2: "tks n' t = Some k2" by auto
  have kk: "kk = c0(| crun := trun k2, cwn := (twait k2 \<noteq> None) |)" using H vck_wnk_row[OF c0 k2] by simp
  have "nic.rauth t c0" using nic.cinvcD2[OF Ic c0] .
  then show "nic.rauth t kk" using kk rauth_adj2 by simp
qed

lemma ia_hndc: assumes "hndc (vck s)" shows "hndc (vck (wik s k'))"
  by (rule hndc_transfer[OF _ chand_wik assms]) (simp add: ct_none_vck xt_none_wik)

lemma na_hndc: assumes "hndc (vck s)" shows "hndc (vck (wnk s n'))"
  by (rule hndc_transfer[OF _ chand_wnk assms]) (simp add: ct_none_vck xt_none_wnk)

lemma ca_view:
  assumes H: "hndc (vck s)"
  shows "vck (wck s (nic.cstep (vck s) a)) = nic.cstep (vck s) a"
proof (rule vck_wck)
  fix u show "(ct (nic.cstep (vck s) a) u = None) = (xt s u = None)"
    using cstep_ckeep[OF H, of a] unfolding ckeep_def by (auto simp: ct_vck)
next
  fix u r assume R: "ct (nic.cstep (vck s) a) u = Some r"
  from cstep_ckeep[OF H, of a] R obtain r0 where r0: "ct (vck s) u = Some r0" "cwn r = cwn r0" unfolding ckeep_def by blast
  from vck_row[OF r0(1)] obtain u0 where "xt s u = Some u0" "cwn r0 = (xw u0 \<noteq> None)" by blast
  then show "\<exists>u0. xt s u = Some u0 \<and> cwn r = (xw u0 \<noteq> None)" using r0(2) by auto
qed

lemma xstep_inv: "xinv s ==> xinv (xstep s act)"
proof (cases act)
  case (XI a)
  assume I: "xinv s"
  obtain k' where K: "nik.nstep (vik s) a = k'" by blast
  have V: "vik (wik s k') = k'"
  proof (rule vik_wik)
    fix u show "(cs k' u = None) = (xt s u = None)" using ik_shape(1)[OF K, of u] by (simp add: cs_vik)
  next
    fix u r assume R: "cs k' u = Some r"
    from ik_shape(2)[OF K R] obtain r0 where r0: "cs (vik s) u = Some r0" "held r = held r0" by blast
    from vik_row[OF r0(1)] obtain u0 where "xt s u = Some u0" "held r0 = (xcheld u0 \<or> xw u0 \<noteq> None)" by blast
    then show "\<exists>u0. xt s u = Some u0 \<and> held r = (xcheld u0 \<or> xw u0 \<noteq> None)" using r0(2) by auto
  qed
  have a1: "inbox_auth ep (vik (wik s k'))" using V nik.nstep_inv[OF xinvD1[OF I], of a] K by simp
  have a2: "nin.ninv (vnk (wik s k'))"
    by (rule iffD1[OF ninv_cong[of "vnk s" "vnk (wik s k')"]]) (use xinvD2[OF I] wg_wik in simp_all)
  have a3: "nic.cinvc (vck (wik s k'))" by (rule ia_cinvc[OF xinvD3[OF I] K])
  have a4: "hndc (vck (wik s k'))" by (rule ia_hndc[OF xinvD4[OF I]])
  show ?thesis using a1 a2 a3 a4 XI K unfolding xinv_def by simp
next
  case (XN a)
  assume I: "xinv s"
  obtain n' where K: "nin.nnstep (vnk s) a = n'" by blast
  have C: "cross_nk (vnk s)" by (rule cross_from_cinvc[OF xinvD3[OF I]])
  have V: "vnk (wnk s n') = n'"
  proof (rule vnk_wnk)
    fix u show "(tks n' u = None) = (xt s u = None)" using nk_shape(1)[OF xinvD2[OF I] C K, of u] by (simp add: tks_vnk)
  next
    fix u r assume R: "tks n' u = Some r"
    from nk_shape(2)[OF xinvD2[OF I] C K R] obtain r0 where r0: "tks (vnk s) u = Some r0" "theld r = theld r0" by blast
    from vnk_row[OF r0(1)] obtain u0 where "xt s u = Some u0" "theld r0 = xcheld u0" by blast
    then show "\<exists>u0. xt s u = Some u0 \<and> theld r = xcheld u0" using r0(2) by auto
  qed
  have a1: "inbox_auth ep (vik (wnk s n'))"
    by (rule iffD1[OF inbox_auth_cong[of "vik s" "vik (wnk s n')"]]) (use xinvD1[OF I] inbox_vik_wnk in simp_all)
  have a2: "nin.ninv (vnk (wnk s n'))" using V nin.nnstep_inv[OF xinvD2[OF I], of a] K by simp
  have a3: "nic.cinvc (vck (wnk s n'))" by (rule na_cinvc[OF xinvD3[OF I] K xinvD2[OF I]])
  have a4: "hndc (vck (wnk s n'))" by (rule na_hndc[OF xinvD4[OF I]])
  show ?thesis using a1 a2 a3 a4 XN K unfolding xinv_def by simp
next
  case (XC a)
  assume I: "xinv s"
  let ?c = "nic.cstep (vck s) a"
  have V: "vck (wck s ?c) = ?c" by (rule ca_view[OF xinvD4[OF I]])
  have kp: "ckeep (vck s) ?c" by (rule cstep_ckeep[OF xinvD4[OF I]])
  have a1: "inbox_auth ep (vik (wck s ?c))" unfolding inbox_auth_def
  proof (intro allI impI)
    fix t kk f m assume H: "cs (vik (wck s ?c)) t = Some kk" and D: "DMsg f m \<in> set (inbox kk)"
    from vik_row[OF H] obtain u1 where u1: "xt (wck s ?c) t = Some u1" "inbox kk = xi u1" by blast
    have cr: "ct (vck (wck s ?c)) t = Some (| cin = xi u1, crun = xr u1, ccall = xc u1, cslot = xs u1, cfault = xf u1,
                cwn = (xw u1 \<noteq> None), chand = xh u1, crest = xrs u1, cseq = xq u1 |)" using u1 by (simp add: ct_vck)
    then have cc: "ct ?c t = Some (| cin = xi u1, crun = xr u1, ccall = xc u1, cslot = xs u1, cfault = xf u1,
                cwn = (xw u1 \<noteq> None), chand = xh u1, crest = xrs u1, cseq = xq u1 |)" using V by simp
    have kpt: "\<forall>r. ct ?c t = Some r \<longrightarrow> (\<exists>r0. ct (vck s) t = Some r0 \<and> (\<forall>f m. DMsg f m \<in> set (cin r) \<longrightarrow> DMsg f m \<in> set (cin r0)))"
      using kp unfolding ckeep_def by blast
    from mp[OF spec[OF kpt] cc] obtain r0 where r0: "ct (vck s) t = Some r0" "\<forall>f m. DMsg f m \<in> set (xi u1) \<longrightarrow> DMsg f m \<in> set (cin r0)"
      by auto
    from vck_row[OF r0(1)] obtain u0 where u0: "xt s t = Some u0" "cin r0 = xi u0" by blast
    have rv: "cs (vik s) t = Some (| inbox = xi u0, outst = xo u0, runnable = xr u0, held = (xcheld u0 \<or> xw u0 \<noteq> None) |)" using u0 by (simp add: cs_vik)
    have "DMsg f m \<in> set (inbox (| inbox = xi u0, outst = xo u0, runnable = xr u0, held = (xcheld u0 \<or> xw u0 \<noteq> None) |))"
      using r0(2) D u1(2) u0(2) by simp
    then show "ep f t" using inbox_authD[OF xinvD1[OF I] rv] by blast
  qed
  have a2: "nin.ninv (vnk (wck s ?c))"
    by (rule iffD1[OF ninv_cong[of "vnk s" "vnk (wck s ?c)"]]) (use xinvD2[OF I] wg_wck in simp_all)
  have a3: "nic.cinvc (vck (wck s ?c))" using V nic.cstep_inv[OF xinvD3[OF I], of a] by simp
  have h1: "hndc ?c"
  proof (rule hndc_transfer[where c = "vck s"])
    fix u show "(ct ?c u = None) = (ct (vck s) u = None)" using kp unfolding ckeep_def by blast
  next
    fix u r assume "ct ?c u = Some r"
    then show "\<exists>r0. ct (vck s) u = Some r0 \<and> chand r = chand r0" using kp unfolding ckeep_def by blast
  next
    show "hndc (vck s)" by (rule xinvD4[OF I])
  qed
  have a4: "hndc (vck (wck s ?c))" using V h1 by simp
  show ?thesis using a1 a2 a3 a4 XC unfolding xinv_def by simp
qed


section \<open>Local respect\<close>

lemma xstep_local_respect:
  assumes I: "xinv s" and nf: "\<not> flow (dm (xactor act)) D"
  shows "xeqv D s (xstep s act)"
proof (cases act)
  case (XI a)
  have nfa: "\<not> flow (dm (nik.actor a)) D" using nf XI by simp
  have e: "nik.eqv D (vik s) (nik.nstep (vik s) a)" by (rule nik.nstep_local_respect[OF xinvD1[OF I] nfa])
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
  have e: "nin.eqv D (vnk s) (nin.nnstep (vnk s) a)" by (rule nin.nnstep_local_respect[OF xinvD2[OF I] nfa])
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
  have e: "nic.ceqv D (vck s) (nic.cstep (vck s) a)" by (rule nic.cstep_local_respect[OF xinvD3[OF I] nfa])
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

section \<open>Step consistency\<close>

lemma xeqv_views:
  assumes "xeqv D s t"
  shows "nik.eqv D (vik s) (vik t)" "nin.eqv D (vnk s) (vnk t)" "nic.ceqv D (vck s) (vck t)"
proof -
  have R: "\<And>u. dm u = D ==> xt s u = xt t u" using assms by (simp add: xeqv_def)
  show "nik.eqv D (vik s) (vik t)" unfolding nik.eqv_def by (intro allI impI) (rule vik_eq[OF R])
  show "nin.eqv D (vnk s) (vnk t)" unfolding nin.eqv_def
  proof (intro conjI allI impI)
    fix u assume "dm u = D" then show "tks (vnk s) u = tks (vnk t) u" by (rule vnk_eq[OF R])
  next
    fix m assume "nd m = D" then show "ntfs (vnk s) m = ntfs (vnk t) m" using assms by (simp add: xeqv_def)
  qed
  show "nic.ceqv D (vck s) (vck t)" unfolding nic.ceqv_def by (intro allI impI) (rule vck_eq[OF R])
qed

lemma xstep_step_consistency:
  assumes I: "xinv s" "xinv t" and src: "\<forall>v. flow v (dm (xactor act)) \<longrightarrow> xeqv v s t" and eD: "xeqv D s t"
  shows "xeqv D (xstep s act) (xstep t act)"
proof (cases act)
  case (XI a)
  have c1: "nik.eqv D (nik.nstep (vik s) a) (nik.nstep (vik t) a)"
    by (rule nik.nstep_step_consistency[OF xinvD1[OF I(1)] xinvD1[OF I(2)] _ xeqv_views(1)[OF eD]])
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
    by (rule nin.nnstep_step_consistency[OF xinvD2[OF I(1)] xinvD2[OF I(2)] _ xeqv_views(2)[OF eD]])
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
    by (rule nic.cstep_step_consistency[OF xinvD3[OF I(1)] xinvD3[OF I(2)] _ xeqv_views(3)[OF eD]])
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

section \<open>The unwinding instance and the theorem\<close>

sublocale xnc: unwinding2 xstep "\<lambda>act. dm (xactor act)" flow xeqv xinv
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
  fix s a show "xinv s ==> xinv (xstep s a)" by (rule xstep_inv)
next
  fix s a u show "xinv s ==> \<not> flow (dm (xactor a)) u ==> xeqv u s (xstep s a)" by (rule xstep_local_respect)
next
  fix s t a u
  show "xinv s ==> xinv t ==> (\<forall>v. flow v (dm (xactor a)) \<longrightarrow> xeqv v s t) ==> xeqv u s t ==> xeqv u (xstep s a) (xstep t a)"
    by (rule xstep_step_consistency)
qed

text \<open>THE THEOREM.  Run any list of actions (send, receive, signal, wait, call, reply, collect, fault, restart, receive-call) from two combined states that agree on every domain that may
  flow to [u]: the rows of [u]'s tasks (all eleven fields) and its notification objects are the same as after running only the actions of domains that may flow to [u].\<close>
theorem xcomp_noninterference:
  assumes "xinv s" "xinv t" "\<forall>v. flow v u \<longrightarrow> xeqv v s t"
  shows "xeqv u (xnc.run s as) (xnc.run t (xnc.purge u as))"
  using xnc.noninterference[OF assms] .

corollary xcomp_actions_that_cannot_flow_are_invisible:
  assumes "xinv s"
  shows "xeqv u (xnc.run s as) (xnc.run s (xnc.purge u as))"
proof -
  have "\<forall>v. flow v u \<longrightarrow> xeqv v s s" by (simp add: xeqv_def)
  from xcomp_noninterference[OF assms assms this] show ?thesis .
qed

end

end

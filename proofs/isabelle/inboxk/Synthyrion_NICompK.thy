(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: NON-INTERFERENCE OF THE COMBINED SYSTEM (PROOF-ISABELLE, coordinator order 1).  ONE state
   (Synthyrion_ComposeK: task rows with inbox, outstanding sends, runnable, held, notification wait and hand-over; the
   notification objects), ONE action set (send, receive, signal, wait), ONE policy, ONE theorem, the unwinding theorem
   of Synthyrion_NIK.  The operations are the ones of Synthyrion_InboxK and Synthyrion_NtfnK run on views of the combined state and
   written back, so the flags the kernel shares are shared here: a send's wake of its target reads the target's
   notification-wait state (lib.rs:1836-1850, ipcx.rs:466-475) and a signal's wake of a waiter or bound task writes
   the same runnable flag a send writes.

   THE POLICY is the conjunction of the two component policies (Synthyrion_NIK: endpoint WRITE gives flow both ways;
   Synthyrion_NINtfnK: notification WRITE / READ give flow both ways; bound task and waiter authority invariants) over ONE
   assignment of domains to tasks.  The combined invariant is the pair of component invariants on the two views.
   WHAT IS PROVED: ucomp_noninterference: from two combined states that agree on every domain that may flow to u,
   any run of send / receive / signal / wait actions gives u the view it gets from only the actions of domains that
   may flow to u; the view of a domain is its complete task rows (all six fields) and its notification objects.
   The proof lifts the two component proofs through the view / write-back functions: a component step is
   unchanged outside its own fields, so no operation of one component can disturb the other's rows.
   NOT COVERED: IRQ delivery and handler operations (their own state is not in the combined model), call / reply /
   fault (Synthyrion_CallK has its own state), timing, any refinement.  Model proof. *)
theory Synthyrion_NICompK
  imports Synthyrion_ComposeK
begin

datatype uact = IA nact | NA nnact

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

locale comp_policy = nik: nik_policy dm flow ep + nin: nin_policy dm nd flow sig wt
  for dm :: "nat => 'd" and nd :: "nat => 'd" and flow :: "'d => 'd => bool"
  and ep :: "nat => nat => bool" and sig :: "nat => nat => bool" and wt :: "nat => nat => bool"
begin

lemma shape_ik:
  assumes "nik.nstep k act = k'"
  shows "(cs k' u = None) = (cs k u = None)" "cs k' u = Some r ==> \<exists>r0. cs k u = Some r0 \<and> held r = held r0"
proof -
  have sh: "(cs k' u = None) = (cs k u = None) \<and> (cs k' u = Some r \<longrightarrow> (\<exists>r0. cs k u = Some r0 \<and> held r = held r0))"
  proof (cases act)
    case (ASend a t m b)
    show ?thesis
    proof (cases "ep a t")
      case False then show ?thesis using assms ASend by (simp add: nik.nstep.simps)
    next
      case True
      show ?thesis
      proof (cases "send_k k a t m b")
        case (SDone k2) then show ?thesis using assms ASend True send_shape[OF SDone] by (simp add: nik.nstep.simps)
      next
        case SInvalid then show ?thesis using assms ASend True by (simp add: nik.nstep.simps)
      next
        case SWouldBlock then show ?thesis using assms ASend True by (simp add: nik.nstep.simps)
      qed
    qed
  next
    case (ARecv c obj fp)
    obtain r0 k2 where R: "recv_k k c obj fp = (r0, k2)" by (cases "recv_k k c obj fp") auto
    show ?thesis using assms ARecv R recv_shape[OF R] by (simp add: nik.nstep.simps)
  qed
  show "(cs k' u = None) = (cs k u = None)" using sh by blast
  show "cs k' u = Some r ==> \<exists>r0. cs k u = Some r0 \<and> held r = held r0" using sh by blast
qed

lemma shape_nk:
  assumes "nin.nnstep n0 act = n1"
  shows "(tks n1 u = None) = (tks n0 u = None)" "tks n1 u = Some r ==> \<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0"
proof -
  have sh: "(tks n1 u = None) = (tks n0 u = None) \<and> (tks n1 u = Some r \<longrightarrow> (\<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0))"
  proof (cases act)
    case (NSig a n b)
    show ?thesis
    proof (cases "sig a n")
      case True
      have e: "n1 = snd (signal_k n0 a n b True)" using assms NSig True by (simp add: nin.nnstep.simps)
      have s1: "(tks (snd (signal_k n0 a n b True)) u = None) = (tks n0 u = None)"
        by (rule signal_shape(1))
      have s2: "tks (snd (signal_k n0 a n b True)) u = Some r ==> \<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0"
        by (rule signal_shape(2))
      show ?thesis
      proof (intro conjI impI)
        show "(tks n1 u = None) = (tks n0 u = None)" using e s1 by simp
      next
        assume "tks n1 u = Some r"
        then have "tks (snd (signal_k n0 a n b True)) u = Some r" using e by simp
        from s2[OF this] show "\<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0" .
      qed
    next
      case False then show ?thesis using assms NSig by (simp add: nin.nnstep.simps)
    qed
  next
    case (NWait w n)
    show ?thesis
    proof (cases "wt w n")
      case True
      have e: "n1 = snd (wait_k n0 w n True)" using assms NWait True by (simp add: nin.nnstep.simps)
      have s1: "(tks (snd (wait_k n0 w n True)) u = None) = (tks n0 u = None)"
        by (rule wait_shape(1))
      have s2: "tks (snd (wait_k n0 w n True)) u = Some r ==> \<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0"
        by (rule wait_shape(2))
      show ?thesis
      proof (intro conjI impI)
        show "(tks n1 u = None) = (tks n0 u = None)" using e s1 by simp
      next
        assume "tks n1 u = Some r"
        then have "tks (snd (wait_k n0 w n True)) u = Some r" using e by simp
        from s2[OF this] show "\<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0" .
      qed
    next
      case False then show ?thesis using assms NWait by (simp add: nin.nnstep.simps)
    qed
  qed
  show "(tks n1 u = None) = (tks n0 u = None)" using sh by blast
  show "tks n1 u = Some r ==> \<exists>r0. tks n0 u = Some r0 \<and> theld r = theld r0" using sh by blast
qed

lemma vik_step:
  assumes "nik.nstep (vik s) act = k'"
  shows "vik (wik s k') = k'"
proof (rule vik_wik)
  fix u show "(cs k' u = None) = (ut s u = None)" using shape_ik(1)[OF assms] by (simp add: cs_vik)
next
  fix u r assume H: "cs k' u = Some r"
  from shape_ik(2)[OF assms H] obtain r0 where "cs (vik s) u = Some r0" "held r = held r0" by blast
  then show "\<exists>u0. ut s u = Some u0 \<and> held r = (uh u0 \<or> uw u0 \<noteq> None)" by (cases "ut s u") (auto simp: cs_vik)
qed

lemma vnk_step:
  assumes "nin.nnstep (vnk s) act = n1"
  shows "vnk (wnk s n1) = n1"
proof (rule vnk_wnk)
  fix u show "(tks n1 u = None) = (ut s u = None)" using shape_nk(1)[OF assms] by (simp add: tks_vnk)
next
  fix u r assume H: "tks n1 u = Some r"
  from shape_nk(2)[OF assms H] obtain r0 where "tks (vnk s) u = Some r0" "theld r = theld r0" by blast
  then show "\<exists>u0. ut s u = Some u0 \<and> theld r = uh u0" by (cases "ut s u") (auto simp: tks_vnk)
qed

fun uactor :: "uact => nat" where
  "uactor (IA a) = nik.actor a" | "uactor (NA a) = nin.nactor a"

fun ustep :: "ust => uact => ust" where
  "ustep s (IA a) = wik s (nik.nstep (vik s) a)"
| "ustep s (NA a) = wnk s (nin.nnstep (vnk s) a)"

definition ueqv :: "'d => ust => ust => bool" where
  "ueqv D s t = ((\<forall>u. dm u = D \<longrightarrow> ut s u = ut t u) \<and> (\<forall>m. nd m = D \<longrightarrow> un s m = un t m))"

definition cinv :: "ust => bool" where
  "cinv s == inbox_auth ep (vik s) \<and> nin.ninv (vnk s)"

lemma ueqv_ik: "ueqv D s t ==> nik.eqv D (vik s) (vik t)"
  by (simp add: ueqv_def nik.eqv_def cs_vik)

lemma ueqv_nk: "ueqv D s t ==> nin.eqv D (vnk s) (vnk t)"
  by (simp add: ueqv_def nin.eqv_def tks_vnk)

lemma ninv_ik_step: "nin.ninv (vnk s) ==> nin.ninv (vnk (wik s k'))"
proof -
  assume I: "nin.ninv (vnk s)"
  have e1: "ntfs (vnk (wik s k')) = ntfs (vnk s)" by simp
  have e2: "\<And>u. wg (vnk (wik s k')) u = wg (vnk s) u"
    by (auto simp: wg_def tks_vnk ut_wik split: option.splits)
  have "inv_n (vnk (wik s k')) = inv_n (vnk s)" using inv_n_cong[OF e1 e2] by simp
  then show ?thesis using I e1 unfolding nin.ninv_def by simp
qed

lemma ustep_inv: "cinv s ==> cinv (ustep s act)"
proof (cases act)
  case (IA a)
  assume I: "cinv s"
  obtain k' where k': "nik.nstep (vik s) a = k'" by simp
  have "inbox_auth ep k'" using nik.nstep_inv[of "vik s" a] I k' by (simp add: cinv_def)
  then show ?thesis using IA k' vik_step[OF k'] ninv_ik_step[of s k'] I by (simp add: cinv_def)
next
  case (NA a)
  assume I: "cinv s"
  obtain n1 where n1: "nin.nnstep (vnk s) a = n1" by simp
  have "nin.ninv n1" using nin.nnstep_inv[of "vnk s" a] I n1 by (simp add: cinv_def)
  moreover have "inbox_auth ep (vik (wnk s n1)) = inbox_auth ep (vik s)"
    by (rule inbox_auth_cong) (auto simp: cs_vik ut_wnk split: option.splits)
  ultimately show ?thesis using NA n1 vnk_step[OF n1] I by (simp add: cinv_def)
qed

lemma ustep_local_respect:
  assumes I: "cinv s" and nf: "\<not> flow (dm (uactor act)) D"
  shows "ueqv D s (ustep s act)"
proof (cases act)
  case (IA a)
  have "nik.eqv D (vik s) (nik.nstep (vik s) a)" using nik.nstep_local_respect[where s = "vik s" and act = a and D = D] I nf IA by (simp add: cinv_def)
  then have "\<forall>u. dm u = D \<longrightarrow> ut s u = ut (wik s (nik.nstep (vik s) a)) u"
    using wik_same_row by (auto simp: nik.eqv_def)
  then show ?thesis using IA by (simp add: ueqv_def)
next
  case (NA a)
  have "nin.eqv D (vnk s) (nin.nnstep (vnk s) a)" using nin.nnstep_local_respect[where s = "vnk s" and act = a and D = D] I nf NA by (simp add: cinv_def)
  then have "(\<forall>u. dm u = D \<longrightarrow> ut s u = ut (wnk s (nin.nnstep (vnk s) a)) u) \<and> (\<forall>m. nd m = D \<longrightarrow> un s m = ntfs (nin.nnstep (vnk s) a) m)"
    using wnk_same_row by (auto simp: nin.eqv_def tks_vnk)
  then show ?thesis using NA by (simp add: ueqv_def)
qed

lemma ustep_step_consistency:
  assumes I: "cinv s" "cinv t"
      and src: "\<forall>v. flow v (dm (uactor act)) \<longrightarrow> ueqv v s t" and eD: "ueqv D s t"
  shows "ueqv D (ustep s act) (ustep t act)"
proof (cases act)
  case (IA a)
  have c: "nik.eqv D (nik.nstep (vik s) a) (nik.nstep (vik t) a)"
    by (rule nik.nstep_step_consistency) (use I src eD IA in \<open>auto simp: cinv_def ueqv_ik\<close>)
  show ?thesis unfolding ueqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "ut s u = ut t u" using eD du by (simp add: ueqv_def)
    moreover have "cs (nik.nstep (vik s) a) u = cs (nik.nstep (vik t) a) u" using c du by (simp add: nik.eqv_def)
    ultimately have "ut (wik s (nik.nstep (vik s) a)) u = ut (wik t (nik.nstep (vik t) a)) u" by (rule wik_det)
    then show "ut (ustep s act) u = ut (ustep t act) u" using IA by simp
  next
    fix m assume "nd m = D"
    then show "un (ustep s act) m = un (ustep t act) m" using eD IA by (simp add: ueqv_def)
  qed
next
  case (NA a)
  have c: "nin.eqv D (nin.nnstep (vnk s) a) (nin.nnstep (vnk t) a)"
    by (rule nin.nnstep_step_consistency) (use I src eD NA in \<open>auto simp: cinv_def ueqv_nk\<close>)
  show ?thesis unfolding ueqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "ut s u = ut t u" using eD du by (simp add: ueqv_def)
    moreover have "tks (nin.nnstep (vnk s) a) u = tks (nin.nnstep (vnk t) a) u" using c du by (simp add: nin.eqv_def)
    ultimately have "ut (wnk s (nin.nnstep (vnk s) a)) u = ut (wnk t (nin.nnstep (vnk t) a)) u" by (rule wnk_det)
    then show "ut (ustep s act) u = ut (ustep t act) u" using NA by simp
  next
    fix m assume dm': "nd m = D"
    show "un (ustep s act) m = un (ustep t act) m" using c dm' NA by (simp add: nin.eqv_def)
  qed
qed

sublocale uni: unwinding2 ustep "\<lambda>act. dm (uactor act)" flow ueqv cinv
proof (unfold_locales)
  fix d show "flow d d" by (rule nik.flow_refl)
next
  fix d1 d2 d3 show "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3" by (rule nik.flow_trans)
next
  fix u s show "ueqv u s s" by (simp add: ueqv_def)
next
  fix u s t show "ueqv u s t ==> ueqv u t s" by (simp add: ueqv_def)
next
  fix u s t r show "ueqv u s t ==> ueqv u t r ==> ueqv u s r" by (simp add: ueqv_def)
next
  fix s a show "cinv s ==> cinv (ustep s a)" by (rule ustep_inv)
next
  fix s a u show "cinv s ==> \<not> flow (dm (uactor a)) u ==> ueqv u s (ustep s a)" by (rule ustep_local_respect)
next
  fix s t a u
  show "cinv s ==> cinv t ==> (\<forall>v. flow v (dm (uactor a)) \<longrightarrow> ueqv v s t) ==> ueqv u s t ==> ueqv u (ustep s a) (ustep t a)"
    by (rule ustep_step_consistency)
qed

text \<open>THE THEOREM, for the whole system.  Run any list of send / receive / signal / wait actions from two combined
  states that agree on every domain that may flow to [u]: the view of [u] (its task rows and notification objects) is the
  same as after running only the actions of domains that may flow to [u].\<close>
theorem ucomp_noninterference:
  assumes "cinv s" "cinv t" "\<forall>v. flow v u \<longrightarrow> ueqv v s t"
  shows "ueqv u (uni.run s as) (uni.run t (uni.purge u as))"
  using uni.noninterference[OF assms] .

corollary ucomp_actions_that_cannot_flow_are_invisible:
  assumes "cinv s"
  shows "ueqv u (uni.run s as) (uni.run s (uni.purge u as))"
proof -
  have "\<forall>v. flow v u \<longrightarrow> ueqv v s s" by (simp add: ueqv_def)
  from ucomp_noninterference[OF assms assms this] show ?thesis .
qed

end

end

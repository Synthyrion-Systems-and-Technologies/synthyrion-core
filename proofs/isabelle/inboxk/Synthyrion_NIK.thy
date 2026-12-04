(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: NON-INTERFERENCE of the kernel-faithful word IPC (Synthyrion_InboxK: send, receive) under an explicit
   information-flow policy (PROOF-ISABELLE, after integrity; coordinator order).  Imports Synthyrion_IntegK; the older
   Synthyrion_NI* / Synthyrion_Rushby theories are untouched (the unwinding theorem below is an own copy of the Rushby 1992
   argument for a transitive policy, strengthened as noted).

   THE POLICY NAMES THE AUTHORISED CHANNELS.  Tasks carry a security domain [dm]; [flow] is a reflexive,
   transitive relation on domains; [ep a t] says task a holds an Endpoint capability with WRITE to task t
   (cspace.rs:940-946 send_ids).  The ONE assumption linking capabilities to flow is (ep_flow): an endpoint
   capability from a to t gives flow BOTH WAYS between their domains.  The back edge is not optional: a receive
   by t releases the sender's outstanding count (lib.rs:1797-1801 release_sent), and a send's success depends on
   the target's inbox being full (lib.rs:1692-1710): so information moves from t to a.  (The Lean model's
   "inflight_is_a_covert_channel" is this edge; here it is written into the policy and proved sufficient.)

   WHAT IS PROVED (noninterference, instance nik): for any run of send and receive actions, the view of domain u
   after the run equals its view after running ONLY the actions of domains that may flow to u, from any two start
   states that agree on every domain that may flow to u (and satisfy inbox_auth).  View of u = the rows
   (inbox, outstanding, runnable, held) of the tasks of domain u.
   KERNEL ASSUMPTIONS: send/recv as in Synthyrion_InboxK (lib.rs:1343-1364, cspace.rs:940-956, lib.rs:1713-1749); an
   unauthorised send is refused before the model runs (the capability check), so it is the identity.
   NOT COVERED: notifications and IRQ (their footprints are in Synthyrion_IntegK; their NI needs the waiter/bound
   authority edges, a later unit), call/reply, capability transfer, timing channels, the scheduler. *)
theory Synthyrion_NIK
  imports Synthyrion_IntegK
begin

section \<open>The unwinding theorem (transitive policy, invariant, step consistency over the actor's sources)\<close>

locale unwinding2 =
  fixes step :: "'s => 'a => 's" and dom :: "'a => 'd" and flow :: "'d => 'd => bool"
    and equiv :: "'d => 's => 's => bool" and inv :: "'s => bool"
  assumes flow_refl: "flow d d"
    and flow_trans: "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3"
    and eq_refl: "equiv u s s"
    and eq_sym: "equiv u s t ==> equiv u t s"
    and eq_trans: "equiv u s t ==> equiv u t r ==> equiv u s r"
    and inv_step: "inv s ==> inv (step s a)"
    and local_respect: "inv s ==> \<not> flow (dom a) u ==> equiv u s (step s a)"
    and step_consistency: "inv s ==> inv t ==> (\<forall>v. flow v (dom a) \<longrightarrow> equiv v s t) ==> equiv u s t
                           ==> equiv u (step s a) (step t a)"
begin

fun run :: "'s => 'a list => 's" where
  "run s [] = s"
| "run s (a # as) = run (step s a) as"

definition purge :: "'d => 'a list => 'a list" where
  "purge u as \<equiv> filter (\<lambda>a. flow (dom a) u) as"

lemma run_inv: "inv s ==> inv (run s as)"
  by (induction as arbitrary: s) (simp_all add: inv_step)

theorem noninterference:
  assumes I: "inv s" "inv t" and H: "\<forall>v. flow v u \<longrightarrow> equiv v s t"
  shows "equiv u (run s as) (run t (purge u as))"
  using I H
proof (induction as arbitrary: s t)
  case Nil then show ?case using flow_refl by (simp add: purge_def)
next
  case (Cons a as)
  show ?case
  proof (cases "flow (dom a) u")
    case True
    have step_h: "\<forall>v. flow v u \<longrightarrow> equiv v (step s a) (step t a)"
    proof (intro allI impI)
      fix v assume fv: "flow v u"
      show "equiv v (step s a) (step t a)"
      proof (cases "flow (dom a) v")
        case True2: True
        have srcs: "\<forall>w. flow w (dom a) \<longrightarrow> equiv w s t"
          using Cons.prems(3) flow_trans[OF True2 fv] flow_trans by blast
        show ?thesis using step_consistency[OF Cons.prems(1) Cons.prems(2) srcs] Cons.prems(3) fv by blast
      next
        case False2: False
        have "equiv v s (step s a)" by (rule local_respect[OF Cons.prems(1) False2])
        moreover have "equiv v t (step t a)" by (rule local_respect[OF Cons.prems(2) False2])
        moreover have "equiv v s t" using Cons.prems(3) fv by blast
        ultimately show ?thesis using eq_sym eq_trans by blast
      qed
    qed
    from Cons.IH[OF inv_step[OF Cons.prems(1)] inv_step[OF Cons.prems(2)] step_h] True show ?thesis by (simp add: purge_def)
  next
    case False
    have step_h: "\<forall>v. flow v u \<longrightarrow> equiv v (step s a) t"
    proof (intro allI impI)
      fix v assume fv: "flow v u"
      have nf: "\<not> flow (dom a) v" using False fv flow_trans by blast
      have "equiv v s (step s a)" by (rule local_respect[OF Cons.prems(1) nf])
      moreover have "equiv v s t" using Cons.prems(3) fv by blast
      ultimately show "equiv v (step s a) t" using eq_sym eq_trans by blast
    qed
    from Cons.IH[OF inv_step[OF Cons.prems(1)] Cons.prems(2) step_h] False show ?thesis by (simp add: purge_def)
  qed
qed

end

section \<open>Actions and the generic facts about send and receive rows\<close>

datatype nact = ASend nat nat nat nat | ARecv nat nat bool

lemma send_inbox_sets:
  assumes "send_k s a t m b = SDone s'" "cs s' u = Some k'" "d \<in> set (inbox k')"
  shows "\<exists>k. cs s u = Some k \<and> (d \<in> set (inbox k) \<or> (u = t \<and> d = (if b = 0 then DMsg a m else DBadged a m b)))"
  using assms
  by (auto simp: send_k_def cs_modk split: option.splits if_splits)

lemma send_keeps_inbox_auth_all:
  assumes I: "inbox_auth ep s" and A: "ep a t" and S: "send_k s a t m b = SDone s'"
  shows "inbox_auth ep s'"
  unfolding inbox_auth_def
proof (intro allI impI)
  fix u k f mm assume H: "cs s' u = Some k" "DMsg f mm \<in> set (inbox k)"
  from send_inbox_sets[OF S H(1) H(2)] obtain k0 where k0: "cs s u = Some k0"
    and d: "DMsg f mm \<in> set (inbox k0) \<or> (u = t \<and> DMsg f mm = (if b = 0 then DMsg a m else DBadged a m b))" by blast
  show "ep f u"
  proof (cases "DMsg f mm \<in> set (inbox k0)")
    case True then show ?thesis using inbox_authD[OF I k0] by blast
  next
    case False
    then have "u = t" "DMsg f mm = (if b = 0 then DMsg a m else DBadged a m b)" using d by auto
    then show ?thesis using A by (cases "b = 0") auto
  qed
qed

lemma send_rows:
  assumes "cs s a = cs s2 a" "cs s t = cs s2 t"
  shows "(case send_k s a t m b of
            SDone s' => (case send_k s2 a t m b of SDone s2' => cs s' a = cs s2' a \<and> cs s' t = cs s2' t | _ => False)
          | r => send_k s2 a t m b = r)"
  using assms
  by (auto simp: send_k_def cs_modk split: option.splits if_splits sres.splits)

lemma recv_rows:
  assumes "cs s c = cs s2 c" "\<forall>f \<in> front_sender (inbox_of s c). cs s f = cs s2 f"
  shows "\<forall>u. u \<in> {c} \<union> front_sender (inbox_of s c) \<longrightarrow> cs (snd (recv_k s c obj fp)) u = cs (snd (recv_k s2 c obj fp)) u"
proof -
  have ib: "inbox_of s c = inbox_of s2 c" using assms(1) by (simp add: inbox_of_def)
  show ?thesis
  proof (cases "obj \<noteq> c \<or> fp \<or> front_rich (inbox_of s c)")
    case True
    then have "snd (recv_k s c obj fp) = s" "snd (recv_k s2 c obj fp) = s2" using ib by (simp_all add: recv_k_def)
    then show ?thesis using assms by auto
  next
    case False
    show ?thesis
    proof (cases "inbox_of s c")
      case Nil
      then have "snd (recv_k s c obj fp) = s" "snd (recv_k s2 c obj fp) = s2" using False ib by (simp_all add: recv_k_def)
      then show ?thesis using assms by auto
    next
      case (Cons d rest)
      show ?thesis
      proof (cases d)
        case (DMsg f m)
        have i2: "inbox_of s2 c = DMsg f m # rest" using ib Cons DMsg by simp
        have e1: "snd (recv_k s c obj fp) = release (modk s c (\<lambda>k. k(| inbox := rest |))) f"
          using False Cons DMsg by (simp add: recv_k_def)
        have e2: "snd (recv_k s2 c obj fp) = release (modk s2 c (\<lambda>k. k(| inbox := rest |))) f"
          using False ib i2 by (simp add: recv_k_def)
        have fr: "front_sender (inbox_of s c) = {f}" using Cons DMsg by (simp add: front_sender_def)
        show ?thesis using e1 e2 assms fr by (auto simp: release_cs cs_modk)
      next
        case (DBounce m)
        have i2: "inbox_of s2 c = DBounce m # rest" using ib Cons DBounce by simp
        have e1: "snd (recv_k s c obj fp) = release (modk s c (\<lambda>k. k(| inbox := rest |))) c"
          using False Cons DBounce by (simp add: recv_k_def)
        have e2: "snd (recv_k s2 c obj fp) = release (modk s2 c (\<lambda>k. k(| inbox := rest |))) c"
          using False ib i2 by (simp add: recv_k_def)
        have fr: "front_sender (inbox_of s c) = {}" using Cons DBounce by (simp add: front_sender_def)
        show ?thesis using e1 e2 assms fr by (auto simp: release_cs cs_modk)
      next
        case (DBadged x y z) then show ?thesis using False Cons by (simp add: front_rich_def)
      next
        case (DCall x y) then show ?thesis using False Cons by (simp add: front_rich_def)
      qed
    qed
  qed
qed

section \<open>The policy and the instance\<close>

locale nik_policy =
  fixes dm :: "nat => 'd" and flow :: "'d => 'd => bool" and ep :: "nat => nat => bool"
  assumes flow_refl: "flow d d"
    and flow_trans: "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3"
    and ep_flow: "ep a t ==> flow (dm a) (dm t) \<and> flow (dm t) (dm a)"
begin

fun actor :: "nact => nat" where
  "actor (ASend a t m b) = a" | "actor (ARecv c obj fp) = c"

fun nstep :: "kst => nact => kst" where
  "nstep s (ASend a t m b) = (if ep a t then (case send_k s a t m b of SDone s' => s' | _ => s) else s)"
| "nstep s (ARecv c obj fp) = snd (recv_k s c obj fp)"

definition eqv :: "'d => kst => kst => bool" where
  "eqv D s t = (\<forall>u. dm u = D \<longrightarrow> cs s u = cs t u)"

lemma nstep_inv: "inbox_auth ep s ==> inbox_auth ep (nstep s act)"
proof (cases act)
  case (ASend a t m b)
  assume I: "inbox_auth ep s"
  show ?thesis
  proof (cases "ep a t")
    case False then show ?thesis using I ASend by simp
  next
    case True
    show ?thesis
    proof (cases "send_k s a t m b")
      case SInvalid then show ?thesis using I ASend True by simp
    next
      case SWouldBlock then show ?thesis using I ASend True by simp
    next
      case (SDone s') then show ?thesis using ASend True send_keeps_inbox_auth_all[OF I True SDone] by simp
    qed
  qed
next
  case (ARecv c obj fp)
  assume I: "inbox_auth ep s"
  obtain r s' where R: "recv_k s c obj fp = (r, s')" by (cases "recv_k s c obj fp") auto
  show ?thesis using ARecv recv_keeps_inbox_auth[OF I R] R by simp
qed

lemma nstep_local_respect:
  assumes I: "inbox_auth ep s" and nf: "\<not> flow (dm (actor act)) D"
  shows "eqv D s (nstep s act)"
proof (cases act)
  case (ASend a t m b)
  show ?thesis
  proof (cases "ep a t")
    case False then show ?thesis using ASend by (simp add: eqv_def)
  next
    case True
    show ?thesis
    proof (cases "send_k s a t m b")
      case (SDone s')
      have ch: "changed_ik s s' \<subseteq> {a, t}" by (rule send_integrity[OF SDone])
      have "\<forall>u. dm u = D \<longrightarrow> cs s u = cs s' u"
      proof (intro allI impI)
        fix u assume du: "dm u = D"
        have "u \<noteq> a" using nf ASend du flow_refl by auto
        moreover have "u \<noteq> t" using nf ASend du ep_flow[OF True] by auto
        ultimately have "u \<notin> changed_ik s s'" using ch by auto
        then show "cs s u = cs s' u" by (simp add: changed_ik_def)
      qed
      then show ?thesis using ASend True SDone by (simp add: eqv_def)
    qed (use ASend True in \<open>simp_all add: eqv_def\<close>)
  qed
next
  case (ARecv c obj fp)
  obtain r s' where R: "recv_k s c obj fp = (r, s')" by (cases "recv_k s c obj fp") auto
  have ch: "changed_ik s s' \<subseteq> {u. u = c \<or> ep u c}" by (rule recv_integrity_authorised[OF I R])
  have "\<forall>u. dm u = D \<longrightarrow> cs s u = cs s' u"
  proof (intro allI impI)
    fix u assume du: "dm u = D"
    have "u \<noteq> c" using nf ARecv du flow_refl by auto
    moreover have "\<not> ep u c" using nf ARecv du ep_flow by auto
    ultimately have "u \<notin> changed_ik s s'" using ch by auto
    then show "cs s u = cs s' u" by (simp add: changed_ik_def)
  qed
  then show ?thesis using ARecv R by (simp add: eqv_def)
qed

lemma nstep_step_consistency:
  assumes I: "inbox_auth ep s" "inbox_auth ep t"
      and src: "\<forall>v. flow v (dm (actor act)) \<longrightarrow> eqv v s t" and eD: "eqv D s t"
  shows "eqv D (nstep s act) (nstep t act)"
proof (cases act)
  case (ASend a t' m b)
  show ?thesis
  proof (cases "ep a t'")
    case False then show ?thesis using ASend eD by simp
  next
    case True
    note ept = True
    have ra: "cs s a = cs t a" using src ASend flow_refl by (auto simp: eqv_def)
    have rt: "cs s t' = cs t t'" using src ASend ep_flow[OF True] by (auto simp: eqv_def)
    have rows: "(case send_k s a t' m b of
            SDone s' => (case send_k t a t' m b of SDone s2' => cs s' a = cs s2' a \<and> cs s' t' = cs s2' t' | _ => False)
          | r => send_k t a t' m b = r)" by (rule send_rows[OF ra rt])
    show ?thesis
    proof (cases "send_k s a t' m b")
      case (SDone s')
      then obtain s2' where S2: "send_k t a t' m b = SDone s2'" and ea: "cs s' a = cs s2' a" and et: "cs s' t' = cs s2' t'"
        using rows by (auto split: sres.splits)
      have ch1: "changed_ik s s' \<subseteq> {a, t'}" by (rule send_integrity[OF SDone])
      have ch2: "changed_ik t s2' \<subseteq> {a, t'}" by (rule send_integrity[OF S2])
      show ?thesis unfolding eqv_def
      proof (intro allI impI)
        fix u assume du: "dm u = D"
        show "cs (nstep s act) u = cs (nstep t act) u"
        proof (cases "u = a")
          case True then show ?thesis using ASend ept True SDone S2 ea by simp
        next
          case False
          show ?thesis
          proof (cases "u = t'")
            case True then show ?thesis using ASend ept True SDone S2 et by simp
          next
            case False2: False
            have "cs s' u = cs s u" "cs s2' u = cs t u" using ch1 ch2 False False2 by (auto simp: changed_ik_def)
            moreover have "cs s u = cs t u" using eD du by (simp add: eqv_def)
            ultimately show ?thesis using ASend ept SDone S2 by simp
          qed
        qed
      qed
    next
      case SInvalid
      then have "send_k t a t' m b = SInvalid" using rows by simp
      then show ?thesis using ASend ept SInvalid eD by simp
    next
      case SWouldBlock
      then have "send_k t a t' m b = SWouldBlock" using rows by simp
      then show ?thesis using ASend ept SWouldBlock eD by simp
    qed
  qed
next
  case (ARecv c obj fp)
  have rc: "cs s c = cs t c" using src ARecv flow_refl by (auto simp: eqv_def)
  have ib: "inbox_of s c = inbox_of t c" using rc by (simp add: inbox_of_def)
  have rf: "\<forall>f \<in> front_sender (inbox_of s c). cs s f = cs t f"
  proof
    fix f assume fs: "f \<in> front_sender (inbox_of s c)"
    then obtain m r' where il: "inbox_of s c = DMsg f m # r'" by (auto simp: front_sender_def split: list.splits dlv.splits)
    have "ep f c" using I(1) il by (cases "cs s c") (auto simp: inbox_of_def dest: inbox_authD)
    then have "flow (dm f) (dm c)" using ep_flow by blast
    then show "cs s f = cs t f" using src ARecv by (auto simp: eqv_def)
  qed
  obtain r1 s1 where R1: "recv_k s c obj fp = (r1, s1)" by (cases "recv_k s c obj fp") auto
  obtain r2 s2 where R2: "recv_k t c obj fp = (r2, s2)" by (cases "recv_k t c obj fp") auto
  have rr: "\<forall>u. u \<in> {c} \<union> front_sender (inbox_of s c) \<longrightarrow> cs s1 u = cs s2 u"
    using recv_rows[OF rc rf, of obj fp] R1 R2 by simp
  have ch1: "changed_ik s s1 \<subseteq> {c} \<union> front_sender (inbox_of s c)" by (rule recv_integrity[OF R1])
  have ch2: "changed_ik t s2 \<subseteq> {c} \<union> front_sender (inbox_of t c)" by (rule recv_integrity[OF R2])
  show ?thesis unfolding eqv_def
  proof (intro allI impI)
    fix u assume du: "dm u = D"
    show "cs (nstep s act) u = cs (nstep t act) u"
    proof (cases "u \<in> {c} \<union> front_sender (inbox_of s c)")
      case True then have "cs s1 u = cs s2 u" using rr by blast
      then show ?thesis using ARecv R1 R2 by simp
    next
      case False
      have "cs s1 u = cs s u" "cs s2 u = cs t u" using ch1 ch2 False ib by (auto simp: changed_ik_def)
      moreover have "cs s u = cs t u" using eD du by (simp add: eqv_def)
      ultimately show ?thesis using ARecv R1 R2 by simp
    qed
  qed
qed

sublocale ni: unwinding2 nstep "\<lambda>act. dm (actor act)" flow eqv "inbox_auth ep"
proof (unfold_locales)
  fix d show "flow d d" by (rule flow_refl)
next
  fix d1 d2 d3 show "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3" by (rule flow_trans)
next
  fix u s show "eqv u s s" by (simp add: eqv_def)
next
  fix u s t show "eqv u s t ==> eqv u t s" by (simp add: eqv_def)
next
  fix u s t r show "eqv u s t ==> eqv u t r ==> eqv u s r" by (simp add: eqv_def)
next
  fix s a show "inbox_auth ep s ==> inbox_auth ep (nstep s a)" by (rule nstep_inv)
next
  fix s a u show "inbox_auth ep s ==> \<not> flow (dm (actor a)) u ==> eqv u s (nstep s a)" by (rule nstep_local_respect)
next
  fix s t a u
  show "inbox_auth ep s ==> inbox_auth ep t ==> (\<forall>v. flow v (dm (actor a)) \<longrightarrow> eqv v s t) ==> eqv u s t
        ==> eqv u (nstep s a) (nstep t a)"
    by (rule nstep_step_consistency)
qed

text \<open>THE THEOREM.  Run any list of send / receive actions from two start states that agree on every domain that may flow
  to [u]: the view of [u] is the same as after running only the actions performed by domains that may flow to [u].\<close>
theorem nik_noninterference:
  assumes "inbox_auth ep s" "inbox_auth ep t" "\<forall>v. flow v u \<longrightarrow> eqv v s t"
  shows "eqv u (ni.run s as) (ni.run t (ni.purge u as))"
  using ni.noninterference[OF assms] .

text \<open>The special case that matters: the actions of domains that cannot flow to [u] do not change [u]'s view.\<close>
corollary nik_actions_that_cannot_flow_are_invisible:
  assumes "inbox_auth ep s"
  shows "eqv u (ni.run s as) (ni.run s (ni.purge u as))"
proof -
  have "\<forall>v. flow v u \<longrightarrow> eqv v s s" by (simp add: eqv_def)
  from nik_noninterference[OF assms assms this] show ?thesis .
qed

end

end

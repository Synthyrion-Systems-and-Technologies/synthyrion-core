(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: SCHEDULING-CONTEXT DONATION IN THE COMBINED NON-INTERFERENCE STATE (PROOF-NI-IRQ lane, unit 3 after IRQ and capability transfer).
   KERNEL PATH MODELLED (read from the Rust source).  DONATION OVER CALL (sc_donate_pending ipcx.rs:880-899, called at the end of a call ipcx.rs:872 and after a reply ipcx.rs:1054): a server that runs on NO
   scheduling context is given the context of the first call queued for it whose caller runs on one (sc_runs_on objects.rs:1515, sc_donate objects.rs:1534-1551: the caller's binding is removed, the server's
   binding is made, the context's holder becomes the server) and the call's reply slot records it (ReplySlot.donated, ipcx.rs:500).  RETURN (sc_return objects.rs:1564-1620, called from a reply ipcx.rs:1046-1047,
   an abort ipcx.rs:1387 and an exit ipcx.rs:2360): when the answered caller is the context's OWNER the context is taken from WHOEVER holds it (a middle server that answers its own client while the next server
   down still runs on the context cuts the chain there); otherwise it acts only while the answering server still holds the context; the context goes to the caller if the caller runs on none, else to the owner if
   the owner runs on none, else it is left unbound.
   THE STATE.  sst = the combined state of Synthyrion_NICapXK (field sc0, untouched by the new actions) plus: so (the context a task runs on), sh (the holder of a context), dn (the context a task's outstanding call has
   donated).  A scheduling context is identified by its OWNER task (so a context's domain is its owner's domain).  The observed state of a domain adds so, sh and dn of its tasks.  ACTIONS: SD server cl (the
   donation of the context of cl's queued call to server) and SR w cl (the return when w answers cl).  Both READ the rows of the combined state (the server's inbox, the caller's reply slot) and write only the
   three new fields.  No new policy input: donation travels along the call authority (auth, both ways, already in the invariant).
   INVARIANT (authority only moves along authorised edges): every task runs on a context its owner is authorised with (so t = Some s implies auth t s), every held context is held by a task authorised with its
   owner (sh s = Some h implies auth h s), every donated call names such a context (dn cl = Some s implies auth cl s), with auth = flow both ways (the call, endpoint WRITE, authority).
   WHAT IS PROVED: invariant preservation, local respect, step consistency, the unwinding instance and xsc_noninterference over every earlier action kind (send, receive, signal, wait, call, reply, collect,
   fault, restart, receive-call, exit, the six IRQ actions, capability transfer) plus SD and SR.
   POLICY ANSWER (finding).  Donation gives flow BOTH WAYS between the client and the server, but that edge ALREADY exists (the call authority: auth, from ep_flow).  It adds NO information-flow edge.  The
   contexts a call chain donates stay inside ONE authorisation clique (client, server, the servers it calls in turn, the owner): the return acts on whoever holds the context, which lies in the clique, so
   a reply writes only tasks its domain already flows to.  WHAT IT DOES NOT SHOW: the BUDGET.  The server runs on, is charged to and is throttled by the client's budget; the client's remaining budget and
   throttling therefore reveal how much the server ran for.  That is a TIMING channel from server to client; it is NOT modelled (the model has no budget or time).  It is also a channel only along an
   authorised edge, but a policy that wants no timing channel from a server to its client must not let the client donate to that server.
   DISCLOSED MODEL CHOICES.  (1) SD / SR are separate actions attributed to the server's / the answering task's domain, where the kernel runs them inside call / reply.  The model has MORE interleavings (a donation
   or return at any time its precondition holds), and the kernel's composite step is covered because the call's caller and the server are in one authorisation clique: any domain that flows into the server flows into
   the caller and any domain the server flows to is reached by the caller (not mechanised as a separate theorem).  (2) The kernel picks the FIRST donatable call; the model lets the action name any donatable caller (a superset).
   (3) A context is identified by its owner; creation, binding to a task, destruction and the owner-cleared branch of sc_return are not modelled; the contexts exist and are bound in the start state.  (4) The abort and
   exit return of a donated context (ipcx.rs:1387, 2360) is NOT modelled: Synthyrion_NIExitCK's exit does not touch the new fields.  (5) The holder field and the task's binding are not kept coherent by an invariant (the
   kernel keeps them together; the non-interference argument does not need it).  NOT COVERED: budget and time (timing channels), exit / abort returns, creation and binding of contexts, any refinement.  Model proof,
   not a refinement. *)
theory Synthyrion_NIScK
  imports SYNTHYRION_NICapXK.Synthyrion_NICapXK
begin

record sst =
  sc0 :: cxst
  so :: "nat => nat option"
  sh :: "nat => nat option"
  dn :: "nat => nat option"

datatype sact = SD nat nat | SR nat nat
datatype zact = ZC cact | ZS sact

definition rowx :: "sst => nat => xtk option" where "rowx s u = xt (sx (cs0 (sc0 s))) u"

definition dcall_in :: "sst => nat => nat => bool" where
  "dcall_in s server cl == \<exists>m u. rowx s server = Some u \<and> DCall cl m \<in> set (xi u)"

definition slot_to :: "sst => nat => nat => bool" where
  "slot_to s cl w == \<exists>u sl. rowx s cl = Some u \<and> xs u = Some sl \<and> srecv sl = w \<and> \<not> sfault sl"

definition sdon_ok :: "sst => nat => nat => bool" where
  "sdon_ok s server cl == dcall_in s server cl \<and> slot_to s cl server \<and> dn s cl = None \<and> so s server = None
                          \<and> cl \<noteq> server \<and> so s cl \<noteq> None"

definition sdon :: "sst => nat => nat => sst" where
  "sdon s server cl = (if sdon_ok s server cl
     then s(| so := (\<lambda>u. if u = cl then None else if u = server then so s cl else so s u),
              sh := (sh s)(the (so s cl) := Some server), dn := (dn s)(cl := so s cl) |)
     else s)"

(* the target of a returned context: the caller if it runs on none, else the owner if it runs on none, else nobody *)
definition rtgt :: "(nat => nat option) => nat option => nat => nat => bool => bool => nat option" where
  "rtgt so0 hold cl sid ecl esid ==
     (if (if hold = Some cl then None else so0 cl) = None \<and> ecl then Some cl
      else if (if hold = Some sid then None else so0 sid) = None \<and> esid then Some sid else None)"

definition rtso :: "(nat => nat option) => nat option => nat option => nat => nat => nat option" where
  "rtso so0 hold tg sid u == (if tg = Some u then Some sid else if hold = Some u then None else so0 u)"

definition sret :: "sst => nat => nat => sst" where
  "sret s w cl = (case dn s cl of
      None => s
    | Some sid =>
        if slot_to s cl w then
          (if sid = cl \<or> sh s sid = Some w
           then (let tg = rtgt (so s) (sh s sid) cl sid (rowx s cl \<noteq> None) (rowx s sid \<noteq> None)
                 in s(| so := rtso (so s) (sh s sid) tg sid, sh := (sh s)(sid := tg), dn := (dn s)(cl := None) |))
           else s(| dn := (dn s)(cl := None) |))
        else s)"

lemma rtgt_det:
  assumes a: "so0 cl = so1 cl" and b: "so0 sid = so1 sid"
  shows "rtgt so0 hold cl sid ecl esid = rtgt so1 hold cl sid ecl esid"
proof -
  have h1: "(if hold = Some cl then None else so0 cl) = (if hold = Some cl then None else so1 cl)" by (simp add: a)
  have h2: "(if hold = Some sid then None else so0 sid) = (if hold = Some sid then None else so1 sid)" by (simp add: b)
  show ?thesis unfolding rtgt_def by (simp only: h1 h2)
qed

abbreviation tgx :: "sst => nat => nat => nat option" where
  "tgx s cl sid == rtgt (so s) (sh s sid) cl sid (rowx s cl \<noteq> None) (rowx s sid \<noteq> None)"

lemma sdon_noop: "\<not> sdon_ok s server cl ==> sdon s server cl = s" by (simp add: sdon_def)

lemma sdon_fields:
  assumes "sdon_ok s server cl" "so s cl = Some sid"
  shows "sc0 (sdon s server cl) = sc0 s" "so (sdon s server cl) = (\<lambda>u. if u = cl then None else if u = server then Some sid else so s u)"
        "sh (sdon s server cl) = (sh s)(sid := Some server)" "dn (sdon s server cl) = (dn s)(cl := Some sid)"
proof -
  have e: "sdon s server cl = s(| so := (\<lambda>u. if u = cl then None else if u = server then so s cl else so s u), sh := (sh s)(the (so s cl) := Some server), dn := (dn s)(cl := so s cl) |)"
    using assms(1) by (simp add: sdon_def)
  show "sc0 (sdon s server cl) = sc0 s" "so (sdon s server cl) = (\<lambda>u. if u = cl then None else if u = server then Some sid else so s u)"
    "sh (sdon s server cl) = (sh s)(sid := Some server)" "dn (sdon s server cl) = (dn s)(cl := Some sid)"
    unfolding e using assms(2) by (simp_all add: fun_eq_iff)
qed

lemma sret_noop1: "dn s cl = None ==> sret s w cl = s" by (simp add: sret_def)
lemma sret_noop2: "dn s cl = Some sid ==> \<not> slot_to s cl w ==> sret s w cl = s" by (simp add: sret_def)
lemma sret_noop3: "\<not> slot_to s cl w ==> sret s w cl = s" by (cases "dn s cl") (simp_all add: sret_def)

lemma sret_pass:
  assumes "dn s cl = Some sid" "slot_to s cl w" "\<not> (sid = cl \<or> sh s sid = Some w)"
  shows "sc0 (sret s w cl) = sc0 s" "so (sret s w cl) = so s" "sh (sret s w cl) = sh s" "dn (sret s w cl) = (dn s)(cl := None)"
  using assms by (simp_all add: sret_def)

lemma sret_act:
  assumes "dn s cl = Some sid" "slot_to s cl w" "sid = cl \<or> sh s sid = Some w"
  shows "sc0 (sret s w cl) = sc0 s" "so (sret s w cl) = rtso (so s) (sh s sid) (tgx s cl sid) sid"
        "sh (sret s w cl) = (sh s)(sid := tgx s cl sid)" "dn (sret s w cl) = (dn s)(cl := None)"
  using assms by (simp_all add: sret_def Let_def)

lemma sdon_sc0 [simp]: "sc0 (sdon s server cl) = sc0 s" by (simp add: sdon_def)
lemma sret_sc0 [simp]: "sc0 (sret s w cl) = sc0 s" by (cases "dn s cl") (simp_all add: sret_def Let_def split: if_splits)

context xcap_policy
begin

lemma auth_trans: "nic.auth a b ==> nic.auth b c ==> nic.auth a c"
  unfolding nic.auth_def using nik.flow_trans by blast

lemma auth_refl: "nic.auth a a" unfolding nic.auth_def using nik.flow_refl by blast

lemma auth_flow: "nic.auth a b ==> flow (dm a) (dm b)" unfolding nic.auth_def by blast

fun sdom :: "sact => 'd" where "sdom (SD server cl) = dm server" | "sdom (SR w cl) = dm w"

fun zstep :: "sst => zact => sst" where
  "zstep s (ZC a) = s(| sc0 := cstepx (sc0 s) a |)"
| "zstep s (ZS (SD server cl)) = sdon s server cl"
| "zstep s (ZS (SR w cl)) = sret s w cl"

fun zdom :: "zact => 'd" where "zdom (ZC a) = cdom a" | "zdom (ZS a) = sdom a"

definition sinv :: "sst => bool" where
  "sinv s == cinv (sc0 s)
     \<and> (\<forall>t sid. so s t = Some sid \<longrightarrow> nic.auth t sid)
     \<and> (\<forall>sid h. sh s sid = Some h \<longrightarrow> nic.auth h sid)
     \<and> (\<forall>cl sid. dn s cl = Some sid \<longrightarrow> nic.auth cl sid)"

definition sv :: "'d => sst => sst => bool" where
  "sv D s t == \<forall>u. dm u = D \<longrightarrow> so s u = so t u \<and> sh s u = sh t u \<and> dn s u = dn t u"

definition zeqv :: "'d => sst => sst => bool" where
  "zeqv D s t == ceqv D (sc0 s) (sc0 t) \<and> sv D s t"

lemma sinvD1: "sinv s ==> cinv (sc0 s)" unfolding sinv_def by blast
lemma sinvD2: "sinv s ==> so s t = Some sid ==> nic.auth t sid" unfolding sinv_def by blast
lemma sinvD3: "sinv s ==> sh s sid = Some h ==> nic.auth h sid" unfolding sinv_def by blast
lemma sinvD4: "sinv s ==> dn s cl = Some sid ==> nic.auth cl sid" unfolding sinv_def by blast

section \<open>What the rows of the combined state say\<close>

lemma row_auth_dcall:
  assumes "cinv z" "xt (sx (cs0 z)) u = Some r" "DCall f m \<in> set (xi r)"
  shows "nic.auth f u"
proof -
  have I: "nic.cinvc (vck (sx (cs0 z)))" using xinv2D5[OF ixinvD1] assms(1) by (simp add: cinv_def)
  have c: "ct (vck (sx (cs0 z))) u = Some (ckrow r)" using assms(2) ct_vck2 by simp
  from nic.cinvcD2[OF I c] show ?thesis using assms(3) by (auto simp: nic.rauth_def ckrow_def)
qed

lemma row_auth_slot:
  assumes "cinv z" "xt (sx (cs0 z)) u = Some r" "xs r = Some sl"
  shows "nic.auth u (srecv sl)"
proof -
  have I: "nic.cinvc (vck (sx (cs0 z)))" using xinv2D5[OF ixinvD1] assms(1) by (simp add: cinv_def)
  have c: "ct (vck (sx (cs0 z))) u = Some (ckrow r)" using assms(2) ct_vck2 by simp
  from nic.cinvcD2[OF I c] show ?thesis using assms(3) by (auto simp: nic.rauth_def ckrow_def)
qed

lemma dcall_auth: "sinv s ==> dcall_in s server cl ==> nic.auth cl server"
  unfolding dcall_in_def rowx_def using row_auth_dcall[OF sinvD1] by blast

lemma slot_auth: "sinv s ==> slot_to s cl w ==> nic.auth cl w"
  unfolding slot_to_def rowx_def using row_auth_slot[OF sinvD1] by blast

lemma rowx_eq: "ceqv D (sc0 s) (sc0 t) ==> dm u = D ==> rowx s u = rowx t u"
  by (simp add: rowx_def ceqv_def ixeqv_def xeqv_def)

lemma ceqv_refl_cx: "ceqv D s s" by (simp add: ceqv_def ixeqv_def xeqv_def qv_def cv_def)

lemma zeqv_ceqv: "zeqv D s t ==> ceqv D (sc0 s) (sc0 t)" by (simp add: zeqv_def)
lemma zeqv_sv: "zeqv D s t ==> sv D s t" by (simp add: zeqv_def)

lemma zeqv_at:
  assumes "zeqv (dm u) s t"
  shows "rowx s u = rowx t u" "so s u = so t u" "sh s u = sh t u" "dn s u = dn t u"
proof -
  show "rowx s u = rowx t u" by (rule rowx_eq[OF zeqv_ceqv[OF assms] refl])
  have "sv (dm u) s t" using assms zeqv_sv by blast
  then show "so s u = so t u" "sh s u = sh t u" "dn s u = dn t u" unfolding sv_def by blast+
qed

section \<open>The invariant\<close>

lemma sdon_inv: assumes I: "sinv s" shows "sinv (sdon s server cl)"
proof (cases "sdon_ok s server cl")
  case False then show ?thesis using I by (simp add: sdon_noop)
next
  case True
  then obtain sid where sid: "so s cl = Some sid" by (auto simp: sdon_ok_def)
  have a1: "nic.auth cl server" using dcall_auth[OF I] True by (simp add: sdon_ok_def)
  have a2: "nic.auth cl sid" using sinvD2[OF I sid] .
  have a3: "nic.auth server sid" using auth_trans[OF nic.auth_sym[OF a1] a2] .
  note F = sdon_fields[OF True sid]
  show ?thesis unfolding sinv_def
  proof (intro conjI)
    show "cinv (sc0 (sdon s server cl))" using F(1) sinvD1[OF I] by simp
  next
    show "\<forall>t sid'. so (sdon s server cl) t = Some sid' \<longrightarrow> nic.auth t sid'"
      using F(2) sinvD2[OF I] a3 by (auto split: if_splits)
  next
    show "\<forall>sid' h. sh (sdon s server cl) sid' = Some h \<longrightarrow> nic.auth h sid'"
      using F(3) sinvD3[OF I] a3 by (auto split: if_splits)
  next
    show "\<forall>c sid'. dn (sdon s server cl) c = Some sid' \<longrightarrow> nic.auth c sid'"
      using F(4) sinvD4[OF I] a2 by (auto split: if_splits)
  qed
qed

lemma sret_inv: assumes I: "sinv s" shows "sinv (sret s w cl)"
proof (cases "dn s cl")
  case None then show ?thesis using I by (simp add: sret_noop1)
next
  case (Some sid)
  have a2: "nic.auth cl sid" using sinvD4[OF I Some] .
  show ?thesis
  proof (cases "slot_to s cl w")
    case False then show ?thesis using I Some by (simp add: sret_noop2)
  next
    case True
    show ?thesis
    proof (cases "sid = cl \<or> sh s sid = Some w")
      case False
      note F = sret_pass[OF Some True False]
      show ?thesis unfolding sinv_def
      proof (intro conjI)
        show "cinv (sc0 (sret s w cl))" using F(1) sinvD1[OF I] by simp
      next
        show "\<forall>t sid'. so (sret s w cl) t = Some sid' \<longrightarrow> nic.auth t sid'" using F(2) sinvD2[OF I] by simp
      next
        show "\<forall>sid' h. sh (sret s w cl) sid' = Some h \<longrightarrow> nic.auth h sid'" using F(3) sinvD3[OF I] by simp
      next
        show "\<forall>c sid'. dn (sret s w cl) c = Some sid' \<longrightarrow> nic.auth c sid'" using F(4) sinvD4[OF I] by (auto split: if_splits)
      qed
    next
      case True2: True
      note F = sret_act[OF Some True True2]
      have tga: "\<forall>t. tgx s cl sid = Some t \<longrightarrow> nic.auth t sid"
        using a2 auth_refl by (auto simp: rtgt_def split: if_splits)
      show ?thesis unfolding sinv_def
      proof (intro conjI)
        show "cinv (sc0 (sret s w cl))" using F(1) sinvD1[OF I] by simp
      next
        show "\<forall>t sid'. so (sret s w cl) t = Some sid' \<longrightarrow> nic.auth t sid'"
          using F(2) sinvD2[OF I] tga by (auto simp: rtso_def split: if_splits)
      next
        show "\<forall>sid' h. sh (sret s w cl) sid' = Some h \<longrightarrow> nic.auth h sid'" using F(3) sinvD3[OF I] tga by (auto split: if_splits)
      next
        show "\<forall>c sid'. dn (sret s w cl) c = Some sid' \<longrightarrow> nic.auth c sid'" using F(4) sinvD4[OF I] by (auto split: if_splits)
      qed
    qed
  qed
qed

lemma zinv_step: assumes I: "sinv s" shows "sinv (zstep s a)"
proof (cases a)
  case (ZC x)
  show ?thesis using I ZC cinv_step[OF sinvD1[OF I], of x] unfolding sinv_def by simp
next
  case (ZS x)
  show ?thesis using ZS sdon_inv[OF I] sret_inv[OF I] by (cases x) simp_all
qed

section \<open>Local respect\<close>

lemma sdon_lr:
  assumes I: "sinv s" and nf: "\<not> flow (dm server) D"
  shows "sv D s (sdon s server cl)"
proof (cases "sdon_ok s server cl")
  case False then show ?thesis by (simp add: sdon_noop sv_def)
next
  case True
  then obtain sid where sid: "so s cl = Some sid" by (auto simp: sdon_ok_def)
  have a1: "nic.auth cl server" using dcall_auth[OF I] True by (simp add: sdon_ok_def)
  have a2: "nic.auth cl sid" using sinvD2[OF I sid] .
  have f1: "flow (dm server) (dm cl)" using auth_flow[OF nic.auth_sym[OF a1]] .
  have f2: "flow (dm server) (dm sid)" using nik.flow_trans[OF f1 auth_flow[OF a2]] .
  have n1: "dm cl \<noteq> D" "dm sid \<noteq> D" "dm server \<noteq> D" using f1 f2 nf nik.flow_refl by auto
  note F = sdon_fields[OF True sid]
  show ?thesis unfolding sv_def
  proof (intro allI impI conjI)
    fix u assume du: "dm u = D"
    then have "u \<noteq> cl" "u \<noteq> server" "u \<noteq> sid" using n1 by auto
    show "so s u = so (sdon s server cl) u" using F(2) \<open>u \<noteq> cl\<close> \<open>u \<noteq> server\<close> by simp
    show "sh s u = sh (sdon s server cl) u" using F(3) \<open>u \<noteq> sid\<close> by simp
    show "dn s u = dn (sdon s server cl) u" using F(4) \<open>u \<noteq> cl\<close> by simp
  qed
qed

lemma sret_lr:
  assumes I: "sinv s" and nf: "\<not> flow (dm w) D"
  shows "sv D s (sret s w cl)"
proof (cases "dn s cl")
  case None then show ?thesis by (simp add: sret_noop1 sv_def)
next
  case (Some sid)
  have a2: "nic.auth cl sid" using sinvD4[OF I Some] .
  show ?thesis
  proof (cases "slot_to s cl w")
    case False then show ?thesis using Some by (simp add: sret_noop2 sv_def)
  next
    case True
    have a1: "nic.auth cl w" using slot_auth[OF I True] .
    have f1: "flow (dm w) (dm cl)" using auth_flow[OF nic.auth_sym[OF a1]] .
    have f2: "flow (dm w) (dm sid)" using nik.flow_trans[OF f1 auth_flow[OF a2]] .
    have n1: "dm cl \<noteq> D" "dm sid \<noteq> D" using f1 f2 nf by auto
    show ?thesis
    proof (cases "sid = cl \<or> sh s sid = Some w")
      case False
      note F = sret_pass[OF Some True False]
      show ?thesis unfolding sv_def using F n1 by auto
    next
      case True2: True
      note F = sret_act[OF Some True True2]
      have hh: "\<forall>h. sh s sid = Some h \<longrightarrow> dm h \<noteq> D"
      proof (intro allI impI)
        fix h assume h: "sh s sid = Some h"
        have ah: "nic.auth h sid" using sinvD3[OF I h] .
        have "flow (dm sid) (dm h)" using auth_flow[OF nic.auth_sym[OF ah]] .
        then have "flow (dm w) (dm h)" using nik.flow_trans[OF f2] by blast
        then show "dm h \<noteq> D" using nf by auto
      qed
      have tgn: "\<forall>t. tgx s cl sid = Some t \<longrightarrow> dm t \<noteq> D" using n1 by (auto simp: rtgt_def split: if_splits)
      show ?thesis unfolding sv_def
      proof (intro allI impI conjI)
        fix u assume du: "dm u = D"
        then have "u \<noteq> cl" "u \<noteq> sid" using n1 by auto
        show "so s u = so (sret s w cl) u" using F(2) du hh tgn by (auto simp: rtso_def)
        show "sh s u = sh (sret s w cl) u" using F(3) \<open>u \<noteq> sid\<close> by simp
        show "dn s u = dn (sret s w cl) u" using F(4) \<open>u \<noteq> cl\<close> by simp
      qed
    qed
  qed
qed

lemma zlr:
  assumes I: "sinv s" and nf: "\<not> flow (zdom a) D"
  shows "zeqv D s (zstep s a)"
proof (cases a)
  case (ZC x)
  have "ceqv D (sc0 s) (cstepx (sc0 s) x)" using c_local_respect[OF sinvD1[OF I]] nf ZC by simp
  then show ?thesis using ZC by (simp add: zeqv_def sv_def)
next
  case (ZS x)
  show ?thesis
  proof (cases x)
    case (SD server cl)
    have "sv D s (sdon s server cl)" using sdon_lr[OF I] nf ZS SD by simp
    then show ?thesis using ZS SD by (simp add: zeqv_def ceqv_refl_cx)
  next
    case (SR w cl)
    have "sv D s (sret s w cl)" using sret_lr[OF I] nf ZS SR by simp
    then show ?thesis using ZS SR by (simp add: zeqv_def ceqv_refl_cx)
  qed
qed

section \<open>Step consistency\<close>

lemma sdon_sc:
  assumes I: "sinv s" "sinv t" and src: "\<forall>v. flow v (dm server) \<longrightarrow> zeqv v s t" and eD: "zeqv D s t"
  shows "sv D (sdon s server cl) (sdon t server cl)"
proof -
  have z0: "zeqv (dm server) s t" using src nik.flow_refl by blast
  have rs: "rowx s server = rowx t server" using zeqv_at[OF z0] by blast
  have dc: "dcall_in s server cl = dcall_in t server cl" by (simp add: dcall_in_def rs)
  have sD: "sv D s t" using zeqv_sv[OF eD] .
  show ?thesis
  proof (cases "dcall_in s server cl")
    case False
    then have "\<not> sdon_ok s server cl" "\<not> sdon_ok t server cl" using dc by (auto simp: sdon_ok_def)
    then show ?thesis using sD by (simp add: sdon_noop)
  next
    case True
    have a1: "nic.auth cl server" by (rule dcall_auth[OF I(1) True])
    have fc: "flow (dm cl) (dm server)" using auth_flow[OF a1] .
    have zc: "zeqv (dm cl) s t" using src fc by blast
    have rc: "rowx s cl = rowx t cl" "so s cl = so t cl" "dn s cl = dn t cl" using zeqv_at[OF zc] by blast+
    have sl: "slot_to s cl server = slot_to t cl server" by (simp add: slot_to_def rc)
    have sv0: "so s server = so t server" using zeqv_at[OF z0] by blast
    have ok: "sdon_ok s server cl = sdon_ok t server cl" using dc sl rc sv0 by (simp add: sdon_ok_def)
    show ?thesis
    proof (cases "sdon_ok s server cl")
      case False then show ?thesis using ok sD by (simp add: sdon_noop)
    next
      case True2: True
      then obtain sid where sid: "so s cl = Some sid" by (auto simp: sdon_ok_def)
      have sidt: "so t cl = Some sid" using sid rc by simp
      note Fs = sdon_fields[OF True2 sid]
      note Ft = sdon_fields[OF ok[THEN iffD1, OF True2] sidt]
      show ?thesis unfolding sv_def
      proof (intro allI impI conjI)
        fix u assume du: "dm u = D"
        have e: "so s u = so t u" "sh s u = sh t u" "dn s u = dn t u" using sD du unfolding sv_def by blast+
        show "so (sdon s server cl) u = so (sdon t server cl) u" using Fs(2) Ft(2) e(1) by simp
        show "sh (sdon s server cl) u = sh (sdon t server cl) u" using Fs(3) Ft(3) e(2) by simp
        show "dn (sdon s server cl) u = dn (sdon t server cl) u" using Fs(4) Ft(4) e(3) by simp
      qed
    qed
  qed
qed

lemma sret_sc:
  assumes I: "sinv s" "sinv t" and src: "\<forall>v. flow v (dm w) \<longrightarrow> zeqv v s t" and eD: "zeqv D s t"
  shows "sv D (sret s w cl) (sret t w cl)"
proof -
  have sD: "sv D s t" using zeqv_sv[OF eD] .
  show ?thesis
  proof (cases "slot_to s cl w")
    case False
    have "\<not> slot_to t cl w"
    proof
      assume q: "slot_to t cl w"
      have "nic.auth cl w" by (rule slot_auth[OF I(2) q])
      then have "zeqv (dm cl) s t" using src auth_flow by blast
      then have "rowx s cl = rowx t cl" using zeqv_at by blast
      then show False using q False by (simp add: slot_to_def)
    qed
    then show ?thesis using False sD by (simp add: sret_noop3)
  next
    case True
    have a1: "nic.auth cl w" by (rule slot_auth[OF I(1) True])
    have zc: "zeqv (dm cl) s t" using src auth_flow[OF a1] by blast
    have rc: "rowx s cl = rowx t cl" "so s cl = so t cl" "dn s cl = dn t cl" using zeqv_at[OF zc] by blast+
    have qt: "slot_to t cl w" using True rc by (simp add: slot_to_def)
    show ?thesis
    proof (cases "dn s cl")
      case None
      then have "dn t cl = None" using rc by simp
      then show ?thesis using None sD by (simp add: sret_noop1)
    next
      case (Some sid)
      have dt: "dn t cl = Some sid" using Some rc by simp
      have a2: "nic.auth cl sid" using sinvD4[OF I(1) Some] .
      have a3: "nic.auth sid w" using auth_trans[OF nic.auth_sym[OF a2] a1] .
      have zs: "zeqv (dm sid) s t" using src auth_flow[OF a3] by blast
      have rsid: "rowx s sid = rowx t sid" "so s sid = so t sid" "sh s sid = sh t sid" using zeqv_at[OF zs] by blast+
      have tg: "tgx s cl sid = tgx t cl sid" using rtgt_det[OF rc(2) rsid(2)] rc(1) rsid(1) rsid(3) by simp
      show ?thesis
      proof (cases "sid = cl \<or> sh s sid = Some w")
        case False
        have False': "\<not> (sid = cl \<or> sh t sid = Some w)" using False rsid(3) by simp
        note Fs = sret_pass[OF Some True False]
        note Ft = sret_pass[OF dt qt False']
        show ?thesis unfolding sv_def
        proof (intro allI impI conjI)
          fix u assume du: "dm u = D"
          have e: "so s u = so t u" "sh s u = sh t u" "dn s u = dn t u" using sD du unfolding sv_def by blast+
          show "so (sret s w cl) u = so (sret t w cl) u" using Fs(2) Ft(2) e(1) by simp
          show "sh (sret s w cl) u = sh (sret t w cl) u" using Fs(3) Ft(3) e(2) by simp
          show "dn (sret s w cl) u = dn (sret t w cl) u" using Fs(4) Ft(4) e(3) by simp
        qed
      next
        case True2: True
        have True2': "sid = cl \<or> sh t sid = Some w" using True2 rsid(3) by simp
        note Fs = sret_act[OF Some True True2]
        note Ft = sret_act[OF dt qt True2']
        show ?thesis unfolding sv_def
        proof (intro allI impI conjI)
          fix u assume du: "dm u = D"
          have e: "so s u = so t u" "sh s u = sh t u" "dn s u = dn t u" using sD du unfolding sv_def by blast+
          show "so (sret s w cl) u = so (sret t w cl) u" using Fs(2) Ft(2) e(1) tg rsid(3) by (simp add: rtso_def)
          show "sh (sret s w cl) u = sh (sret t w cl) u" using Fs(3) Ft(3) e(2) tg by simp
          show "dn (sret s w cl) u = dn (sret t w cl) u" using Fs(4) Ft(4) e(3) by simp
        qed
      qed
    qed
  qed
qed

lemma zsc:
  assumes I: "sinv s" "sinv t" and src: "\<forall>v. flow v (zdom a) \<longrightarrow> zeqv v s t" and eD: "zeqv D s t"
  shows "zeqv D (zstep s a) (zstep t a)"
proof (cases a)
  case (ZC x)
  have s1: "\<forall>v. flow v (cdom x) \<longrightarrow> ceqv v (sc0 s) (sc0 t)" using src ZC zeqv_ceqv by simp
  have "ceqv D (cstepx (sc0 s) x) (cstepx (sc0 t) x)"
    by (rule c_step_consistency[OF sinvD1[OF I(1)] sinvD1[OF I(2)] s1 zeqv_ceqv[OF eD]])
  then show ?thesis using ZC eD by (simp add: zeqv_def sv_def)
next
  case (ZS x)
  show ?thesis
  proof (cases x)
    case (SD server cl)
    have s1: "\<forall>v. flow v (dm server) \<longrightarrow> zeqv v s t" using src ZS SD by simp
    have "sv D (sdon s server cl) (sdon t server cl)" by (rule sdon_sc[OF I s1 eD])
    then show ?thesis using ZS SD eD by (simp add: zeqv_def zeqv_ceqv)
  next
    case (SR w cl)
    have s1: "\<forall>v. flow v (dm w) \<longrightarrow> zeqv v s t" using src ZS SR by simp
    have "sv D (sret s w cl) (sret t w cl)" by (rule sret_sc[OF I s1 eD])
    then show ?thesis using ZS SR eD by (simp add: zeqv_def zeqv_ceqv)
  qed
qed

section \<open>The unwinding instance and the theorem\<close>

sublocale xnz: unwinding2 zstep zdom flow zeqv sinv
proof (unfold_locales)
  fix d show "flow d d" by (rule nik.flow_refl)
next
  fix d1 d2 d3 show "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3" by (rule nik.flow_trans)
next
  fix u s show "zeqv u s s" by (simp add: zeqv_def sv_def ceqv_refl_cx)
next
  fix u s t show "zeqv u s t ==> zeqv u t s" by (auto simp: zeqv_def sv_def ceqv_def ixeqv_def xeqv_def qv_def cv_def)
next
  fix u s t r show "zeqv u s t ==> zeqv u t r ==> zeqv u s r" by (auto simp: zeqv_def sv_def ceqv_def ixeqv_def xeqv_def qv_def cv_def)
next
  fix s a show "sinv s ==> sinv (zstep s a)" by (rule zinv_step)
next
  fix s a u show "sinv s ==> \<not> flow (zdom a) u ==> zeqv u s (zstep s a)" by (rule zlr)
next
  fix s t a u
  show "sinv s ==> sinv t ==> (\<forall>v. flow v (zdom a) \<longrightarrow> zeqv v s t) ==> zeqv u s t ==> zeqv u (zstep s a) (zstep t a)"
    by (rule zsc)
qed

text \<open>THE THEOREM.  Run any list of actions (every kind of Synthyrion_NICapXK, and the donation of a scheduling context over a call and its return on the reply) from two states that agree on every domain that may
  flow to [u]: [u]'s task rows, notification objects, lines, capability slots, and the contexts its tasks run on, the contexts it owns hold, and its calls have donated are the same as after running only the
  actions of domains that may flow to [u].  MODEL LEVEL, not a refinement; no budget or time.\<close>
theorem xsc_noninterference:
  assumes "sinv s" "sinv t" "\<forall>v. flow v u \<longrightarrow> zeqv v s t"
  shows "zeqv u (xnz.run s as) (xnz.run t (xnz.purge u as))"
  using xnz.noninterference[OF assms] .

(* donation moves the context: after a donation the client no longer runs on it and the server does *)
theorem donation_moves_the_context:
  assumes "sdon_ok s server cl" "so s cl = Some sid"
  shows "so (sdon s server cl) cl = None \<and> so (sdon s server cl) server = Some sid \<and> sh (sdon s server cl) sid = Some server
         \<and> dn (sdon s server cl) cl = Some sid"
proof -
  have ne: "cl \<noteq> server" using assms(1) by (simp add: sdon_ok_def)
  note F = sdon_fields[OF assms]
  show ?thesis using F ne by simp
qed

(* a donation needs a server that runs on no context: a server that already has one keeps it *)
theorem donation_needs_a_free_server: "so s server \<noteq> None ==> sdon s server cl = s"
  by (rule sdon_noop) (simp add: sdon_ok_def)

(* the answered client runs on a context again unless neither it nor the owner can take it *)
theorem return_gives_the_context_back:
  assumes "dn s cl = Some sid" "slot_to s cl w" "sid = cl \<or> sh s sid = Some w" "so s cl = None" "rowx s cl \<noteq> None" "sh s sid \<noteq> Some cl"
  shows "so (sret s w cl) cl = Some sid \<and> dn (sret s w cl) cl = None"
proof -
  note F = sret_act[OF assms(1-3)]
  have "tgx s cl sid = Some cl" using assms(4-6) by (simp add: rtgt_def)
  then show ?thesis using F by (simp add: rtso_def)
qed

end

end

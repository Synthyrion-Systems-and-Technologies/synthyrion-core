(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: CAPABILITY TRANSFER AND GRANT IN THE COMBINED NON-INTERFERENCE STATE (PROOF-NI-IRQ lane, next unit after IRQ; coordinator order, XFER-REVOKE-REACH-1).
   Synthyrion_NIIrqK proved non-interference of send, receive, signal, wait, call, reply, collect, fault, restart, receive-call, exit and the six IRQ actions; those models have NO capability slots, so the
   authority relations (ep, sig, wt, rs, ibd) were static inputs.  This theory adds what changes the receiver's CSPACE: a message that CARRIES capabilities.
   THE KERNEL PATH MODELLED (read from the Rust source, not from seL4 text):
   * SEND time (check_xfer ipcx.rs:688-709; the same check serves send, call and reply; call_to ipcx.rs:832-851; rule stated ipcx.rs:126): carrying ANY capability needs the GRANT right on the endpoint capability the
     sender used (Denied otherwise), at most MAX_XFER_CAPS = 3 (ipcx.rs:131, Invalid beyond), and each carried capability must verify.  The sender names each capability by a pointer in ITS OWN CSpace; the kernel
     resolves it AT SEND TIME and keeps only the node id and the rights (cspace.rs:1135-1139, XferCap ipcx.rs:184).  A refused send changes nothing.
   * RECEIVE time (install_xfer cspace.rs:1149-1186): capability i goes to slot first+i of the receive CNode the receiver names.  The copy is a CHILD of the sender's node (derivation tree) with the rights the sender
     held at send time (no attenuation).  It is NOT delivered when the slot is occupied (nothing is overwritten), is out of range, the sender's node has since been deleted or revoked, or the receive CNode is unusable;
     the message itself is unaffected.  The SENDER KEEPS ITS CAPABILITY: the transfer is a COPY, not a move.
   THE STATE.  cxst = the combined state of Synthyrion_NIIrqK (field cs0, untouched by the new actions) plus, per task, its capability slots (ck: slot -> capability: node id, object, rights), its queue of pending
   transfers (cp: a list of messages, each a list of at most 3 entries (sender, sender slot, node id, object, rights)) and its node-id counter (cn).  The observed state of a domain adds all three for its tasks.
   ACTIONS: TSend a t ps (send / call: the sender's slots ps are resolved, the entries queued at t), TRecv t first (the oldest pending transfer is installed at first, first+1, ...), TDel a p (delete one's own slot).
   POLICY.  gr a t = a holds an endpoint capability to t with WRITE and GRANT (gr a t implies ep a t, so the existing two-way edge ep_flow stays); capok u o = the policy authorises task u to hold a capability on
   object o, an UPPER BOUND on the authority of u; od o = the domain of object o; cap_flow: holding a capability on o gives flow both ways between u and od o; grant_auth: a GRANT endpoint from a to t is
   allowed only if t is authorised for EVERYTHING a is authorised for (the kernel lets the sender choose any capability it holds, so the policy can only bound the endpoint by the sender's whole authority).
   INVARIANT: every capability in a slot of u is on an object capok u authorises (slot_ok), and every queued entry from f to t has gr f t and capok f (its object) (ent_ok).  AUTHORITY ONLY MOVES ALONG AUTHORISED
   EDGES: an install can only create capabilities the receiver is authorised for; transfer_creates_no_new_flow: every installed capability lies on an object whose domain the receiver already flows to and from.
   WHAT IS PROVED: invariant preservation by every action, local respect, step consistency, the unwinding instance and xcap_noninterference over every earlier action kind plus TSend, TRecv, TDel; and the
   functional facts the plants break: tsend_keeps_the_sender_capability (copy, not move), trecv_never_overwrites,.
   POLICY ANSWER (finding).  A GRANT endpoint gives flow both ways between the two tasks, but that edge ALREADY exists: ep_flow (send reads the target's inbox room; a receive's install reads the sender's slot
   and the send queues at the receiver).  GRANT adds NO information-flow edge between the two domains.  What it adds is AUTHORITY: it is a one-way authority edge sender -> receiver, and under this
   policy it needs grant_auth (the receiver authorised for all the sender may hold) plus the edges receiver <-> od o of cap_flow for every object the sender may carry.  Authority reaches only what capok authorises.
   DISCLOSED MODEL CHOICES.  (1) The kernel keeps the carried list INSIDE the queued message (Rich::Msg / Rich::Call xfer); here it sits in a parallel per-task queue next to the inbox (the word message
   path is Synthyrion_InboxK untouched), capacity TQ = 64 as the inbox, so a capability-carrying send is not refused here when the word inbox is full.  (2) The reply direction (reply_xfer) and the epoch check are
   not modelled; the receive CNode validity check is taken as satisfied (its failing branch only drops the capabilities).  (3) Node ids: the kernel's allocator is global and ids are never user-visible; here each
   task allocates its own ids (kid = (task, counter)) so a global counter is not a channel; ids are only compared for the live-source check.  (4) Exit does not clear slots or queues (the CNode outlives the task).
   (5) REVOKE of a transferred copy is NOT modelled (the copy is a derivation child, so the sender's revoke changes the receiver's CSpace: the sender->receiver edge is already in ep_flow; XFER-REVOKE-REACH-1);
   the revoke itself is Synthyrion_CSpaceK, a different model.  NOT COVERED: reply-direction transfer, revoke reach, scheduling-context donation, timing channels, any refinement.  Model proof, not a refinement. *)
theory Synthyrion_NICapXK
  imports SYNTHYRION_NIIrqK.Synthyrion_NIIrqK
begin

record kcap =
  kid :: "nat * nat"
  kobj :: nat
  krt :: "nat set"

record tent =
  tfrom :: nat
  tslot :: nat
  tnid :: "nat * nat"
  tobj :: nat
  trt :: "nat set"

record cxst =
  cs0 :: ixst
  ck :: "nat => nat => kcap option"
  cp :: "nat => tent list list"
  cn :: "nat => nat"

datatype tact = TSend nat nat "nat list" | TRecv nat nat | TDel nat nat
datatype cact = CI iact | CT tact

definition MAXXFER :: nat where "MAXXFER = 3"
definition TQ :: nat where "TQ = 64"

section \<open>Resolving at send time, installing at receive time\<close>

fun mkents :: "(nat => kcap option) => nat => nat list => tent list option" where
  "mkents sl a [] = Some []"
| "mkents sl a (p # ps) = (case sl p of
      None => None
    | Some c => (case mkents sl a ps of
                   None => None
                 | Some es => Some ((| tfrom = a, tslot = p, tnid = kid c, tobj = kobj c, trt = krt c |) # es)))"

lemma mkents_props:
  "mkents sl a ps = Some es ==> \<forall>e \<in> set es. tfrom e = a \<and> (\<exists>p c. sl p = Some c \<and> tslot e = p \<and> tnid e = kid c \<and> tobj e = kobj c \<and> trt e = krt c)"
proof (induction ps arbitrary: es)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  from Cons.prems obtain c where c: "sl p = Some c" by (cases "sl p") auto
  from Cons.prems c obtain es' where es': "mkents sl a ps = Some es'" by (cases "mkents sl a ps") auto
  with Cons.prems c have es: "es = (| tfrom = a, tslot = p, tnid = kid c, tobj = kobj c, trt = krt c |) # es'" by simp
  show ?case using es Cons.IH[OF es'] c by auto
qed

fun inst :: "(nat => nat => kcap option) => nat => nat => tent list => (nat => kcap option) => nat => (nat => kcap option) * nat" where
  "inst K t i [] sl c = (sl, c)"
| "inst K t i (e # es) sl c =
     (if sl i = None \<and> (\<exists>kc. (K(t := sl)) (tfrom e) (tslot e) = Some kc \<and> kid kc = tnid e)
      then inst K t (Suc i) es (sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))) (Suc c)
      else inst K t (Suc i) es sl c)"

lemma inst_det:
  assumes "\<forall>e \<in> set es. K1 (tfrom e) = K2 (tfrom e)"
  shows "inst K1 t i es sl c = inst K2 t i es sl c"
  using assms
proof (induction es arbitrary: i sl c)
  case Nil then show ?case by simp
next
  case (Cons e es)
  have h: "K1 (tfrom e) = K2 (tfrom e)" using Cons.prems by simp
  have c: "(K1(t := sl)) (tfrom e) (tslot e) = (K2(t := sl)) (tfrom e) (tslot e)" using h by (cases "tfrom e = t") simp_all
  have hs: "\<forall>e \<in> set es. K1 (tfrom e) = K2 (tfrom e)" using Cons.prems by simp
  have IH': "\<And>i sl c. inst K1 t i es sl c = inst K2 t i es sl c" using Cons.IH[OF hs] by blast
  have cond: "(sl i = None \<and> (\<exists>kc. (K1(t := sl)) (tfrom e) (tslot e) = Some kc \<and> kid kc = tnid e))
            = (sl i = None \<and> (\<exists>kc. (K2(t := sl)) (tfrom e) (tslot e) = Some kc \<and> kid kc = tnid e))" by (simp only: c)
  show ?case by (simp only: inst.simps cond IH')
qed

lemma inst_keeps_occupied: "sl q = Some x ==> fst (inst K t i es sl c) q = Some x"
proof (induction es arbitrary: i sl c)
  case Nil then show ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases "sl i = None \<and> (\<exists>kc. (K(t := sl)) (tfrom e) (tslot e) = Some kc \<and> kid kc = tnid e)")
    case True
    then have "q \<noteq> i" using Cons.prems by auto
    have s2: "(sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))) q = Some x" using \<open>q \<noteq> i\<close> Cons.prems by simp
    have r: "fst (inst K t (Suc i) es (sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))) (Suc c)) q = Some x"
      by (rule Cons.IH[where i="Suc i" and sl="sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))" and c="Suc c", OF s2])
    have eq: "inst K t i (e # es) sl c = inst K t (Suc i) es (sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))) (Suc c)"
      by (simp only: inst.simps if_P[OF True])
    show ?thesis unfolding eq by (rule r)
  next
    case False
    have eq: "inst K t i (e # es) sl c = inst K t (Suc i) es sl c" by (simp only: inst.simps if_not_P[OF False])
    show ?thesis unfolding eq by (rule Cons.IH[where i="Suc i" and sl=sl and c=c, OF Cons.prems])
  qed
qed

section \<open>The policy\<close>

locale xcap_policy = xirq_policy dm nd flow ep sig wt rs ld cd ibd
  for dm :: "nat => 'd" and nd :: "nat => 'd" and flow :: "'d => 'd => bool"
  and ep :: "nat => nat => bool" and sig :: "nat => nat => bool" and wt :: "nat => nat => bool" and rs :: "nat => nat => bool"
  and ld :: "nat => 'd" and cd :: 'd and ibd :: "nat => nat => bool" +
  fixes gr :: "nat => nat => bool" and capok :: "nat => nat => bool" and od :: "nat => 'd"
  assumes gr_ep: "gr a t ==> ep a t"
    and cap_flow: "capok u ob ==> flow (dm u) (od ob) \<and> flow (od ob) (dm u)"
    and grant_auth: "gr a t ==> capok a ob ==> capok t ob"
begin

lemma gr_flow: "gr a t ==> flow (dm a) (dm t) \<and> flow (dm t) (dm a)" by (rule nik.ep_flow[OF gr_ep])

fun tstep :: "cxst => tact => cxst" where
  "tstep s (TSend a t ps) =
     (case mkents (ck s a) a ps of
        None => s
      | Some es => if gr a t \<and> ps \<noteq> [] \<and> length ps \<le> MAXXFER \<and> length (cp s t) < TQ
                   then s(| cp := (cp s)(t := cp s t @ [es]) |) else s)"
| "tstep s (TRecv t first) =
     (case cp s t of
        [] => s
      | es # rest => s(| ck := (ck s)(t := fst (inst (ck s) t first es (ck s t) (cn s t))),
                         cp := (cp s)(t := rest),
                         cn := (cn s)(t := snd (inst (ck s) t first es (ck s t) (cn s t))) |))"
| "tstep s (TDel a p) = s(| ck := (ck s)(a := (ck s a)(p := None)) |)"

fun tdom :: "tact => 'd" where
  "tdom (TSend a t ps) = dm a" | "tdom (TRecv t f) = dm t" | "tdom (TDel a p) = dm a"

fun cstepx :: "cxst => cact => cxst" where
  "cstepx s (CI a) = s(| cs0 := istepx (cs0 s) a |)"
| "cstepx s (CT a) = tstep s a"

fun cdom :: "cact => 'd" where
  "cdom (CI a) = idom a" | "cdom (CT a) = tdom a"

definition tinv :: "cxst => bool" where
  "tinv s == (\<forall>u p c. ck s u p = Some c \<longrightarrow> capok u (kobj c))
     \<and> (\<forall>t es e. es \<in> set (cp s t) \<longrightarrow> e \<in> set es \<longrightarrow> gr (tfrom e) t \<and> capok (tfrom e) (tobj e))"

definition cinv :: "cxst => bool" where "cinv s == ixinv (cs0 s) \<and> tinv s"

definition cv :: "'d => cxst => cxst => bool" where
  "cv D s t == \<forall>u. dm u = D \<longrightarrow> ck s u = ck t u \<and> cp s u = cp t u \<and> cn s u = cn t u"

definition ceqv :: "'d => cxst => cxst => bool" where
  "ceqv D s t == ixeqv D (cs0 s) (cs0 t) \<and> cv D s t"

lemma tinvD1: "tinv s ==> ck s u p = Some c ==> capok u (kobj c)" unfolding tinv_def by blast
lemma tinvD2: "tinv s ==> es \<in> set (cp s t) ==> e \<in> set es ==> gr (tfrom e) t \<and> capok (tfrom e) (tobj e)" unfolding tinv_def by blast

section \<open>The invariant\<close>

lemma inst_ok:
  "(\<forall>q c'. sl q = Some c' \<longrightarrow> capok t (kobj c')) ==> (\<forall>e \<in> set es. capok t (tobj e))
   ==> \<forall>q c'. fst (inst K t i es sl c) q = Some c' \<longrightarrow> capok t (kobj c')"
proof (induction es arbitrary: i sl c)
  case Nil then show ?case by simp
next
  case (Cons e es)
  have hes: "\<forall>e \<in> set es. capok t (tobj e)" using Cons.prems(2) by simp
  show ?case
  proof (cases "sl i = None \<and> (\<exists>kc. (K(t := sl)) (tfrom e) (tslot e) = Some kc \<and> kid kc = tnid e)")
    case True
    have ok: "\<forall>q c'. (sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))) q = Some c' \<longrightarrow> capok t (kobj c')"
      using Cons.prems by auto
    have r: "\<forall>q c'. fst (inst K t (Suc i) es (sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))) (Suc c)) q = Some c' \<longrightarrow> capok t (kobj c')"
      by (rule Cons.IH[where i="Suc i" and sl="sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))" and c="Suc c", OF ok hes])
    have eq: "inst K t i (e # es) sl c = inst K t (Suc i) es (sl(i := Some (| kid = (t, c), kobj = tobj e, krt = trt e |))) (Suc c)"
      by (simp only: inst.simps if_P[OF True])
    show ?thesis unfolding eq by (rule r)
  next
    case False
    have eq: "inst K t i (e # es) sl c = inst K t (Suc i) es sl c" by (simp only: inst.simps if_not_P[OF False])
    show ?thesis unfolding eq by (rule Cons.IH[where i="Suc i" and sl=sl and c=c, OF Cons.prems(1) hes])
  qed
qed

lemma tsend_id:
  assumes "\<not> (gr a t \<and> ps \<noteq> [] \<and> length ps \<le> MAXXFER \<and> length (cp s t) < TQ)"
  shows "tstep s (TSend a t ps) = s"
proof (cases "mkents (ck s a) a ps")
  case None then show ?thesis by simp
next
  case (Some es)
  have "tstep s (TSend a t ps) = (if gr a t \<and> ps \<noteq> [] \<and> length ps \<le> MAXXFER \<and> length (cp s t) < TQ then s(| cp := (cp s)(t := cp s t @ [es]) |) else s)"
    using Some by simp
  then show ?thesis by (simp only: if_not_P[OF assms])
qed

lemma tstep_cs0 [simp]: "cs0 (tstep s a) = cs0 s"
  by (cases a) (auto split: option.splits list.splits if_splits)

lemma tstep_inv: assumes "tinv s" shows "tinv (tstep s a)"
proof (cases a)
  case (TSend x t ps)
  show ?thesis
  proof (cases "mkents (ck s x) x ps")
    case None then show ?thesis using assms TSend by simp
  next
    case (Some es)
    show ?thesis
    proof (cases "gr x t \<and> ps \<noteq> [] \<and> length ps \<le> MAXXFER \<and> length (cp s t) < TQ")
      case False
      have e0: "tstep s a = (if gr x t \<and> ps \<noteq> [] \<and> length ps \<le> MAXXFER \<and> length (cp s t) < TQ then s(| cp := (cp s)(t := cp s t @ [es]) |) else s)"
        using TSend Some by simp
      have "tstep s a = s" by (simp only: e0 if_not_P[OF False])
      then show ?thesis using assms by simp
    next
      case True
      have P: "\<forall>e \<in> set es. tfrom e = x \<and> (\<exists>p c. ck s x p = Some c \<and> tobj e = kobj c)" using mkents_props[OF Some] by blast
      have eo: "\<forall>e \<in> set es. gr (tfrom e) t \<and> capok (tfrom e) (tobj e)"
      proof
        fix e assume e: "e \<in> set es"
        from P e obtain p c where "tfrom e = x" "ck s x p = Some c" "tobj e = kobj c" by blast
        then show "gr (tfrom e) t \<and> capok (tfrom e) (tobj e)" using True tinvD1[OF assms] by auto
      qed
      have e: "tstep s a = s(| cp := (cp s)(t := cp s t @ [es]) |)" using TSend Some True by simp
      show ?thesis unfolding e tinv_def
      proof (rule conjI; intro allI impI)
        fix u q c assume "ck (s(| cp := (cp s)(t := cp s t @ [es]) |)) u q = Some c"
        then show "capok u (kobj c)" using tinvD1[OF assms] by simp
      next
        fix u es2 e2 assume H: "es2 \<in> set (cp (s(| cp := (cp s)(t := cp s t @ [es]) |)) u)" "e2 \<in> set es2"
        show "gr (tfrom e2) u \<and> capok (tfrom e2) (tobj e2)"
        proof (cases "u = t")
          case True
          then have "es2 \<in> set (cp s t) \<or> es2 = es" using H by auto
          then show ?thesis
          proof
            assume "es2 \<in> set (cp s t)" then show ?thesis using tinvD2[OF assms _ H(2)] True by blast
          next
            assume "es2 = es" then show ?thesis using eo H(2) True by blast
          qed
        next
          case False then show ?thesis using H tinvD2[OF assms] by simp
        qed
      qed
    qed
  qed
next
  case (TRecv t first)
  show ?thesis
  proof (cases "cp s t")
    case Nil then show ?thesis using assms TRecv by simp
  next
    case (Cons es rest)
    have eo: "\<forall>e \<in> set es. capok t (tobj e)"
    proof
      fix e assume e: "e \<in> set es"
      have "es \<in> set (cp s t)" using Cons by simp
      from tinvD2[OF assms this e] show "capok t (tobj e)" using grant_auth by blast
    qed
    have so: "\<forall>q c'. ck s t q = Some c' \<longrightarrow> capok t (kobj c')" using tinvD1[OF assms] by blast
    have ni: "\<forall>q c'. fst (inst (ck s) t first es (ck s t) (cn s t)) q = Some c' \<longrightarrow> capok t (kobj c')"
      using inst_ok[OF so eo] by blast
    show ?thesis unfolding tinv_def
    proof (rule conjI; intro allI impI)
      fix u q c' assume H: "ck (tstep s a) u q = Some c'"
      show "capok u (kobj c')"
      proof (cases "u = t")
        case True then show ?thesis using H TRecv Cons ni by auto
        next
        case False then show ?thesis using H TRecv Cons tinvD1[OF assms] by auto
      qed
    next
      fix u es2 e assume H: "es2 \<in> set (cp (tstep s a) u)" "e \<in> set es2"
      show "gr (tfrom e) u \<and> capok (tfrom e) (tobj e)"
      proof (cases "u = t")
        case True
        then have "es2 \<in> set rest" using H TRecv Cons by simp
        then have "es2 \<in> set (cp s t)" using Cons by simp
        then show ?thesis using tinvD2[OF assms _ H(2)] True by blast
      next
        case False then show ?thesis using H TRecv Cons tinvD2[OF assms] by auto
      qed
    qed
  qed
next
  case (TDel x p)
  show ?thesis using assms TDel unfolding tinv_def by (auto split: if_splits)
qed

section \<open>Local respect\<close>

lemma tstep_lr:
  assumes nf: "\<not> flow (tdom a) D"
  shows "cv D s (tstep s a)"
proof (cases a)
  case (TSend x t ps)
  show ?thesis
  proof (cases "mkents (ck s x) x ps")
    case None then show ?thesis using TSend by (simp add: cv_def)
  next
    case (Some es)
    show ?thesis
    proof (cases "gr x t \<and> ps \<noteq> [] \<and> length ps \<le> MAXXFER \<and> length (cp s t) < TQ")
      case False then show ?thesis using tsend_id[OF False] TSend by (simp add: cv_def)
    next
      case True
      then have "dm t \<noteq> D" using nf TSend gr_flow by auto
      then show ?thesis using TSend Some True by (auto simp: cv_def)
    qed
  qed
next
  case (TRecv t first)
  have "dm t \<noteq> D" using nf TRecv nik.flow_refl by auto
  then show ?thesis using TRecv by (cases "cp s t") (auto simp: cv_def)
next
  case (TDel x p)
  have "dm x \<noteq> D" using nf TDel nik.flow_refl by auto
  then show ?thesis using TDel by (auto simp: cv_def)
qed

section \<open>Step consistency\<close>

lemma ceqv_cs0: "ceqv D s t ==> ixeqv D (cs0 s) (cs0 t)" by (simp add: ceqv_def)
lemma ceqv_cv: "ceqv D s t ==> cv D s t" by (simp add: ceqv_def)

lemma tstep_sc:
  assumes I: "tinv s" "tinv t" and src: "\<forall>v. flow v (tdom a) \<longrightarrow> cv v s t" and eD: "cv D s t"
  shows "cv D (tstep s a) (tstep t a)"
proof (cases a)
  case (TSend x t0 ps)
  have sx: "cv (dm x) s t" using src TSend nik.flow_refl by simp
  then have ck: "ck s x = ck t x" unfolding cv_def by blast
  show ?thesis
  proof (cases "mkents (ck s x) x ps")
    case None then show ?thesis using TSend ck eD by simp
  next
    case (Some es)
    show ?thesis
    proof (cases "gr x t0")
      case False then show ?thesis using TSend Some ck eD by simp
    next
      case True
      then have "flow (dm t0) (dm x)" using gr_flow by blast
      then have "cv (dm t0) s t" using src TSend by simp
      then have cpe: "cp s t0 = cp t t0" unfolding cv_def by blast
      show ?thesis using TSend Some True ck cpe eD by (auto simp: cv_def)
    qed
  qed
next
  case (TRecv t0 first)
  have st: "cv (dm t0) s t" using src TRecv nik.flow_refl by simp
  then have r: "ck s t0 = ck t t0" "cp s t0 = cp t t0" "cn s t0 = cn t t0" unfolding cv_def by blast+
  show ?thesis
  proof (cases "cp s t0")
    case Nil then show ?thesis using TRecv r eD by simp
  next
    case (Cons es rest)
    have cpt: "cp t t0 = es # rest" using r(2) Cons by simp
    have rows: "\<forall>e \<in> set es. ck s (tfrom e) = ck t (tfrom e)"
    proof
      fix e assume e: "e \<in> set es"
      have "es \<in> set (cp s t0)" using Cons by simp
      from tinvD2[OF I(1) this e] have "gr (tfrom e) t0" by blast
      then have "flow (dm (tfrom e)) (dm t0)" using gr_flow by blast
      then have "cv (dm (tfrom e)) s t" using src TRecv by simp
      then show "ck s (tfrom e) = ck t (tfrom e)" unfolding cv_def by blast
    qed
    have ie: "inst (ck s) t0 first es (ck s t0) (cn s t0) = inst (ck t) t0 first es (ck t t0) (cn t t0)"
      using inst_det[OF rows] r by simp
    show ?thesis using TRecv Cons cpt ie r eD by (auto simp: cv_def)
  qed
next
  case (TDel x p)
  have sx: "cv (dm x) s t" using src TDel nik.flow_refl by simp
  then have "ck s x = ck t x" unfolding cv_def by blast
  then show ?thesis using TDel eD by (auto simp: cv_def)
qed

section \<open>The combined actions\<close>

lemma cinv_step: assumes "cinv s" shows "cinv (cstepx s a)"
proof (cases a)
  case (CI x)
  have "ixinv (istepx (cs0 s) x)" using assms ixinv_step by (simp add: cinv_def)
  then show ?thesis using assms CI by (simp add: cinv_def tinv_def)
next
  case (CT x)
  have "tinv (tstep s x)" using assms tstep_inv by (simp add: cinv_def)
  then show ?thesis using assms CT by (simp add: cinv_def)
qed

lemma c_local_respect:
  assumes I: "cinv s" and nf: "\<not> flow (cdom a) D"
  shows "ceqv D s (cstepx s a)"
proof (cases a)
  case (CI x)
  have "ixeqv D (cs0 s) (istepx (cs0 s) x)" using ix_local_respect[of "cs0 s" x D] I nf CI by (simp add: cinv_def)
  then show ?thesis using CI by (simp add: ceqv_def cv_def)
next
  case (CT x)
  have "cv D s (tstep s x)" using tstep_lr[of x D s] nf CT by simp
  then show ?thesis using CT by (simp add: ceqv_def ixeqv_def xeqv_def qv_def)
qed

lemma c_step_consistency:
  assumes I: "cinv s" "cinv t" and src: "\<forall>v. flow v (cdom a) \<longrightarrow> ceqv v s t" and eD: "ceqv D s t"
  shows "ceqv D (cstepx s a) (cstepx t a)"
proof (cases a)
  case (CI x)
  have s1: "\<forall>v. flow v (idom x) \<longrightarrow> ixeqv v (cs0 s) (cs0 t)" using src CI ceqv_cs0 by simp
  have "ixeqv D (istepx (cs0 s) x) (istepx (cs0 t) x)"
    by (rule ix_step_consistency[OF _ _ s1 ceqv_cs0[OF eD]]) (use I in \<open>simp_all add: cinv_def\<close>)
  then show ?thesis using CI eD by (simp add: ceqv_def cv_def)
next
  case (CT x)
  have s1: "\<forall>v. flow v (tdom x) \<longrightarrow> cv v s t" using src CT ceqv_cv by simp
  have "cv D (tstep s x) (tstep t x)" by (rule tstep_sc[OF _ _ s1 ceqv_cv[OF eD]]) (use I in \<open>simp_all add: cinv_def\<close>)
  then show ?thesis using CT eD by (simp add: ceqv_def)
qed

section \<open>The unwinding instance and the theorem\<close>

sublocale xnp: unwinding2 cstepx cdom flow ceqv cinv
proof (unfold_locales)
  fix d show "flow d d" by (rule nik.flow_refl)
next
  fix d1 d2 d3 show "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3" by (rule nik.flow_trans)
next
  fix u s show "ceqv u s s" by (simp add: ceqv_def ixeqv_def xeqv_def qv_def cv_def)
next
  fix u s t show "ceqv u s t ==> ceqv u t s" by (auto simp: ceqv_def ixeqv_def xeqv_def qv_def cv_def)
next
  fix u s t r show "ceqv u s t ==> ceqv u t r ==> ceqv u s r" by (auto simp: ceqv_def ixeqv_def xeqv_def qv_def cv_def)
next
  fix s a show "cinv s ==> cinv (cstepx s a)" by (rule cinv_step)
next
  fix s a u show "cinv s ==> \<not> flow (cdom a) u ==> ceqv u s (cstepx s a)" by (rule c_local_respect)
next
  fix s t a u
  show "cinv s ==> cinv t ==> (\<forall>v. flow v (cdom a) \<longrightarrow> ceqv v s t) ==> ceqv u s t ==> ceqv u (cstepx s a) (cstepx t a)"
    by (rule c_step_consistency)
qed

text \<open>THE THEOREM.  Run any list of actions (every kind of Synthyrion_NIIrqK, and capability-carrying send, receive-and-install, delete of one's own slot) from two states that agree on every domain that may
  flow to [u]: [u]'s task rows, notification objects, lines, and its tasks' capability slots, pending transfers and id counters are the same as after running only the actions of domains that may flow
  to [u].  MODEL LEVEL, not a refinement.\<close>
theorem xcap_noninterference:
  assumes "cinv s" "cinv t" "\<forall>v. flow v u \<longrightarrow> ceqv v s t"
  shows "ceqv u (xnp.run s as) (xnp.run t (xnp.purge u as))"
  using xnp.noninterference[OF assms] .

section \<open>What the transfer does and does not do\<close>

(* the transfer is a COPY: the sender keeps every capability it holds *)
theorem tsend_keeps_the_sender_capability: "ck (tstep s (TSend a t ps)) = ck s"
  by (cases "mkents (ck s a) a ps") simp_all

(* nothing is overwritten: an occupied slot of the receiver is the same afterwards *)
theorem trecv_never_overwrites:
  assumes "ck s t q = Some x" shows "ck (tstep s (TRecv t first)) t q = Some x"
  using assms inst_keeps_occupied by (cases "cp s t") auto

(* a transfer needs the GRANT right: without it the send changes nothing *)
theorem tsend_needs_grant: "\<not> gr a t ==> tstep s (TSend a t ps) = s"
  by (cases "mkents (ck s a) a ps") simp_all

(* a receive installs only capabilities on objects the receiver is authorised for, and its slots stay authorised *)
theorem transfer_stays_inside_the_authorised_edges: "tinv s ==> tinv (tstep s (TRecv t first))" by (rule tstep_inv)

(* every installed capability lies on an object whose domain the receiver already flows to and from: authority creates no new flow *)
theorem transfer_creates_no_new_flow:
  assumes "tinv s" "ck (tstep s (TRecv t first)) t q = Some c"
  shows "flow (dm t) (od (kobj c)) \<and> flow (od (kobj c)) (dm t)"
proof -
  have "tinv (tstep s (TRecv t first))" by (rule tstep_inv[OF assms(1)])
  then have "capok t (kobj c)" using tinvD1 assms(2) by blast
  then show ?thesis using cap_flow by blast
qed

end

end

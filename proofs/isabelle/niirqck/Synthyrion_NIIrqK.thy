(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: IRQ IN THE COMBINED NON-INTERFERENCE STATE (PROOF-NI-IRQ, owner rulings NTFN-BIND-BOTHWAYS-1 and IRQ-NI-SCOPE-1).  Synthyrion_NIExitCK proved non-interference of the combined
   system (send, receive, signal, wait, call, reply, collect, fault, restart, receive-call and the EXIT of a task, no setup assumption).  This theory brings the IRQ handler lifecycle of Synthyrion_IrqK
   (irqctl.rs: irq_issue :139, irq_set :173, irq_ack :189, irq_clear :202, irq_revoke :219, irq_fired_handler :279-292; cspace.rs:1196) INTO that state: a fourth component with its own view of the
   one state and its own write-back, in the manner of the other three.
   THE STATE.  ixst = the combined state of Synthyrion_ComposeCK (field sx) plus the IRQ fields of Synthyrion_IrqK: the line table (qe), the bindings (qb), the mask (qm), the generation counter (qg), the
   coalesced count (qc) and the legacy set (ql).  The notification objects the IRQ component raises on ARE the notification objects of the combined state: the view vist hands Synthyrion_IrqK its embedded
   notification state as vnk (sx s), and the write-back wist puts the result back through wnk, so a DELIVERY wakes the same waiter and the same bound task a signal wakes (the rows are shared).
   THE ACTIONS (qact): IQ (QGet line) = IRQControl_Get; QSet line gen n badge = IRQHandler_SetNotification (bind); QAck = IRQHandler_Ack (unmask); QClear = IRQHandler_Clear (unbind); QRevoke =
   IRQControl revoke (drops the binding: IN this cut, IRQ-NI-SCOPE-1(b)); QFire = the delivery irq_fired_handler (raises the bound notification, masks the line, counts a coalesced interrupt on a masked
   line).  The mask / unmask of the controller is the delivery's masking and the ack's unmask.  The earlier action kinds (send, receive, signal, wait, call, reply, collect, fault, restart,
   receive-call, exit) are the actions IX of Synthyrion_NIExitCK, unchanged, and cannot touch an IRQ field.
   THE POLICY (IRQ-NI-SCOPE-1(a)).  Each hardware line l has ONE domain ld l, an input of the policy (as an seL4 IRQ handler capability names a line).  The IRQ control domain cd holds the IRQControl
   capability: the line table (qe) and the generation counter (qg) are cd's state (a handler operation READS the line table to check its capability's generation; get and revoke WRITE it), and the
   policy has flow cd (ld l) for every line (ctl_flow).  Binding a line to a notification gives flow BOTH WAYS between the line's domain and the notification's domain (ib_flow, the authority relation ibd
   is the capability pair of irq_set, irqctl.rs:325), and that is KEPT AS AN INVARIANT (bindok: every live binding is two-way): the delivery reads the notification's existence (the binding is dropped
   when it is gone) and writes the notification (and wakes its waiter and its bound task), so the notification's state is a source of the line's domain and the line's domain a source of the notification.
   A delivery is attributed to the line's domain; get and revoke to cd; bind, unbind, ack to the line's domain.  The coalesced count qc is in NO domain's view: nothing in the model reads it and no
   user operation reads it (irqctl.rs irq_coalesced is called only from tests): a disclosed unobserved sink.  The generation counter is ONE counter for all lines (irqctl.rs next_gen) and therefore one
   domain's state (cd's): per-line domains do not see each other's issuing.
   WHAT IS PROVED.  qstep_inv (the Synthyrion_IrqK invariant, the two-way binding, and the notification invariant are kept by every IRQ action), the shapes that keep the other components' invariants (the call /
   fault invariant, bound-task authority, the held flags), local respect (an IRQ action changes only the line's domain, cd, and what its delivery wakes), step consistency, the unwinding instance, and
   xirq_noninterference over ALL action kinds: IX (everything of Synthyrion_NIExitCK, including the exit) and IQ (the six IRQ actions).  The view of a domain is its complete task rows, its notification
   objects, its lines' binding / mask / legacy flag, and (for cd) the line table and the counter.
   DISCLOSED.  (1) An unauthorised bind (no capability pair, not ibd) is the identity, exactly as an unauthorised send, signal or restart is in the other components: the capability check is the policy
   input.  Handler operations take the Device-capability READ and WRITE rights and the control capability as satisfied (the refusal branches only ADD identity steps).  (2) Return codes (ires, dres) are
   not part of the observed state, as in the other components.  (3) The hardware (the line firing, the controller's mask register) is outside the model; a delivery is a step the policy attributes to
   the line's domain.  (4) The model has NO new setup assumption: nothing narrows the theorem to a subset of states beyond the invariants the actions keep.
   NOT COVERED: capability transfer and the GRANT right, scheduling-context donation, timeout faults, TCB suspension, the run queue, timing channels, the destination-slot refusals of cs_irq_handler_get,
   any refinement from the Rust code.  Model proof (non-interference of the model), not a refinement. *)
theory Synthyrion_NIIrqK
  imports SYNTHYRION_NIExitCK.Synthyrion_NIExitCK SYNTHYRION_InboxK.Synthyrion_IrqK
begin

datatype qact = QGet nat | QSet nat nat nat nat | QAck nat nat | QClear nat nat | QRevoke nat | QFire nat
datatype iact = IX xact2 | IQ qact

record ixst =
  sx :: xst
  qe :: "nat => nat option"
  qb :: "nat => (nat * nat) option"
  qm :: "nat set"
  qg :: nat
  qc :: nat
  ql :: "nat set"

definition vist :: "ixst => ist" where
  "vist s = (| ent = qe s, bnd = qb s, msk = qm s, ngen = qg s, coal = qc s, leg = ql s, ns = vnk (sx s) |)"

definition wist :: "ixst => ist => ixst" where
  "wist s i = s(| sx := wnk (sx s) (ns i), qe := ent i, qb := bnd i, qm := msk i, qg := ngen i, qc := coal i, ql := leg i |)"

lemma vist_simps [simp]:
  "ent (vist s) = qe s" "bnd (vist s) = qb s" "msk (vist s) = qm s" "ngen (vist s) = qg s"
  "coal (vist s) = qc s" "leg (vist s) = ql s" "ns (vist s) = vnk (sx s)"
  by (simp_all add: vist_def)

lemma wist_simps [simp]:
  "sx (wist s i) = wnk (sx s) (ns i)" "qe (wist s i) = ent i" "qb (wist s i) = bnd i" "qm (wist s i) = msk i"
  "qg (wist s i) = ngen i" "qc (wist s i) = coal i" "ql (wist s i) = leg i"
  by (simp_all add: wist_def)

lemma vist_wist: "vist (wist s i) = i(| ns := vnk (wnk (sx s) (ns i)) |)"
  by (cases i) (simp add: vist_def wist_def)

lemma vist_upd_sx: "vist (s(| sx := y |)) = (vist s)(| ns := vnk y |)"
  by (simp add: vist_def)

section \<open>The effect of the operations, field by field\<close>

lemma get_eff: "snd (get_k i c l) = i \<or> snd (get_k i c l) = i(| ent := (ent i)(l := Some (ngen i + 1)), ngen := ngen i + 1 |)"
  by (simp add: get_k_def split: if_splits)

lemma hline_HL: "hline i rw l g = HL l' ==> l' = l \<and> ent i l = Some g \<and> rw"
  by (auto simp: hline_def split: if_splits)

lemma set_eff: "snd (set_k i rw l g sg n b) = i \<or> snd (set_k i rw l g sg n b) = i(| bnd := (bnd i)(l := Some (n, b)) |)"
proof (cases "hline i rw l g")
  case HD then show ?thesis by (simp add: set_k_def)
next
  case HI then show ?thesis by (simp add: set_k_def)
next
  case (HL l')
  then have "l' = l" using hline_HL by blast
  then show ?thesis using HL by (auto simp: set_k_def split: if_splits)
qed

lemma ack_eff: "snd (ack_k i rw l g) = i \<or> snd (ack_k i rw l g) = i(| msk := msk i - {l} |)"
proof (cases "hline i rw l g")
  case HD then show ?thesis by (simp add: ack_k_def)
next
  case HI then show ?thesis by (simp add: ack_k_def)
next
  case (HL l')
  then have "l' = l" using hline_HL by blast
  then show ?thesis using HL by (simp add: ack_k_def)
qed

lemma clear_eff: "snd (clear_k i rw l g) = i \<or> snd (clear_k i rw l g) = i(| bnd := (bnd i)(l := None), msk := msk i - {l} |)"
proof (cases "hline i rw l g")
  case HD then show ?thesis by (simp add: clear_k_def)
next
  case HI then show ?thesis by (simp add: clear_k_def)
next
  case (HL l')
  then have "l' = l" using hline_HL by blast
  then show ?thesis using HL by (auto simp: clear_k_def split: if_splits)
qed

lemma revoke_eff: "snd (revoke_k i c l) = i \<or> snd (revoke_k i c l) = i(| ent := (ent i)(l := None), bnd := (bnd i)(l := None), msk := msk i - {l} |)"
  by (simp add: revoke_k_def split: if_splits)

lemma fired_eff:
  "snd (fired_k i l) = i
   \<or> (\<exists>n b. bnd i l = Some (n, b) \<and> l \<in> msk i \<and> snd (fired_k i l) = i(| coal := coal i + 1 |))
   \<or> (\<exists>n b. bnd i l = Some (n, b) \<and> l \<notin> msk i \<and> ntfs (ns i) n = None \<and> snd (fired_k i l) = i(| bnd := (bnd i)(l := None) |))
   \<or> (\<exists>n b. bnd i l = Some (n, b) \<and> l \<notin> msk i \<and> ntfs (ns i) n \<noteq> None
        \<and> snd (fired_k i l) = i(| ns := raise_k (ns i) n b, msk := insert l (msk i) |))"
proof (cases "bnd i l")
  case None then show ?thesis by (simp add: fired_k_def)
next
  case (Some p)
  obtain n b where p: "p = (n, b)" by (cases p)
  show ?thesis using Some p by (auto simp: fired_k_def split: if_splits)
qed

lemma raise_B: "ntfs (raise_k n0 n b) m = Some nf ==> \<exists>nf0. ntfs n0 m = Some nf0 \<and> nbound nf = nbound nf0"
proof (cases "ntfs n0 n")
  case None then show "ntfs (raise_k n0 n b) m = Some nf ==> ?thesis" by (simp add: raise_k_def)
next
  case (Some nf1)
  assume "ntfs (raise_k n0 n b) m = Some nf"
  then show ?thesis using Some
    by (cases "nwaiters nf1") (auto simp: raise_k_def handoff_def wake_def ntfs_upd_n split: option.splits list.splits if_splits)
qed

section \<open>The policy\<close>

locale xirq_policy = xcomp_policy dm nd flow ep sig wt rs
  for dm :: "nat => 'd" and nd :: "nat => 'd" and flow :: "'d => 'd => bool"
  and ep :: "nat => nat => bool" and sig :: "nat => nat => bool" and wt :: "nat => nat => bool" and rs :: "nat => nat => bool" +
  fixes ld :: "nat => 'd" and cd :: 'd and ibd :: "nat => nat => bool"
  assumes ib_flow: "ibd l n ==> flow (ld l) (nd n) \<and> flow (nd n) (ld l)"
    and ctl_flow: "flow cd (ld l)"
begin

fun qdom :: "qact => 'd" where
  "qdom (QGet l) = cd" | "qdom (QSet l g n b) = ld l" | "qdom (QAck l g) = ld l"
| "qdom (QClear l g) = ld l" | "qdom (QRevoke l) = cd" | "qdom (QFire l) = ld l"

fun qstep :: "ist => qact => ist" where
  "qstep i (QGet l) = snd (get_k i True l)"
| "qstep i (QSet l g n b) = (if ibd l n then snd (set_k i True l g True n b) else i)"
| "qstep i (QAck l g) = snd (ack_k i True l g)"
| "qstep i (QClear l g) = snd (clear_k i True l g)"
| "qstep i (QRevoke l) = snd (revoke_k i True l)"
| "qstep i (QFire l) = snd (fired_k i l)"

definition qv :: "'d => ist => ist => bool" where
  "qv D i j == (\<forall>l. ld l = D \<longrightarrow> bnd i l = bnd j l \<and> (l \<in> msk i) = (l \<in> msk j) \<and> (l \<in> leg i) = (l \<in> leg j))
               \<and> (D = cd \<longrightarrow> ent i = ent j \<and> ngen i = ngen j)"

definition qeqv :: "'d => ist => ist => bool" where
  "qeqv D i j == nin.eqv D (ns i) (ns j) \<and> qv D i j"

definition bindok :: "ist => bool" where
  "bindok i == \<forall>l n b. bnd i l = Some (n, b) \<longrightarrow> flow (ld l) (nd n) \<and> flow (nd n) (ld l)"

definition qinv :: "ist => bool" where
  "qinv i == inv_i i \<and> bindok i"

lemma qinvD1: "qinv i ==> inv_i i" unfolding qinv_def by blast
lemma qinvD2: "qinv i ==> bindok i" unfolding qinv_def by blast
lemma bindokD: "bindok i ==> bnd i l = Some (n, b) ==> flow (ld l) (nd n) \<and> flow (nd n) (ld l)" unfolding bindok_def by blast

lemma qinv_ns [simp]: "qinv (i(| ns := x |)) = qinv i" by (simp add: qinv_def inv_i_def bindok_def)
lemma qv_ns_r [simp]: "qv D i (j(| ns := x |)) = qv D i j" by (simp add: qv_def)
lemma qv_ns_l [simp]: "qv D (i(| ns := x |)) j = qv D i j" by (simp add: qv_def)

section \<open>The invariant: the Synthyrion_IrqK invariant, the two-way binding, the notification invariant\<close>

theorem qstep_qinv:
  assumes I: "qinv i" shows "qinv (qstep i a)"
proof (cases a)
  case (QGet l)
  obtain r i' where G: "get_k i True l = (r, i')" by (cases "get_k i True l") auto
  have "inv_i i'" by (rule get_inv[OF qinvD1[OF I] G])
  moreover have "bindok i'" using qinvD2[OF I] G by (auto simp: bindok_def get_k_def split: if_splits)
  ultimately show ?thesis using QGet G by (simp add: qinv_def)
next
  case (QSet l g n b)
  show ?thesis
  proof (cases "ibd l n")
    case False then show ?thesis using I QSet by simp
  next
    case True
    obtain r i' where S: "set_k i True l g True n b = (r, i')" by (cases "set_k i True l g True n b") auto
    have iv: "inv_i i'" by (rule set_inv[OF qinvD1[OF I] S])
    have ib: "flow (ld l) (nd n) \<and> flow (nd n) (ld l)" by (rule ib_flow[OF True])
    have "bindok i'"
      using set_eff[of i True l g True n b] S qinvD2[OF I] ib
      by (auto simp: bindok_def split: if_splits)
    then show ?thesis using iv QSet True S by (simp add: qinv_def)
  qed
next
  case (QAck l g)
  obtain r i' where A: "ack_k i True l g = (r, i')" by (cases "ack_k i True l g") auto
  have "inv_i i'" by (rule ack_inv[OF qinvD1[OF I] A])
  moreover have "bindok i'" using ack_eff[of i True l g] A qinvD2[OF I] by (auto simp: bindok_def)
  ultimately show ?thesis using QAck A by (simp add: qinv_def)
next
  case (QClear l g)
  obtain r i' where C: "clear_k i True l g = (r, i')" by (cases "clear_k i True l g") auto
  have "inv_i i'" by (rule clear_inv[OF qinvD1[OF I] C])
  moreover have "bindok i'" using clear_eff[of i True l g] C qinvD2[OF I] by (auto simp: bindok_def split: if_splits)
  ultimately show ?thesis using QClear C by (simp add: qinv_def)
next
  case (QRevoke l)
  obtain r i' where R: "revoke_k i True l = (r, i')" by (cases "revoke_k i True l") auto
  have "inv_i i'" by (rule revoke_inv[OF qinvD1[OF I] R])
  moreover have "bindok i'" using revoke_eff[of i True l] R qinvD2[OF I] by (auto simp: bindok_def split: if_splits)
  ultimately show ?thesis using QRevoke R by (simp add: qinv_def)
next
  case (QFire l)
  obtain r i' where F: "fired_k i l = (r, i')" by (cases "fired_k i l") auto
  have "inv_i i'" by (rule fired_inv[OF qinvD1[OF I] F])
  moreover have "bindok i'"
    using fired_eff[of i l] F qinvD2[OF I] by (auto simp: bindok_def split: if_splits)
  ultimately show ?thesis using QFire F by (simp add: qinv_def)
qed

lemma raise_ninv: "nin.ninv s ==> nin.ninv (raise_k s n b)"
proof (cases "ntfs s n")
  case None then show "nin.ninv s ==> ?thesis" by (simp add: raise_k_def)
next
  case (Some nf)
  assume I: "nin.ninv s"
  have ni: "inv_n (raise_k s n b)" by (rule raise_inv[OF nin.ninvD1[OF I]])
  have wa: "\<forall>m g w. ntfs (raise_k s n b) m = Some g \<longrightarrow> w \<in> set (nwaiters g) \<longrightarrow> wt w m"
  proof (intro allI impI)
    fix m g w assume G: "ntfs (raise_k s n b) m = Some g" "w \<in> set (nwaiters g)"
    have "set (nwaiters g) \<subseteq> (case ntfs s m of Some g0 => set (nwaiters g0) | None => {})"
      using G Some by (cases "nwaiters nf") (auto simp: raise_k_def handoff_def ntfs_upd_n ntfs_upd_t wake_def split: option.splits list.splits if_splits)
    then show "wt w m" using G(2) nin.ninvD2[OF I] by (cases "ntfs s m") auto
  qed
  have bo: "\<forall>m g b2. ntfs (raise_k s n b) m = Some g \<longrightarrow> nbound g = Some b2 \<longrightarrow> flow (nd m) (dm b2)"
  proof (intro allI impI)
    fix m g b2 assume G: "ntfs (raise_k s n b) m = Some g" "nbound g = Some b2"
    have "nbound g = (case ntfs s m of Some g0 => nbound g0 | None => None)"
      using G Some by (cases "nwaiters nf") (auto simp: raise_k_def handoff_def ntfs_upd_n ntfs_upd_t wake_def split: option.splits list.splits if_splits)
    then show "flow (nd m) (dm b2)" using G(2) nin.ninvD3[OF I] by (cases "ntfs s m") auto
  qed
  show "nin.ninv (raise_k s n b)" using ni wa bo unfolding nin.ninv_def by simp
qed

lemma qstep_ns: "ns (qstep i a) = ns i \<or> (\<exists>n b. ns (qstep i a) = raise_k (ns i) n b)"
proof (cases a)
  case (QGet l) then show ?thesis using get_eff[of i True l] by (auto simp: qstep.simps)
next
  case (QSet l g n b)
  then show ?thesis using set_eff[of i True l g True n b] by (auto simp: qstep.simps split: if_splits)
next
  case (QAck l g) then show ?thesis using ack_eff[of i True l g] by (auto simp: qstep.simps)
next
  case (QClear l g) then show ?thesis using clear_eff[of i True l g] by (auto simp: qstep.simps)
next
  case (QRevoke l) then show ?thesis using revoke_eff[of i True l] by (auto simp: qstep.simps)
next
  case (QFire l)
  from fired_eff[of i l] show ?thesis
  proof (elim disjE)
    assume "snd (fired_k i l) = i" then show ?thesis using QFire by simp
  next
    assume "\<exists>n b. bnd i l = Some (n, b) \<and> l \<in> msk i \<and> snd (fired_k i l) = i(| coal := coal i + 1 |)"
    then obtain n b where E: "snd (fired_k i l) = i(| coal := coal i + 1 |)" by blast
    then show ?thesis using QFire by simp
  next
    assume "\<exists>n b. bnd i l = Some (n, b) \<and> l \<notin> msk i \<and> ntfs (ns i) n = None \<and> snd (fired_k i l) = i(| bnd := (bnd i)(l := None) |)"
    then obtain n b where E: "snd (fired_k i l) = i(| bnd := (bnd i)(l := None) |)" by blast
    then show ?thesis using QFire by simp
  next
    assume "\<exists>n b. bnd i l = Some (n, b) \<and> l \<notin> msk i \<and> ntfs (ns i) n \<noteq> None \<and> snd (fired_k i l) = i(| ns := raise_k (ns i) n b, msk := insert l (msk i) |)"
    then obtain n b where E: "snd (fired_k i l) = i(| ns := raise_k (ns i) n b, msk := insert l (msk i) |)" by blast
    then show ?thesis using QFire by (intro disjI2 exI[of _ n] exI[of _ b]) simp
  qed
qed

lemma qstep_ninv: assumes "nin.ninv (ns i)" shows "nin.ninv (ns (qstep i a))"
  using qstep_ns[of i a] assms raise_ninv by auto

lemma qstep_ns_shape:
  assumes I: "nin.ninv (ns i)" and C: "cross_nk (ns i)"
  shows "(tks (ns (qstep i a)) u = None) = (tks (ns i) u = None)"
        "tks (ns (qstep i a)) u = Some r ==> \<exists>r0. tks (ns i) u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)"
        "ntfs (ns (qstep i a)) m = Some nf ==> \<exists>nf0. ntfs (ns i) m = Some nf0 \<and> nbound nf = nbound nf0"
proof -
  from qstep_ns[of i a] show "(tks (ns (qstep i a)) u = None) = (tks (ns i) u = None)"
  proof
    assume "ns (qstep i a) = ns i" then show ?thesis by simp
  next
    assume "\<exists>n b. ns (qstep i a) = raise_k (ns i) n b"
    then obtain n b where E: "ns (qstep i a) = raise_k (ns i) n b" by blast
    show ?thesis using raise_cross(1)[OF I C refl, of n b u] E by simp
  qed
next
  assume H: "tks (ns (qstep i a)) u = Some r"
  from qstep_ns[of i a] show "\<exists>r0. tks (ns i) u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)"
  proof
    assume "ns (qstep i a) = ns i" then show ?thesis using H by auto
  next
    assume "\<exists>n b. ns (qstep i a) = raise_k (ns i) n b"
    then obtain n b where E: "ns (qstep i a) = raise_k (ns i) n b" by blast
    show ?thesis using raise_cross(2)[OF I C refl, of n b u r] E H by simp
  qed
next
  assume H: "ntfs (ns (qstep i a)) m = Some nf"
  from qstep_ns[of i a] show "\<exists>nf0. ntfs (ns i) m = Some nf0 \<and> nbound nf = nbound nf0"
  proof
    assume "ns (qstep i a) = ns i" then show ?thesis using H by auto
  next
    assume "\<exists>n b. ns (qstep i a) = raise_k (ns i) n b"
    then obtain n b where E: "ns (qstep i a) = raise_k (ns i) n b" by blast
    show ?thesis using raise_B[of "ns i" n b m nf] E H by simp
  qed
qed

section \<open>Local respect of the IRQ actions\<close>

lemma raise_lr:
  assumes I: "nin.ninv n0" and nfo: "ntfs n0 n = Some nfo" and fx: "flow x (nd n)" and nf: "\<not> flow x D"
  shows "nin.eqv D n0 (raise_k n0 n b)"
proof -
  have ch1: "changed_ntfs n0 (raise_k n0 n b) \<subseteq> {n}" by (rule signal_integrity(1))
  have ch2: "changed_tks n0 (raise_k n0 n b) \<subseteq> (case nwaiters nfo of [] => {} | w # r => {w}) \<union> (case nbound nfo of None => {} | Some y => {y})"
    using signal_integrity(2)[of n0 n b] nfo by simp
  have "\<forall>u. dm u = D \<longrightarrow> tks n0 u = tks (raise_k n0 n b) u"
  proof (intro allI impI)
    fix u assume du: "dm u = D"
    have "u \<notin> changed_tks n0 (raise_k n0 n b)"
    proof
      assume uc: "u \<in> changed_tks n0 (raise_k n0 n b)"
      then have "u \<in> (case nwaiters nfo of [] => {} | w # r => {w}) \<union> (case nbound nfo of None => {} | Some y => {y})" using ch2 by auto
      then show False
      proof
        assume "u \<in> (case nwaiters nfo of [] => {} | w # r => {w})"
        then have "u \<in> set (nwaiters nfo)" by (cases "nwaiters nfo") auto
        then have "wt u n" using nin.ninvD2[OF I nfo] by blast
        then have "flow (nd n) (dm u)" using nin.wt_flow by blast
        then have "flow x (dm u)" using nik.flow_trans fx by blast
        then show False using nf du by simp
      next
        assume "u \<in> (case nbound nfo of None => {} | Some y => {y})"
        then have "nbound nfo = Some u" by (cases "nbound nfo") auto
        then have "flow (nd n) (dm u)" using nin.ninvD3[OF I nfo] by blast
        then have "flow x (dm u)" using nik.flow_trans fx by blast
        then show False using nf du by simp
      qed
    qed
    then show "tks n0 u = tks (raise_k n0 n b) u" by (simp add: changed_tks_def)
  qed
  moreover have "\<forall>m. nd m = D \<longrightarrow> ntfs n0 m = ntfs (raise_k n0 n b) m"
  proof (intro allI impI)
    fix m assume dmm: "nd m = D"
    have "m \<noteq> n" using nf dmm fx by auto
    then show "ntfs n0 m = ntfs (raise_k n0 n b) m" using not_changed_ntfs[OF ch1] by simp
  qed
  ultimately show ?thesis by (simp add: nin.eqv_def)
qed

lemma qstep_lr:
  assumes I: "qinv i" "nin.ninv (ns i)" and nf: "\<not> flow (qdom a) D"
  shows "qeqv D i (qstep i a)"
proof (cases a)
  case (QGet l)
  have ne: "D \<noteq> cd" using nf QGet nik.flow_refl by auto
  from get_eff[of i True l] show ?thesis
  proof
    assume E: "snd (get_k i True l) = i" then show ?thesis using QGet by (simp add: qeqv_def qv_def nin.eqv_def)
  next
    assume E: "snd (get_k i True l) = i(| ent := (ent i)(l := Some (ngen i + 1)), ngen := ngen i + 1 |)"
    then show ?thesis using QGet ne by (simp add: qeqv_def qv_def nin.eqv_def)
  qed
next
  case (QSet l g n b)
  have ne: "ld l \<noteq> D" using nf QSet nik.flow_refl by auto
  show ?thesis
  proof (cases "ibd l n")
    case False then show ?thesis using QSet by (simp add: qeqv_def qv_def nin.eqv_def)
  next
    case True
    from set_eff[of i True l g True n b] show ?thesis
    proof
      assume E: "snd (set_k i True l g True n b) = i" then show ?thesis using QSet True by (simp add: qeqv_def qv_def nin.eqv_def)
    next
      assume E: "snd (set_k i True l g True n b) = i(| bnd := (bnd i)(l := Some (n, b)) |)"
      then show ?thesis using QSet True ne by (auto simp: qeqv_def qv_def nin.eqv_def)
    qed
  qed
next
  case (QAck l g)
  have ne: "ld l \<noteq> D" using nf QAck nik.flow_refl by auto
  from ack_eff[of i True l g] show ?thesis
  proof
    assume E: "snd (ack_k i True l g) = i" then show ?thesis using QAck by (simp add: qeqv_def qv_def nin.eqv_def)
  next
    assume E: "snd (ack_k i True l g) = i(| msk := msk i - {l} |)"
    then show ?thesis using QAck ne by (auto simp: qeqv_def qv_def nin.eqv_def)
  qed
next
  case (QClear l g)
  have ne: "ld l \<noteq> D" using nf QClear nik.flow_refl by auto
  from clear_eff[of i True l g] show ?thesis
  proof
    assume E: "snd (clear_k i True l g) = i" then show ?thesis using QClear by (simp add: qeqv_def qv_def nin.eqv_def)
  next
    assume E: "snd (clear_k i True l g) = i(| bnd := (bnd i)(l := None), msk := msk i - {l} |)"
    then show ?thesis using QClear ne by (auto simp: qeqv_def qv_def nin.eqv_def)
  qed
next
  case (QRevoke l)
  have ne: "D \<noteq> cd" using nf QRevoke nik.flow_refl by auto
  have ne2: "ld l \<noteq> D" using nf QRevoke ctl_flow by auto
  from revoke_eff[of i True l] show ?thesis
  proof
    assume E: "snd (revoke_k i True l) = i" then show ?thesis using QRevoke by (simp add: qeqv_def qv_def nin.eqv_def)
  next
    assume E: "snd (revoke_k i True l) = i(| ent := (ent i)(l := None), bnd := (bnd i)(l := None), msk := msk i - {l} |)"
    then show ?thesis using QRevoke ne ne2 by (auto simp: qeqv_def qv_def nin.eqv_def)
  qed
next
  case (QFire l)
  have ne: "ld l \<noteq> D" using nf QFire nik.flow_refl by auto
  from fired_eff[of i l] show ?thesis
  proof (elim disjE)
    assume E: "snd (fired_k i l) = i" then show ?thesis using QFire by (simp add: qeqv_def qv_def nin.eqv_def)
  next
    assume "\<exists>n b. bnd i l = Some (n, b) \<and> l \<in> msk i \<and> snd (fired_k i l) = i(| coal := coal i + 1 |)"
    then obtain n b where E: "snd (fired_k i l) = i(| coal := coal i + 1 |)" by blast
    then show ?thesis using QFire by (simp add: qeqv_def qv_def nin.eqv_def)
  next
    assume "\<exists>n b. bnd i l = Some (n, b) \<and> l \<notin> msk i \<and> ntfs (ns i) n = None \<and> snd (fired_k i l) = i(| bnd := (bnd i)(l := None) |)"
    then obtain n b where E: "snd (fired_k i l) = i(| bnd := (bnd i)(l := None) |)" by blast
    then show ?thesis using QFire ne by (auto simp: qeqv_def qv_def nin.eqv_def)
  next
    assume "\<exists>n b. bnd i l = Some (n, b) \<and> l \<notin> msk i \<and> ntfs (ns i) n \<noteq> None \<and> snd (fired_k i l) = i(| ns := raise_k (ns i) n b, msk := insert l (msk i) |)"
    then obtain n b where B: "bnd i l = Some (n, b)" and N: "ntfs (ns i) n \<noteq> None"
      and E: "snd (fired_k i l) = i(| ns := raise_k (ns i) n b, msk := insert l (msk i) |)" by blast
    from N obtain nfo where nfo: "ntfs (ns i) n = Some nfo" by auto
    have fl: "flow (ld l) (nd n)" using bindokD[OF qinvD2[OF I(1)] B] by blast
    have "nin.eqv D (ns i) (raise_k (ns i) n b)" by (rule raise_lr[OF I(2) nfo fl]) (use nf QFire in simp)
    then show ?thesis using QFire E ne by (auto simp: qeqv_def qv_def)
  qed
qed

section \<open>Step consistency of the IRQ actions\<close>

lemma qeqv_cd: "qeqv cd i j ==> ent i = ent j \<and> ngen i = ngen j" by (simp add: qeqv_def qv_def)

lemma qeqv_line: "qeqv (ld l) i j ==> bnd i l = bnd j l \<and> (l \<in> msk i) = (l \<in> msk j) \<and> (l \<in> leg i) = (l \<in> leg j)"
  by (simp add: qeqv_def qv_def)

lemma qeqv_ntfs: "qeqv (nd n) i j ==> ntfs (ns i) n = ntfs (ns j) n" by (simp add: qeqv_def nin.eqv_def)

lemma qstep_sc:
  assumes I: "qinv i" "qinv j" "nin.ninv (ns i)" "nin.ninv (ns j)"
      and src: "\<forall>v. flow v (qdom a) \<longrightarrow> qeqv v i j" and eD: "qeqv D i j"
  shows "qeqv D (qstep i a) (qstep j a)"
proof (cases a)
  case (QGet l)
  have s1: "qeqv cd i j" using src QGet nik.flow_refl by simp
  then have e1: "ent i = ent j" and e2: "ngen i = ngen j" using qeqv_cd by blast+
  show ?thesis using QGet eD e1 e2 by (auto simp: get_k_def qeqv_def qv_def nin.eqv_def split: if_splits)
next
  case (QSet l g n b)
  show ?thesis
  proof (cases "ibd l n")
    case False then show ?thesis using QSet eD by simp
  next
    case True
    have fb: "flow (nd n) (ld l)" using ib_flow[OF True] by blast
    have s1: "qeqv (ld l) i j" using src QSet nik.flow_refl by simp
    have s2: "qeqv (nd n) i j" using src QSet fb by simp
    have s3: "qeqv cd i j" using src QSet ctl_flow by simp
    from qeqv_line[OF s1] have l1: "bnd i l = bnd j l" "(l \<in> msk i) = (l \<in> msk j)" "(l \<in> leg i) = (l \<in> leg j)" by blast+
    from qeqv_ntfs[OF s2] have n1: "ntfs (ns i) n = ntfs (ns j) n" .
    from qeqv_cd[OF s3] have e1: "ent i = ent j" by blast
    show ?thesis using QSet True eD l1 n1 e1
      by (auto simp: set_k_def hline_def qeqv_def qv_def nin.eqv_def split: if_splits)
  qed
next
  case (QAck l g)
  have s1: "qeqv (ld l) i j" using src QAck nik.flow_refl by simp
  have s3: "qeqv cd i j" using src QAck ctl_flow by simp
  from qeqv_cd[OF s3] have e1: "ent i = ent j" by blast
  show ?thesis using QAck eD e1 by (auto simp: ack_k_def hline_def qeqv_def qv_def nin.eqv_def split: if_splits)
next
  case (QClear l g)
  have s1: "qeqv (ld l) i j" using src QClear nik.flow_refl by simp
  have s3: "qeqv cd i j" using src QClear ctl_flow by simp
  from qeqv_line[OF s1] have l1: "bnd i l = bnd j l" by blast
  from qeqv_cd[OF s3] have e1: "ent i = ent j" by blast
  show ?thesis using QClear eD e1 l1 by (auto simp: clear_k_def hline_def qeqv_def qv_def nin.eqv_def split: if_splits)
next
  case (QRevoke l)
  have s3: "qeqv cd i j" using src QRevoke nik.flow_refl by simp
  from qeqv_cd[OF s3] have e1: "ent i = ent j" "ngen i = ngen j" by blast+
  show ?thesis using QRevoke eD e1 by (auto simp: revoke_k_def qeqv_def qv_def nin.eqv_def split: if_splits)
next
  case (QFire l)
  have s1: "qeqv (ld l) i j" using src QFire nik.flow_refl by simp
  from qeqv_line[OF s1] have l1: "bnd i l = bnd j l" "(l \<in> msk i) = (l \<in> msk j)" by blast+
  show ?thesis
  proof (cases "bnd i l")
    case None
    then have "bnd j l = None" using l1 by simp
    then show ?thesis using None QFire eD by (simp add: fired_k_def)
  next
    case (Some p)
    obtain n b where p: "p = (n, b)" by (cases p)
    have bi: "bnd i l = Some (n, b)" using Some p by simp
    then have bj: "bnd j l = Some (n, b)" using l1 by simp
    have fb: "flow (nd n) (ld l)" using bindokD[OF qinvD2[OF I(1)] bi] by blast
    have s2: "qeqv (nd n) i j" using src QFire fb by simp
    from qeqv_ntfs[OF s2] have n1: "ntfs (ns i) n = ntfs (ns j) n" .
    show ?thesis
    proof (cases "l \<in> msk i")
      case True
      then have "l \<in> msk j" using l1 by simp
      then show ?thesis using QFire eD bi bj True by (simp add: fired_k_def qeqv_def qv_def nin.eqv_def)
    next
      case False
      then have nj: "l \<notin> msk j" using l1 by simp
      show ?thesis
      proof (cases "ntfs (ns i) n = None")
        case True
        then have "ntfs (ns j) n = None" using n1 by simp
        then show ?thesis using QFire eD bi bj False nj True by (auto simp: fired_k_def qeqv_def qv_def nin.eqv_def)
      next
        case False2: False
        then have nj2: "ntfs (ns j) n \<noteq> None" using n1 by simp
        have tk: "\<forall>u. dm u = D \<longrightarrow> tks (raise_k (ns i) n b) u = tks (raise_k (ns j) n b) u"
        proof (intro allI impI)
          fix u assume du: "dm u = D"
          have "tks (ns i) u = tks (ns j) u" using eD du by (simp add: qeqv_def nin.eqv_def)
          then show "tks (raise_k (ns i) n b) u = tks (raise_k (ns j) n b) u" by (rule raise_tks_det[OF n1])
        qed
        have nt: "\<forall>m. nd m = D \<longrightarrow> ntfs (raise_k (ns i) n b) m = ntfs (raise_k (ns j) n b) m"
        proof (intro allI impI)
          fix m assume dmm: "nd m = D"
          have "ntfs (ns i) m = ntfs (ns j) m" using eD dmm by (simp add: qeqv_def nin.eqv_def)
          then show "ntfs (raise_k (ns i) n b) m = ntfs (raise_k (ns j) n b) m"
            by (rule raise_ntfs_det[OF nin.ninvD1[OF I(3)] nin.ninvD1[OF I(4)] n1])
        qed
        show ?thesis using QFire eD bi bj False nj False2 nj2 tk nt by (auto simp: fired_k_def qeqv_def qv_def nin.eqv_def)
      qed
    qed
  qed
qed

section \<open>Lifting an IRQ result to the combined state\<close>

lemma vnk_wnk_shape:
  assumes S1: "\<And>u. (tks n' u = None) = (tks (vnk x) u = None)"
      and S2: "\<And>u r. tks n' u = Some r ==> \<exists>r0. tks (vnk x) u = Some r0 \<and> theld r = theld r0"
  shows "vnk (wnk x n') = n'"
proof (rule vnk_wnk)
  fix u show "(tks n' u = None) = (xt x u = None)" using S1[of u] by (simp add: tks_vnk)
next
  fix u r assume R: "tks n' u = Some r"
  from S2[OF R] obtain r0 where r0: "tks (vnk x) u = Some r0" "theld r = theld r0" by blast
  from vnk_row[OF r0(1)] obtain u0 where "xt x u = Some u0" "theld r0 = xcheld u0" by blast
  then show "\<exists>u0. xt x u = Some u0 \<and> theld r = xcheld u0" using r0(2) by auto
qed

lemma na_cinvc_gen:
  assumes Ic: "nic.cinvc (vck s)"
      and S1: "\<And>u. (tks n' u = None) = (tks (vnk s) u = None)"
      and S2: "\<And>u r. tks n' u = Some r ==> \<exists>r0. tks (vnk s) u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)"
  shows "nic.cinvc (vck (wnk s n'))"
  unfolding nic.cinvc_def inv_c_def
proof (intro conjI allI impI)
  fix t kk assume H: "ct (vck (wnk s n')) t = Some kk"
  then have "ct (vck s) t \<noteq> None" using xt_none_wnk[of s n' t] by (auto simp: ct_vck)
  then obtain c0 where c0: "ct (vck s) t = Some c0" by auto
  from vck_row[OF c0] obtain u0 where u0: "xt s t = Some u0" "ccall c0 = xc u0" "cfault c0 = xf u0" "crun c0 = xr u0" "cwn c0 = (xw u0 \<noteq> None)" by blast
  have r0e: "tks (vnk s) t \<noteq> None" using u0 by (simp add: tks_vnk)
  then obtain r0 where r0: "tks (vnk s) t = Some r0" by auto
  have "tks n' t \<noteq> None" using S1[of t] r0e by simp
  then obtain k2 where k2: "tks n' t = Some k2" by auto
  from S2[OF k2] r0 obtain r1 where r1: "tks (vnk s) t = Some r1" "theld k2 = theld r1"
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
  have "tks n' t \<noteq> None" using S1[of t] r0e by simp
  then obtain k2 where k2: "tks n' t = Some k2" by auto
  have kk: "kk = c0(| crun := trun k2, cwn := (twait k2 \<noteq> None) |)" using H vck_wnk_row[OF c0 k2] by simp
  have "nic.rauth t c0" using nic.cinvcD2[OF Ic c0] .
  then show "nic.rauth t kk" using kk rauth_adj2 by simp
qed

lemma xn_lift_inv:
  assumes I: "xinv2 x"
      and S1: "\<And>u. (tks n' u = None) = (tks (vnk x) u = None)"
      and S2: "\<And>u r. tks n' u = Some r ==> \<exists>r0. tks (vnk x) u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)"
      and N: "nin.ninv n'"
      and B: "\<And>m nf. ntfs n' m = Some nf ==> \<exists>nf0. ntfs (vnk x) m = Some nf0 \<and> nbound nf = nbound nf0"
  shows "xinv2 (wnk x n')"
proof -
  have V: "vnk (wnk x n') = n'"
    by (rule vnk_wnk_shape) (use S1 S2 in blast)+
  have a1: "inbox_auth ep (vik (wnk x n'))"
    by (rule iffD1[OF inbox_auth_cong[of "vik x" "vik (wnk x n')"]]) (use xinv2D1[OF I] inbox_vik_wnk in simp_all)
  have a2: "badge_auth ep (vik (wnk x n'))"
    by (rule iffD1[OF badge_auth_cong[of "vik x" "vik (wnk x n')"]]) (use xinv2D2[OF I] inbox_vik_wnk in simp_all)
  have a3: "nin.ninv (vnk (wnk x n'))" using V N by simp
  have a4: "bound_back (vnk (wnk x n'))"
  proof -
    have "bound_back n'" unfolding bound_back_def
    proof (intro allI impI)
      fix m nf b assume H: "ntfs n' m = Some nf" "nbound nf = Some b"
      from B[OF H(1)] obtain nf0 where nf0: "ntfs (vnk x) m = Some nf0" "nbound nf = nbound nf0" by blast
      show "flow (dm b) (nd m)" using xinv2D4[OF I] nf0 H(2) unfolding bound_back_def by auto
    qed
    then show ?thesis using V by simp
  qed
  have a5: "nic.cinvc (vck (wnk x n'))" by (rule na_cinvc_gen[OF xinv2D5[OF I] S1 S2])
  show ?thesis using a1 a2 a3 a4 a5 unfolding xinv2_def by simp
qed

section \<open>The combined actions, the invariant, the equivalence\<close>

fun istepx :: "ixst => iact => ixst" where
  "istepx s (IX a) = s(| sx := xstep2 (sx s) a |)"
| "istepx s (IQ a) = wist s (qstep (vist s) a)"

fun idom :: "iact => 'd" where
  "idom (IX a) = dm (xactor2 a)" | "idom (IQ a) = qdom a"

definition ixinv :: "ixst => bool" where
  "ixinv s == xinv2 (sx s) \<and> qinv (vist s)"

definition ixeqv :: "'d => ixst => ixst => bool" where
  "ixeqv D s t == xeqv D (sx s) (sx t) \<and> qv D (vist s) (vist t)"

lemma ixinvD1: "ixinv s ==> xinv2 (sx s)" unfolding ixinv_def by blast
lemma ixinvD2: "ixinv s ==> qinv (vist s)" unfolding ixinv_def by blast

lemma qeqv_of_ixeqv: "ixeqv D s t ==> qeqv D (vist s) (vist t)"
  using xeqv_views(2)[of D "sx s" "sx t"] by (simp add: ixeqv_def qeqv_def)

lemma ixinv_IX: "ixinv s ==> ixinv (istepx s (IX a))"
  using xstep2_inv[of "sx s" a] by (simp add: ixinv_def vist_upd_sx)

lemma ixinv_IQ:
  assumes I: "ixinv s" shows "ixinv (istepx s (IQ a))"
proof -
  let ?i = "vist s" let ?i' = "qstep (vist s) a"
  have X: "xinv2 (sx s)" by (rule ixinvD1[OF I])
  have N: "nin.ninv (vnk (sx s))" by (rule xinv2D3[OF X])
  have C: "cross_nk (vnk (sx s))" by (rule cross_from_cinvc[OF xinv2D5[OF X]])
  have N0: "nin.ninv (ns ?i)" and C0: "cross_nk (ns ?i)" using N C by simp_all
  have SH1: "\<And>u. (tks (ns ?i') u = None) = (tks (vnk (sx s)) u = None)"
    using qstep_ns_shape(1)[OF N0 C0, of a] by simp
  have SH2: "\<And>u r. tks (ns ?i') u = Some r ==> \<exists>r0. tks (vnk (sx s)) u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)"
  proof -
    fix u r assume h: "tks (ns ?i') u = Some r"
    from qstep_ns_shape(2)[OF N0 C0 h] show "\<exists>r0. tks (vnk (sx s)) u = Some r0 \<and> theld r = theld r0 \<and> (theld r0 \<longrightarrow> twait r = twait r0 \<and> trun r = trun r0)" by simp
  qed
  have SH3: "\<And>m nf. ntfs (ns ?i') m = Some nf ==> \<exists>nf0. ntfs (vnk (sx s)) m = Some nf0 \<and> nbound nf = nbound nf0"
  proof -
    fix m nf assume h: "ntfs (ns ?i') m = Some nf"
    from qstep_ns_shape(3)[OF N0 C0 h] show "\<exists>nf0. ntfs (vnk (sx s)) m = Some nf0 \<and> nbound nf = nbound nf0" by simp
  qed
  have W: "xinv2 (wnk (sx s) (ns ?i'))"
    by (rule xn_lift_inv[OF X SH1 SH2 qstep_ninv[OF N0] SH3])
  have V: "vnk (wnk (sx s) (ns ?i')) = ns ?i'"
    by (rule vnk_wnk_shape[OF SH1]) (use SH2 in blast)
  have Q: "qinv ?i'" by (rule qstep_qinv[OF ixinvD2[OF I]])
  show ?thesis using W V Q by (simp add: ixinv_def vist_wist)
qed

lemma ixinv_step: "ixinv s ==> ixinv (istepx s a)"
proof (cases a)
  case (IX x) show "ixinv s ==> ?thesis" unfolding IX by (rule ixinv_IX)
next
  case (IQ x) show "ixinv s ==> ?thesis" unfolding IQ by (rule ixinv_IQ)
qed

lemma ixlr_IX:
  assumes I: "ixinv s" and nf: "\<not> flow (idom (IX a)) D"
  shows "ixeqv D s (istepx s (IX a))"
  using xstep2_local_respect[OF ixinvD1[OF I], of a D] nf by (simp add: ixeqv_def vist_upd_sx qv_def)

lemma ixlr_IQ:
  assumes I: "ixinv s" and nf: "\<not> flow (idom (IQ a)) D"
  shows "ixeqv D s (istepx s (IQ a))"
proof -
  let ?i = "vist s" let ?i' = "qstep (vist s) a"
  have X: "xinv2 (sx s)" by (rule ixinvD1[OF I])
  have N0: "nin.ninv (ns ?i)" using xinv2D3[OF X] by simp
  have E: "qeqv D ?i ?i'" by (rule qstep_lr[OF ixinvD2[OF I] N0]) (use nf in simp)
  then have e1: "nin.eqv D (vnk (sx s)) (ns ?i')" and e2: "qv D ?i ?i'" by (simp_all add: qeqv_def)
  have x1: "xeqv D (sx s) (wnk (sx s) (ns ?i'))" unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "tks (ns ?i') u = tks (vnk (sx s)) u" using e1 du by (simp add: nin.eqv_def)
    then have "xt (wnk (sx s) (ns ?i')) u = xt (sx s) u" by (rule wnk_same_row)
    then show "xt (sx s) u = xt (wnk (sx s) (ns ?i')) u" by simp
  next
    fix m assume "nd m = D"
    then show "xn (sx s) m = xn (wnk (sx s) (ns ?i')) m" using e1 by (simp add: nin.eqv_def)
  qed
  show ?thesis using x1 e2 by (simp add: ixeqv_def vist_wist)
qed

lemma ix_local_respect:
  assumes I: "ixinv s" and nf: "\<not> flow (idom a) D"
  shows "ixeqv D s (istepx s a)"
proof (cases a)
  case (IX x)
  have nf': "\<not> flow (idom (IX x)) D" using nf IX by simp
  show ?thesis unfolding IX by (rule ixlr_IX[OF I nf'])
next
  case (IQ x)
  have nf': "\<not> flow (idom (IQ x)) D" using nf IQ by simp
  show ?thesis unfolding IQ by (rule ixlr_IQ[OF I nf'])
qed

lemma ixsc_IX:
  assumes I: "ixinv s" "ixinv t" and src: "\<forall>v. flow v (idom (IX a)) \<longrightarrow> ixeqv v s t" and eD: "ixeqv D s t"
  shows "ixeqv D (istepx s (IX a)) (istepx t (IX a))"
proof -
  have src1: "\<forall>v. flow v (dm (xactor2 a)) \<longrightarrow> xeqv v (sx s) (sx t)" using src by (simp add: ixeqv_def)
  have x: "xeqv D (xstep2 (sx s) a) (xstep2 (sx t) a)"
    by (rule xstep2_step_consistency[OF ixinvD1[OF I(1)] ixinvD1[OF I(2)] src1]) (use eD in \<open>simp add: ixeqv_def\<close>)
  show ?thesis using x eD by (simp add: ixeqv_def vist_upd_sx qv_def)
qed

lemma ixsc_IQ:
  assumes I: "ixinv s" "ixinv t" and src: "\<forall>v. flow v (idom (IQ a)) \<longrightarrow> ixeqv v s t" and eD: "ixeqv D s t"
  shows "ixeqv D (istepx s (IQ a)) (istepx t (IQ a))"
proof -
  have Xs: "xinv2 (sx s)" and Xt: "xinv2 (sx t)" using ixinvD1[OF I(1)] ixinvD1[OF I(2)] by simp_all
  have Ns: "nin.ninv (ns (vist s))" and Nt: "nin.ninv (ns (vist t))" using xinv2D3[OF Xs] xinv2D3[OF Xt] by simp_all
  have src1: "\<forall>v. flow v (qdom a) \<longrightarrow> qeqv v (vist s) (vist t)" using src qeqv_of_ixeqv by simp
  have c1: "qeqv D (qstep (vist s) a) (qstep (vist t) a)"
    by (rule qstep_sc[OF ixinvD2[OF I(1)] ixinvD2[OF I(2)] Ns Nt src1 qeqv_of_ixeqv[OF eD]])
  then have n1: "nin.eqv D (ns (qstep (vist s) a)) (ns (qstep (vist t) a))" and q1: "qv D (qstep (vist s) a) (qstep (vist t) a)" by (simp_all add: qeqv_def)
  have x1: "xeqv D (wnk (sx s) (ns (qstep (vist s) a))) (wnk (sx t) (ns (qstep (vist t) a)))" unfolding xeqv_def
  proof (intro conjI allI impI)
    fix u assume du: "dm u = D"
    have "xt (sx s) u = xt (sx t) u" using eD du by (simp add: ixeqv_def xeqv_def)
    moreover have "tks (ns (qstep (vist s) a)) u = tks (ns (qstep (vist t) a)) u" using n1 du by (simp add: nin.eqv_def)
    ultimately show "xt (wnk (sx s) (ns (qstep (vist s) a))) u = xt (wnk (sx t) (ns (qstep (vist t) a))) u" by (rule wnk_det)
  next
    fix m assume "nd m = D"
    then show "xn (wnk (sx s) (ns (qstep (vist s) a))) m = xn (wnk (sx t) (ns (qstep (vist t) a))) m" using n1 by (simp add: nin.eqv_def)
  qed
  show ?thesis using x1 q1 by (simp add: ixeqv_def vist_wist)
qed

lemma ix_step_consistency:
  assumes I: "ixinv s" "ixinv t" and src: "\<forall>v. flow v (idom a) \<longrightarrow> ixeqv v s t" and eD: "ixeqv D s t"
  shows "ixeqv D (istepx s a) (istepx t a)"
proof (cases a)
  case (IX x)
  have src': "\<forall>v. flow v (idom (IX x)) \<longrightarrow> ixeqv v s t" using src IX by simp
  show ?thesis unfolding IX by (rule ixsc_IX[OF I src' eD])
next
  case (IQ x)
  have src': "\<forall>v. flow v (idom (IQ x)) \<longrightarrow> ixeqv v s t" using src IQ by simp
  show ?thesis unfolding IQ by (rule ixsc_IQ[OF I src' eD])
qed

section \<open>The unwinding instance and the theorem\<close>

sublocale xnq: unwinding2 istepx idom flow ixeqv ixinv
proof (unfold_locales)
  fix d show "flow d d" by (rule nik.flow_refl)
next
  fix d1 d2 d3 show "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3" by (rule nik.flow_trans)
next
  fix u s show "ixeqv u s s" by (simp add: ixeqv_def xeqv_def qv_def)
next
  fix u s t show "ixeqv u s t ==> ixeqv u t s" by (auto simp: ixeqv_def xeqv_def qv_def)
next
  fix u s t r show "ixeqv u s t ==> ixeqv u t r ==> ixeqv u s r" by (auto simp: ixeqv_def xeqv_def qv_def)
next
  fix s a show "ixinv s ==> ixinv (istepx s a)" by (rule ixinv_step)
next
  fix s a u show "ixinv s ==> \<not> flow (idom a) u ==> ixeqv u s (istepx s a)" by (rule ix_local_respect)
next
  fix s t a u
  show "ixinv s ==> ixinv t ==> (\<forall>v. flow v (idom a) \<longrightarrow> ixeqv v s t) ==> ixeqv u s t ==> ixeqv u (istepx s a) (istepx t a)"
    by (rule ix_step_consistency)
qed

text \<open>THE THEOREM.  Run any list of actions (every kind of Synthyrion_NIExitCK, including the exit of a task, and the six IRQ actions: get, bind, unbind, ack, revoke and the delivery) from two
  combined states that agree on every domain that may flow to [u]: the rows of [u]'s tasks, its notification objects, its lines' binding / mask / legacy flag, and (for the IRQ control domain) the line
  table and the generation counter are the same as after running only the actions of domains that may flow to [u].  A MODEL-LEVEL statement about the combined model, not a refinement of the code.\<close>
theorem xirq_noninterference:
  assumes "ixinv s" "ixinv t" "\<forall>v. flow v u \<longrightarrow> ixeqv v s t"
  shows "ixeqv u (xnq.run s as) (xnq.run t (xnq.purge u as))"
  using xnq.noninterference[OF assms] .

corollary xirq_actions_that_cannot_flow_are_invisible:
  assumes "ixinv s"
  shows "ixeqv u (xnq.run s as) (xnq.run s (xnq.purge u as))"
proof -
  have "\<forall>v. flow v u \<longrightarrow> ixeqv v s s" by (simp add: ixeqv_def xeqv_def qv_def)
  from xirq_noninterference[OF assms assms this] show ?thesis .
qed

section \<open>The facts the brief names, as theorems\<close>

(* a masked line is a bound line, in the combined state, after any action (the invariant is kept by every action) *)
theorem masked_lines_are_bound:
  assumes "ixinv s" "l \<in> qm s"
  shows "qb s l \<noteq> None"
proof -
  have "inv_i (vist s)" by (rule qinvD1[OF ixinvD2[OF assms(1)]])
  then show ?thesis using inv_iD4[of "vist s" l] assms(2) by simp
qed

(* a successful bind needs a notification that exists NOW and an authorised pair; the binding it leaves is two-way *)
theorem bind_needs_a_live_notification:
  assumes "qb s l = None" "qb (istepx s (IQ (QSet l g n b))) l \<noteq> None"
  shows "ibd l n \<and> ntfs (vnk (sx s)) n \<noteq> None \<and> flow (ld l) (nd n) \<and> flow (nd n) (ld l)"
proof (cases "ibd l n")
  case False then show ?thesis using assms by simp
next
  case True
  have "ntfs (vnk (sx s)) n \<noteq> None"
  proof (rule ccontr)
    assume H: "\<not> ntfs (vnk (sx s)) n \<noteq> None"
    then have "ntfs (ns (vist s)) n = None" by simp
    then have "snd (set_k (vist s) True l g True n b) = vist s" by (simp add: set_k_def hline_def split: if_splits)
    then show False using assms True by simp
  qed
  then show ?thesis using True ib_flow by blast
qed

(* the binding of a revoked line is gone, it is unmasked, and no capability of the old generation is valid any more *)
theorem revoke_drops_the_binding:
  assumes "qe s l = Some g"
  shows "qb (istepx s (IQ (QRevoke l))) l = None \<and> l \<notin> qm (istepx s (IQ (QRevoke l)))
         \<and> qe (istepx s (IQ (QRevoke l))) l = None \<and> hline (qstep (vist s) (QRevoke l)) True l g = HI"
  using assms by (simp add: revoke_k_def hline_def)

(* a delivery is the line's domain's action *)
lemma delivery_is_attributed_to_the_line_domain: "idom (IQ (QFire l)) = ld l" by simp

end

end

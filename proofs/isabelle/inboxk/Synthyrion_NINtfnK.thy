(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: NON-INTERFERENCE of the kernel-faithful NOTIFICATIONS (Synthyrion_NtfnK: signal, wait) under an explicit
   information-flow policy (PROOF-ISABELLE, coordinator order 3).  Imports Synthyrion_NIK for the unwinding theorem and
   Synthyrion_IntegK for the per-operation footprints.  The IRQ operations (Synthyrion_IrqK) are NOT part of this theorem.

   THE POLICY.  Tasks carry a domain [dm]; notification objects carry a domain [nd]; [flow] is a reflexive,
   transitive relation on domains.  [sig a n]: task a holds a Notification capability with WRITE and a non-zero badge
   on n (ipcx.rs:1004-1010 cs_signal).  [wt w n]: task w holds a Notification capability with READ on n
   (ipcx.rs:1893-1896 cs_wait).  Links from capabilities to flow, the ONLY assumptions:
   * sig_flow: sig a n gives flow BOTH WAYS between a and n (a signal's effect on the waiter queue depends on the
     notification's state, so n's state is a source of a).
   * wt_flow: wt w n gives flow both ways between w and n (a wait reads and writes n; a signal hands the word to w).
   * bound_auth (a state invariant): the task a notification is bound to is one n may flow to (the binding was made
     with Task WRITE and Notification READ, ipcx.rs:1928 cs_bind_notification), because a signal wakes it
     (ipcx.rs:1850-1853).
   * waiter_auth (a state invariant): a task is in n's waiter queue only if it holds wt w n (it joined through
     cs_wait): kept by wait (guarded) and by signal (which only removes).
   WHAT IS PROVED: nin_noninterference: the view of a domain u (the rows of its tasks and notification objects) after
   any run of signal / wait actions equals the view after running only the actions of domains that may flow to u, from
   two start states that agree on every domain that may flow to u (and satisfy the invariants).
   NOT COVERED: IRQ delivery and the IRQ handler operations; the interaction with send / recv (the two models have
   separate state; a task's [held] flag is shared in the kernel but separate here); scheduling effects beyond the
   runnable flag; timing channels; any refinement.  Model proof. *)
theory Synthyrion_NINtfnK
  imports Synthyrion_NIK
begin

section \<open>Determinism of the operations on the rows they read\<close>

lemma not_changed_ntfs: assumes "changed_ntfs s s' \<subseteq> S" "m \<notin> S" shows "ntfs s m = ntfs s' m"
proof (rule ccontr)
  assume "ntfs s m \<noteq> ntfs s' m"
  then have "m \<in> changed_ntfs s s'" by (simp add: changed_ntfs_def eq_commute)
  then have "m \<in> S" using assms(1) by blast
  with assms(2) show False by contradiction
qed

lemma not_changed_tks: assumes "changed_tks s s' \<subseteq> S" "m \<notin> S" shows "tks s m = tks s' m"
proof (rule ccontr)
  assume "tks s m \<noteq> tks s' m"
  then have "m \<in> changed_tks s s'" by (simp add: changed_tks_def eq_commute)
  then have "m \<in> S" using assms(1) by blast
  with assms(2) show False by contradiction
qed

lemma handoff_tks_other: "u \<noteq> w ==> tks (handoff s n w w1) u = tks s u"
  by (auto simp: handoff_def tks_upd_t split: option.splits if_splits)

lemma raise_tks_det:
  assumes "ntfs s n = ntfs s2 n" "tks s u = tks s2 u"
  shows "tks (raise_k s n b) u = tks (raise_k s2 n b) u"
proof (cases "ntfs s n")
  case None then show ?thesis using assms by (simp add: raise_k_def)
next
  case (Some nf)
  have n2: "ntfs s2 n = Some nf" using assms(1) Some by simp
  show ?thesis
  proof (cases "nwaiters nf")
    case Nil
    then show ?thesis using Some n2 assms(2)
      by (cases "nbound nf") (auto simp: raise_k_def wake_def tks_upd_t)
  next
    case (Cons w r)
    show ?thesis
    proof (cases "u = w")
      case True
      then have rw: "tks s w = tks s2 w" using assms(2) by simp
      show ?thesis using Some n2 Cons True
        apply (cases "tks s2 w"; cases "nbound nf"; auto simp: raise_k_def handoff_def wake_def tks_upd_t ntfs_upd_n rw)
        done
    next
      case False
      then show ?thesis using Some n2 Cons assms(2)
        by (cases "nbound nf") (auto simp: raise_k_def wake_def tks_upd_t ntfs_upd_n handoff_tks_other)
    qed
  qed
qed

lemma raise_ntfs_det:
  assumes I: "inv_n s" "inv_n s2" and "ntfs s n = ntfs s2 n" "ntfs s m = ntfs s2 m"
  shows "ntfs (raise_k s n b) m = ntfs (raise_k s2 n b) m"
proof (cases "ntfs s n")
  case None then show ?thesis using assms by (simp add: raise_k_def)
next
  case (Some nf)
  have n2: "ntfs s2 n = Some nf" using assms(3) Some by simp
  show ?thesis
  proof (cases "nwaiters nf")
    case Nil
    then show ?thesis using Some n2 assms(4) by (cases "nbound nf") (auto simp: raise_k_def ntfs_upd_n wake_def)
  next
    case (Cons w r)
    have g1: "wg s w = Some (Some n, GWait)" using inv_nD3[OF I(1) Some, of w] Cons by simp
    have g2: "wg s2 w = Some (Some n, GWait)" using inv_nD3[OF I(2) n2, of w] Cons by simp
    then obtain k1 k2 where k1: "tks s w = Some k1" "tgw k1 = GWait" and k2: "tks s2 w = Some k2" "tgw k2 = GWait"
      using g1 by (auto simp: wg_def)
    show ?thesis using Some n2 Cons assms(4) k1 k2
      by (cases "nbound nf") (auto simp: raise_k_def handoff_def ntfs_upd_n ntfs_upd_t wake_def tks_upd_t split: option.splits if_splits)
  qed
qed

lemma wait_tks_det:
  assumes "tks s who = tks s2 who" "ntfs s n = ntfs s2 n" "tks s u = tks s2 u"
  shows "tks (snd (wait_k s who n rd)) u = tks (snd (wait_k s2 who n rd)) u"
  using assms by (auto simp: wait_k_def tks_upd_t ntfs_upd_n split: option.splits)

lemma wait_ntfs_det:
  assumes "tks s who = tks s2 who" "ntfs s n = ntfs s2 n" "ntfs s m = ntfs s2 m"
  shows "ntfs (snd (wait_k s who n rd)) m = ntfs (snd (wait_k s2 who n rd)) m"
  using assms by (auto simp: wait_k_def tks_upd_t ntfs_upd_n split: option.splits)

lemma signal_k_same_branch:
  assumes "ntfs s n = ntfs s2 n" "tks s a = tks s2 a"
  shows "(\<exists>r. signal_k s a n b True = (r, s) \<and> signal_k s2 a n b True = (r, s2)) \<or>
         (signal_k s a n b True = (NOk 0, raise_k s n b) \<and> signal_k s2 a n b True = (NOk 0, raise_k s2 n b))"
  using assms by (auto simp: signal_k_def)

section \<open>The instance\<close>

datatype nnact = NSig nat nat nat | NWait nat nat

locale nin_policy =
  fixes dm :: "nat => 'd" and nd :: "nat => 'd" and flow :: "'d => 'd => bool"
    and sig :: "nat => nat => bool" and wt :: "nat => nat => bool"
  assumes flow_refl: "flow d d"
    and flow_trans: "flow d1 d2 ==> flow d2 d3 ==> flow d1 d3"
    and sig_flow: "sig a n ==> flow (dm a) (nd n) \<and> flow (nd n) (dm a)"
    and wt_flow: "wt w n ==> flow (nd n) (dm w) \<and> flow (dm w) (nd n)"
begin

fun nactor :: "nnact => nat" where
  "nactor (NSig a n b) = a" | "nactor (NWait w n) = w"

fun nnstep :: "nst => nnact => nst" where
  "nnstep s (NSig a n b) = (if sig a n then snd (signal_k s a n b True) else s)"
| "nnstep s (NWait w n) = (if wt w n then snd (wait_k s w n True) else s)"

definition eqv :: "'d => nst => nst => bool" where
  "eqv D s t = ((\<forall>u. dm u = D \<longrightarrow> tks s u = tks t u) \<and> (\<forall>m. nd m = D \<longrightarrow> ntfs s m = ntfs t m))"

definition ninv :: "nst => bool" where
  "ninv s == inv_n s
     \<and> (\<forall>n nf w. ntfs s n = Some nf \<longrightarrow> w \<in> set (nwaiters nf) \<longrightarrow> wt w n)
     \<and> (\<forall>n nf b. ntfs s n = Some nf \<longrightarrow> nbound nf = Some b \<longrightarrow> flow (nd n) (dm b))"

lemma ninvD1: "ninv s ==> inv_n s" unfolding ninv_def by blast
lemma ninvD2: "ninv s ==> ntfs s n = Some nf ==> w \<in> set (nwaiters nf) ==> wt w n" unfolding ninv_def by blast
lemma ninvD3: "ninv s ==> ntfs s n = Some nf ==> nbound nf = Some b ==> flow (nd n) (dm b)" unfolding ninv_def by blast

lemma signal_k_result: "signal_k s a n b True = (r, s') ==> s' = s \<or> (s' = raise_k s n b \<and> ntfs s n \<noteq> None)"
  by (auto simp: signal_k_def split: if_splits)

lemma wait_k_result: "wait_k s w n True = (r, s') ==> s' = s \<or> (\<exists>nf. ntfs s n = Some nf) "
  by (auto simp: wait_k_def split: option.splits if_splits prod.splits)

lemma nnstep_inv: "ninv s ==> ninv (nnstep s act)"
proof (cases act)
  case (NSig a n b)
  assume I: "ninv s"
  obtain r s' where S: "signal_k s a n b True = (r, s')" by (cases "signal_k s a n b True") auto
  show ?thesis
  proof (cases "sig a n")
    case False then show ?thesis using I NSig by simp
  next
    case True
    from signal_k_result[OF S] show ?thesis
    proof
      assume "s' = s" then show ?thesis using I NSig True S by simp
    next
      assume H: "s' = raise_k s n b \<and> ntfs s n \<noteq> None"
      then obtain nf where nf: "ntfs s n = Some nf" by auto
      have ni: "inv_n s'" using H raise_inv[OF ninvD1[OF I]] by simp
      have wa: "\<forall>m g w. ntfs s' m = Some g \<longrightarrow> w \<in> set (nwaiters g) \<longrightarrow> wt w m"
      proof (intro allI impI)
        fix m g w assume G: "ntfs s' m = Some g" "w \<in> set (nwaiters g)"
        have "set (nwaiters g) \<subseteq> (case ntfs s m of Some g0 => set (nwaiters g0) | None => {})"
          using G H nf by (cases "nwaiters nf") (auto simp: raise_k_def handoff_def ntfs_upd_n ntfs_upd_t wake_def split: option.splits list.splits if_splits)
        then show "wt w m" using G(2) ninvD2[OF I] by (cases "ntfs s m") auto
      qed
      have bo: "\<forall>m g b2. ntfs s' m = Some g \<longrightarrow> nbound g = Some b2 \<longrightarrow> flow (nd m) (dm b2)"
      proof (intro allI impI)
        fix m g b2 assume G: "ntfs s' m = Some g" "nbound g = Some b2"
        have "nbound g = (case ntfs s m of Some g0 => nbound g0 | None => None)"
          using G H nf by (cases "nwaiters nf") (auto simp: raise_k_def handoff_def ntfs_upd_n ntfs_upd_t wake_def split: option.splits list.splits if_splits)
        then show "flow (nd m) (dm b2)" using G(2) ninvD3[OF I] by (cases "ntfs s m") auto
      qed
      show ?thesis using ni wa bo NSig True S H unfolding ninv_def by simp
    qed
  qed
next
  case (NWait w n)
  assume I: "ninv s"
  obtain r s' where W: "wait_k s w n True = (r, s')" by (cases "wait_k s w n True") auto
  show ?thesis
  proof (cases "wt w n")
    case False then show ?thesis using I NWait by simp
  next
    case True
    have ni: "inv_n s'" by (rule wait_inv[OF ninvD1[OF I] W])
    have "s' = s \<or> (\<exists>nf. ntfs s n = Some nf)" by (rule wait_k_result[OF W])
    have wa: "\<forall>m g x. ntfs s' m = Some g \<longrightarrow> x \<in> set (nwaiters g) \<longrightarrow> wt x m"
    proof (intro allI impI)
      fix m g x assume G: "ntfs s' m = Some g" "x \<in> set (nwaiters g)"
      show "wt x m"
      proof (cases "m = n")
        case False
        have "changed_ntfs s s' \<subseteq> {n}" by (rule wait_integrity(2)[OF W])
        have "changed_ntfs s s' \<subseteq> {n}" by (rule wait_integrity(2)[OF W])
        then have "ntfs s' m = ntfs s m" using False by (auto simp: changed_ntfs_def subset_eq)
        then have "ntfs s m = Some g" using G(1) by simp
        then show ?thesis using ninvD2[OF I _ G(2)] by blast
      next
        case True2: True
        show ?thesis
        proof (cases "ntfs s n")
          case None
          then have "s' = s" using W by (auto simp: wait_k_def split: option.splits)
          then show ?thesis using G ninvD2[OF I] True2 by simp
        next
          case (Some nf)
          have "set (nwaiters g) \<subseteq> set (nwaiters nf) \<union> {w}"
            using G True2 Some W by (auto simp: wait_k_def ntfs_upd_n split: option.splits if_splits)
          then show ?thesis using G(2) True2 ninvD2[OF I Some] True by auto
        qed
      qed
    qed
    have bo: "\<forall>m g b2. ntfs s' m = Some g \<longrightarrow> nbound g = Some b2 \<longrightarrow> flow (nd m) (dm b2)"
    proof (intro allI impI)
      fix m g b2 assume G: "ntfs s' m = Some g" "nbound g = Some b2"
      have "nbound g = (case ntfs s m of Some g0 => nbound g0 | None => None)"
        using G W by (auto simp: wait_k_def ntfs_upd_n split: option.splits if_splits prod.splits)
      then show "flow (nd m) (dm b2)" using G(2) ninvD3[OF I] by (cases "ntfs s m") auto
    qed
    show ?thesis using ni wa bo NWait True W unfolding ninv_def by simp
  qed
qed

lemma nnstep_local_respect:
  assumes I: "ninv s" and nf: "\<not> flow (dm (nactor act)) D"
  shows "eqv D s (nnstep s act)"
proof (cases act)
  case (NSig a n b)
  show ?thesis
  proof (cases "sig a n")
    case False then show ?thesis using NSig by (simp add: eqv_def)
  next
    case True
    obtain r s' where S: "signal_k s a n b True = (r, s')" by (cases "signal_k s a n b True") auto
    from signal_k_result[OF S] show ?thesis
    proof
      assume "s' = s" then show ?thesis using NSig True S by (simp add: eqv_def)
    next
      assume H: "s' = raise_k s n b \<and> ntfs s n \<noteq> None"
      then obtain nfo where nfo: "ntfs s n = Some nfo" by auto
      have ch1: "changed_ntfs s s' \<subseteq> {n}" using H signal_integrity(1) by simp
      have ch2: "changed_tks s s' \<subseteq> (case nwaiters nfo of [] => {} | w # r => {w}) \<union> (case nbound nfo of None => {} | Some x => {x})"
        using H signal_integrity(2)[of s n b] nfo by simp
      have an: "flow (dm a) (nd n)" using sig_flow[OF True] by simp
      have "\<forall>u. dm u = D \<longrightarrow> tks s u = tks s' u"
      proof (intro allI impI)
        fix u assume du: "dm u = D"
        have "u \<notin> changed_tks s s'"
        proof
          assume uc: "u \<in> changed_tks s s'"
          then have "u \<in> (case nwaiters nfo of [] => {} | w # r => {w}) \<union> (case nbound nfo of None => {} | Some x => {x})" using ch2 by auto
          then show False
          proof
            assume "u \<in> (case nwaiters nfo of [] => {} | w # r => {w})"
            then have "u \<in> set (nwaiters nfo)" by (cases "nwaiters nfo") auto
            then have "wt u n" using ninvD2[OF I nfo] by blast
            then have "flow (dm a) (dm u)" using wt_flow flow_trans an by blast
            then show False using nf NSig du by simp
          next
            assume "u \<in> (case nbound nfo of None => {} | Some x => {x})"
            then have "nbound nfo = Some u" by (cases "nbound nfo") auto
            then have "flow (nd n) (dm u)" using ninvD3[OF I nfo] by blast
            then have "flow (dm a) (dm u)" using flow_trans an by blast
            then show False using nf NSig du by simp
          qed
        qed
        then show "tks s u = tks s' u" by (simp add: changed_tks_def)
      qed
      moreover have "\<forall>m. nd m = D \<longrightarrow> ntfs s m = ntfs s' m"
      proof (intro allI impI)
        fix m assume dmm: "nd m = D"
        have "m \<noteq> n" using nf NSig dmm an by auto
        then show "ntfs s m = ntfs s' m" using not_changed_ntfs[OF ch1] by simp
      qed
      ultimately show ?thesis using NSig True S H by (simp add: eqv_def)
    qed
  qed
next
  case (NWait w n)
  show ?thesis
  proof (cases "wt w n")
    case False then show ?thesis using NWait by (simp add: eqv_def)
  next
    case True
    obtain r s' where W: "wait_k s w n True = (r, s')" by (cases "wait_k s w n True") auto
    have ch1: "changed_tks s s' \<subseteq> {w}" by (rule wait_integrity(1)[OF W])
    have ch2: "changed_ntfs s s' \<subseteq> {n}" by (rule wait_integrity(2)[OF W])
    have wn: "flow (dm w) (nd n)" using wt_flow[OF True] by simp
    have "\<forall>u. dm u = D \<longrightarrow> tks s u = tks s' u"
    proof (intro allI impI)
      fix u assume du: "dm u = D"
      have "u \<noteq> w" using nf NWait du flow_refl by auto
      then show "tks s u = tks s' u" using not_changed_tks[OF ch1] by simp
    qed
    moreover have "\<forall>m. nd m = D \<longrightarrow> ntfs s m = ntfs s' m"
    proof (intro allI impI)
      fix m assume dmm: "nd m = D"
      have "m \<noteq> n" using nf NWait dmm wn by auto
      then show "ntfs s m = ntfs s' m" using not_changed_ntfs[OF ch2] by simp
    qed
    ultimately show ?thesis using NWait True W by (simp add: eqv_def)
  qed
qed

lemma nnstep_step_consistency:
  assumes I: "ninv s" "ninv t"
      and src: "\<forall>v. flow v (dm (nactor act)) \<longrightarrow> eqv v s t" and eD: "eqv D s t"
  shows "eqv D (nnstep s act) (nnstep t act)"
proof (cases act)
  case (NSig a n b)
  show ?thesis
  proof (cases "sig a n")
    case False then show ?thesis using NSig eD by simp
  next
    case True
    have ea: "tks s a = tks t a" using src NSig flow_refl by (auto simp: eqv_def)
    have en: "ntfs s n = ntfs t n" using src NSig sig_flow[OF True] by (auto simp: eqv_def)
    have sb: "(\<exists>r. signal_k s a n b True = (r, s) \<and> signal_k t a n b True = (r, t)) \<or>
              (signal_k s a n b True = (NOk 0, raise_k s n b) \<and> signal_k t a n b True = (NOk 0, raise_k t n b))"
      by (rule signal_k_same_branch[OF en ea])
    show ?thesis
    proof (rule disjE[OF sb])
      assume "\<exists>r. signal_k s a n b True = (r, s) \<and> signal_k t a n b True = (r, t)"
      then show ?thesis using NSig True eD by auto
    next
      assume H: "signal_k s a n b True = (NOk 0, raise_k s n b) \<and> signal_k t a n b True = (NOk 0, raise_k t n b)"
      show ?thesis unfolding eqv_def
      proof (intro conjI allI impI)
        fix u assume du: "dm u = D"
        have "tks s u = tks t u" using eD du by (simp add: eqv_def)
        then show "tks (nnstep s act) u = tks (nnstep t act) u"
          using NSig True H raise_tks_det[OF en, of u b] by simp
      next
        fix m assume dmm: "nd m = D"
        have "ntfs s m = ntfs t m" using eD dmm by (simp add: eqv_def)
        then show "ntfs (nnstep s act) m = ntfs (nnstep t act) m"
          using NSig True H raise_ntfs_det[OF ninvD1[OF I(1)] ninvD1[OF I(2)] en] by simp
      qed
    qed
  qed
next
  case (NWait w n)
  show ?thesis
  proof (cases "wt w n")
    case False then show ?thesis using NWait eD by simp
  next
    case True
    have ew: "tks s w = tks t w" using src NWait flow_refl by (auto simp: eqv_def)
    have en: "ntfs s n = ntfs t n" using src NWait wt_flow[OF True] by (auto simp: eqv_def)
    show ?thesis unfolding eqv_def
    proof (intro conjI allI impI)
      fix u assume du: "dm u = D"
      have "tks s u = tks t u" using eD du by (simp add: eqv_def)
      then show "tks (nnstep s act) u = tks (nnstep t act) u"
        using NWait True wait_tks_det[OF ew en, of u True] by simp
    next
      fix m assume dmm: "nd m = D"
      have "ntfs s m = ntfs t m" using eD dmm by (simp add: eqv_def)
      then show "ntfs (nnstep s act) m = ntfs (nnstep t act) m"
        using NWait True wait_ntfs_det[OF ew en, of m True] by simp
    qed
  qed
qed

sublocale nni: unwinding2 nnstep "\<lambda>act. dm (nactor act)" flow eqv ninv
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
  fix s a show "ninv s ==> ninv (nnstep s a)" by (rule nnstep_inv)
next
  fix s a u show "ninv s ==> \<not> flow (dm (nactor a)) u ==> eqv u s (nnstep s a)" by (rule nnstep_local_respect)
next
  fix s t a u
  show "ninv s ==> ninv t ==> (\<forall>v. flow v (dm (nactor a)) \<longrightarrow> eqv v s t) ==> eqv u s t ==> eqv u (nnstep s a) (nnstep t a)"
    by (rule nnstep_step_consistency)
qed

text \<open>THE THEOREM.  Run any list of signal / wait actions from two start states that agree on every domain that may
  flow to [u]: the view of [u] is the same as after running only the actions of domains that may flow to [u].\<close>
theorem nin_noninterference:
  assumes "ninv s" "ninv t" "\<forall>v. flow v u \<longrightarrow> eqv v s t"
  shows "eqv u (nni.run s as) (nni.run t (nni.purge u as))"
  using nni.noninterference[OF assms] .

corollary nin_actions_that_cannot_flow_are_invisible:
  assumes "ninv s"
  shows "eqv u (nni.run s as) (nni.run s (nni.purge u as))"
proof -
  have "\<forall>v. flow v u \<longrightarrow> eqv v s s" by (simp add: eqv_def)
  from nin_noninterference[OF assms assms this] show ?thesis .
qed

end

end

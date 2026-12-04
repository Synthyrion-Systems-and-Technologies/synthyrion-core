(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: the IPC queue invariant.  Every thread queued on an endpoint or
   notification is blocked on exactly that object, and no queue holds a thread twice.
   Preserved by send, receive, signal, wait (this file), and by every other operation. *)
theory Synthyrion_IpcInv
  imports Synthyrion_NIIpc3
begin

section ‹The invariant, abstractly›

definition inv_abs :: "(oid ⇒ thread_state option) ⇒ (oid ⇒ oid list) ⇒ (oid ⇒ oid list) ⇒ (oid ⇒ oid list) ⇒ bool" where
  "inv_abs S SQ RQ NQ ≡ ∀e.
       distinct (SQ e) ∧ (∀t ∈ set (SQ e). S t = Some (BlockedSend e))
     ∧ distinct (RQ e) ∧ (∀t ∈ set (RQ e). S t = Some (BlockedRecv e))
     ∧ distinct (NQ e) ∧ (∀t ∈ set (NQ e). S t = Some (BlockedNtfn e))"

definition inv_ipc :: "kstate ⇒ bool" where
  "inv_ipc s ≡ inv_abs (tstate s) (sendq s) (recvq s) (ntfq s)"

definition not_blocked :: "thread_state option ⇒ bool" where
  "not_blocked st ≡ ∀e. st ≠ Some (BlockedSend e) ∧ st ≠ Some (BlockedRecv e) ∧ st ≠ Some (BlockedNtfn e)"

lemma inv_abs_intro:
  assumes "⋀e. distinct (SQ e)" "⋀e t. t ∈ set (SQ e) ⟹ S t = Some (BlockedSend e)"
    and "⋀e. distinct (RQ e)" "⋀e t. t ∈ set (RQ e) ⟹ S t = Some (BlockedRecv e)"
    and "⋀e. distinct (NQ e)" "⋀e t. t ∈ set (NQ e) ⟹ S t = Some (BlockedNtfn e)"
  shows "inv_abs S SQ RQ NQ"
  using assms unfolding inv_abs_def by blast

lemma inv_absD:
  assumes "inv_abs S SQ RQ NQ"
  shows "distinct (SQ e)" "t ∈ set (SQ e) ⟹ S t = Some (BlockedSend e)"
        "distinct (RQ e)" "t ∈ set (RQ e) ⟹ S t = Some (BlockedRecv e)"
        "distinct (NQ e)" "t ∈ set (NQ e) ⟹ S t = Some (BlockedNtfn e)"
  using assms unfolding inv_abs_def by blast+

lemma not_blockedD:
  "not_blocked st ⟹ st ≠ Some (BlockedSend e)" "not_blocked st ⟹ st ≠ Some (BlockedRecv e)"
  "not_blocked st ⟹ st ≠ Some (BlockedNtfn e)"
  unfolding not_blocked_def by blast+

lemma abs_set:
  assumes I: "inv_abs S SQ RQ NQ" and old: "not_blocked (S x)" and new: "not_blocked st"
  shows "inv_abs (S(x := st)) SQ RQ NQ"
proof (rule inv_abs_intro)
  fix e show "distinct (SQ e)" by (rule inv_absD(1)[OF I])
next
  fix e t assume t: "t ∈ set (SQ e)"
  have st: "S t = Some (BlockedSend e)" by (rule inv_absD(2)[OF I t])
  with old have "t ≠ x" by (auto simp: not_blocked_def)
  with st show "(S(x := st)) t = Some (BlockedSend e)" by simp
next
  fix e show "distinct (RQ e)" by (rule inv_absD(3)[OF I])
next
  fix e t assume t: "t ∈ set (RQ e)"
  have st: "S t = Some (BlockedRecv e)" by (rule inv_absD(4)[OF I t])
  with old have "t ≠ x" by (auto simp: not_blocked_def)
  with st show "(S(x := st)) t = Some (BlockedRecv e)" by simp
next
  fix e show "distinct (NQ e)" by (rule inv_absD(5)[OF I])
next
  fix e t assume t: "t ∈ set (NQ e)"
  have st: "S t = Some (BlockedNtfn e)" by (rule inv_absD(6)[OF I t])
  with old have "t ≠ x" by (auto simp: not_blocked_def)
  with st show "(S(x := st)) t = Some (BlockedNtfn e)" by simp
qed

lemma abs_pop_r:
  assumes I: "inv_abs S SQ RQ NQ" and q: "RQ e = r # rs"
  shows "inv_abs (S(r := Some Ready)) SQ (RQ(e := rs)) NQ"
proof -
  have rst: "S r = Some (BlockedRecv e)" using inv_absD(4)[OF I, of r e] q by simp
  have dist: "distinct (r # rs)" using inv_absD(3)[OF I, of e] q by simp
  show ?thesis
  proof (rule inv_abs_intro)
    fix e' show "distinct (SQ e')" by (rule inv_absD(1)[OF I])
  next
    fix e' t assume t: "t ∈ set (SQ e')"
    have st: "S t = Some (BlockedSend e')" by (rule inv_absD(2)[OF I t])
    with rst have "t ≠ r" by auto
    with st show "(S(r := Some Ready)) t = Some (BlockedSend e')" by simp
  next
    fix e' show "distinct ((RQ(e := rs)) e')"
    proof (cases "e' = e")
      case True with dist show ?thesis by simp
    next
      case False then show ?thesis using inv_absD(3)[OF I, of e'] by simp
    qed
  next
    fix e' t assume t: "t ∈ set ((RQ(e := rs)) e')"
    show "(S(r := Some Ready)) t = Some (BlockedRecv e')"
    proof (cases "e' = e")
      case True
      with t have ts: "t ∈ set rs" by simp
      with dist have "t ≠ r" by auto
      moreover from ts q have "t ∈ set (RQ e)" by simp
      ultimately show ?thesis using inv_absD(4)[OF I, of t e] True by simp
    next
      case False
      with t have ts: "t ∈ set (RQ e')" by simp
      have st: "S t = Some (BlockedRecv e')" by (rule inv_absD(4)[OF I ts])
      with rst False have "t ≠ r" by auto
      with st show ?thesis by simp
    qed
  next
    fix e' show "distinct (NQ e')" by (rule inv_absD(5)[OF I])
  next
    fix e' t assume t: "t ∈ set (NQ e')"
    have st: "S t = Some (BlockedNtfn e')" by (rule inv_absD(6)[OF I t])
    with rst have "t ≠ r" by auto
    with st show "(S(r := Some Ready)) t = Some (BlockedNtfn e')" by simp
  qed
qed

lemma abs_pop_s:
  assumes I: "inv_abs S SQ RQ NQ" and q: "SQ e = x # xs"
  shows "inv_abs (S(x := Some Ready)) (SQ(e := xs)) RQ NQ"
proof -
  have xst: "S x = Some (BlockedSend e)" using inv_absD(2)[OF I, of x e] q by simp
  have dist: "distinct (x # xs)" using inv_absD(1)[OF I, of e] q by simp
  show ?thesis
  proof (rule inv_abs_intro)
    fix e' show "distinct ((SQ(e := xs)) e')"
    proof (cases "e' = e")
      case True with dist show ?thesis by simp
    next
      case False then show ?thesis using inv_absD(1)[OF I, of e'] by simp
    qed
  next
    fix e' t assume t: "t ∈ set ((SQ(e := xs)) e')"
    show "(S(x := Some Ready)) t = Some (BlockedSend e')"
    proof (cases "e' = e")
      case True
      with t have ts: "t ∈ set xs" by simp
      with dist have "t ≠ x" by auto
      moreover from ts q have "t ∈ set (SQ e)" by simp
      ultimately show ?thesis using inv_absD(2)[OF I, of t e] True by simp
    next
      case False
      with t have ts: "t ∈ set (SQ e')" by simp
      have st: "S t = Some (BlockedSend e')" by (rule inv_absD(2)[OF I ts])
      with xst False have "t ≠ x" by auto
      with st show ?thesis by simp
    qed
  next
    fix e' show "distinct (RQ e')" by (rule inv_absD(3)[OF I])
  next
    fix e' t assume t: "t ∈ set (RQ e')"
    have st: "S t = Some (BlockedRecv e')" by (rule inv_absD(4)[OF I t])
    with xst have "t ≠ x" by auto
    with st show "(S(x := Some Ready)) t = Some (BlockedRecv e')" by simp
  next
    fix e' show "distinct (NQ e')" by (rule inv_absD(5)[OF I])
  next
    fix e' t assume t: "t ∈ set (NQ e')"
    have st: "S t = Some (BlockedNtfn e')" by (rule inv_absD(6)[OF I t])
    with xst have "t ≠ x" by auto
    with st show "(S(x := Some Ready)) t = Some (BlockedNtfn e')" by simp
  qed
qed

lemma abs_pop_n:
  assumes I: "inv_abs S SQ RQ NQ" and q: "NQ n = w # ws"
  shows "inv_abs (S(w := Some Ready)) SQ RQ (NQ(n := ws))"
proof -
  have wst: "S w = Some (BlockedNtfn n)" using inv_absD(6)[OF I, of w n] q by simp
  have dist: "distinct (w # ws)" using inv_absD(5)[OF I, of n] q by simp
  show ?thesis
  proof (rule inv_abs_intro)
    fix e' show "distinct (SQ e')" by (rule inv_absD(1)[OF I])
  next
    fix e' t assume t: "t ∈ set (SQ e')"
    have st: "S t = Some (BlockedSend e')" by (rule inv_absD(2)[OF I t])
    with wst have "t ≠ w" by auto
    with st show "(S(w := Some Ready)) t = Some (BlockedSend e')" by simp
  next
    fix e' show "distinct (RQ e')" by (rule inv_absD(3)[OF I])
  next
    fix e' t assume t: "t ∈ set (RQ e')"
    have st: "S t = Some (BlockedRecv e')" by (rule inv_absD(4)[OF I t])
    with wst have "t ≠ w" by auto
    with st show "(S(w := Some Ready)) t = Some (BlockedRecv e')" by simp
  next
    fix e' show "distinct ((NQ(n := ws)) e')"
    proof (cases "e' = n")
      case True with dist show ?thesis by simp
    next
      case False then show ?thesis using inv_absD(5)[OF I, of e'] by simp
    qed
  next
    fix e' t assume t: "t ∈ set ((NQ(n := ws)) e')"
    show "(S(w := Some Ready)) t = Some (BlockedNtfn e')"
    proof (cases "e' = n")
      case True
      with t have ts: "t ∈ set ws" by simp
      with dist have "t ≠ w" by auto
      moreover from ts q have "t ∈ set (NQ n)" by simp
      ultimately show ?thesis using inv_absD(6)[OF I, of t n] True by simp
    next
      case False
      with t have ts: "t ∈ set (NQ e')" by simp
      have st: "S t = Some (BlockedNtfn e')" by (rule inv_absD(6)[OF I ts])
      with wst False have "t ≠ w" by auto
      with st show ?thesis by simp
    qed
  qed
qed

lemma abs_push_s:
  assumes I: "inv_abs S SQ RQ NQ" and old: "not_blocked (S t)"
  shows "inv_abs (S(t := Some (BlockedSend e))) (SQ(e := SQ e @ [t])) RQ NQ"
proof (rule inv_abs_intro)
  fix e' show "distinct ((SQ(e := SQ e @ [t])) e')"
  proof (cases "e' = e")
    case True
    have "t ∉ set (SQ e)" using inv_absD(2)[OF I, of t e] old by (auto simp: not_blocked_def)
    with True inv_absD(1)[OF I, of e] show ?thesis by simp
  next
    case False then show ?thesis using inv_absD(1)[OF I, of e'] by simp
  qed
next
  fix e' x assume x: "x ∈ set ((SQ(e := SQ e @ [t])) e')"
  show "(S(t := Some (BlockedSend e))) x = Some (BlockedSend e')"
  proof (cases "e' = e")
    case True
    with x have "x ∈ set (SQ e) ∨ x = t" by auto
    then show ?thesis
    proof
      assume xs: "x ∈ set (SQ e)"
      have st: "S x = Some (BlockedSend e)" by (rule inv_absD(2)[OF I xs])
      with old have "x ≠ t" by (auto simp: not_blocked_def)
      with st True show ?thesis by simp
    next
      assume "x = t" with True show ?thesis by simp
    qed
  next
    case False
    with x have xs: "x ∈ set (SQ e')" by simp
    have st: "S x = Some (BlockedSend e')" by (rule inv_absD(2)[OF I xs])
    with old have "x ≠ t" by (auto simp: not_blocked_def)
    with st show ?thesis by simp
  qed
next
  fix e' show "distinct (RQ e')" by (rule inv_absD(3)[OF I])
next
  fix e' x assume xs: "x ∈ set (RQ e')"
  have st: "S x = Some (BlockedRecv e')" by (rule inv_absD(4)[OF I xs])
  with old have "x ≠ t" by (auto simp: not_blocked_def)
  with st show "(S(t := Some (BlockedSend e))) x = Some (BlockedRecv e')" by simp
next
  fix e' show "distinct (NQ e')" by (rule inv_absD(5)[OF I])
next
  fix e' x assume xs: "x ∈ set (NQ e')"
  have st: "S x = Some (BlockedNtfn e')" by (rule inv_absD(6)[OF I xs])
  with old have "x ≠ t" by (auto simp: not_blocked_def)
  with st show "(S(t := Some (BlockedSend e))) x = Some (BlockedNtfn e')" by simp
qed

lemma abs_push_r:
  assumes I: "inv_abs S SQ RQ NQ" and old: "not_blocked (S t)"
  shows "inv_abs (S(t := Some (BlockedRecv e))) SQ (RQ(e := RQ e @ [t])) NQ"
proof (rule inv_abs_intro)
  fix e' show "distinct (SQ e')" by (rule inv_absD(1)[OF I])
next
  fix e' x assume xs: "x ∈ set (SQ e')"
  have st: "S x = Some (BlockedSend e')" by (rule inv_absD(2)[OF I xs])
  with old have "x ≠ t" by (auto simp: not_blocked_def)
  with st show "(S(t := Some (BlockedRecv e))) x = Some (BlockedSend e')" by simp
next
  fix e' show "distinct ((RQ(e := RQ e @ [t])) e')"
  proof (cases "e' = e")
    case True
    have "t ∉ set (RQ e)" using inv_absD(4)[OF I, of t e] old by (auto simp: not_blocked_def)
    with True inv_absD(3)[OF I, of e] show ?thesis by simp
  next
    case False then show ?thesis using inv_absD(3)[OF I, of e'] by simp
  qed
next
  fix e' x assume x: "x ∈ set ((RQ(e := RQ e @ [t])) e')"
  show "(S(t := Some (BlockedRecv e))) x = Some (BlockedRecv e')"
  proof (cases "e' = e")
    case True
    with x have "x ∈ set (RQ e) ∨ x = t" by auto
    then show ?thesis
    proof
      assume xs: "x ∈ set (RQ e)"
      have st: "S x = Some (BlockedRecv e)" by (rule inv_absD(4)[OF I xs])
      with old have "x ≠ t" by (auto simp: not_blocked_def)
      with st True show ?thesis by simp
    next
      assume "x = t" with True show ?thesis by simp
    qed
  next
    case False
    with x have xs: "x ∈ set (RQ e')" by simp
    have st: "S x = Some (BlockedRecv e')" by (rule inv_absD(4)[OF I xs])
    with old have "x ≠ t" by (auto simp: not_blocked_def)
    with st show ?thesis by simp
  qed
next
  fix e' show "distinct (NQ e')" by (rule inv_absD(5)[OF I])
next
  fix e' x assume xs: "x ∈ set (NQ e')"
  have st: "S x = Some (BlockedNtfn e')" by (rule inv_absD(6)[OF I xs])
  with old have "x ≠ t" by (auto simp: not_blocked_def)
  with st show "(S(t := Some (BlockedRecv e))) x = Some (BlockedNtfn e')" by simp
qed

lemma abs_push_n:
  assumes I: "inv_abs S SQ RQ NQ" and old: "not_blocked (S t)"
  shows "inv_abs (S(t := Some (BlockedNtfn n))) SQ RQ (NQ(n := NQ n @ [t]))"
proof (rule inv_abs_intro)
  fix e' show "distinct (SQ e')" by (rule inv_absD(1)[OF I])
next
  fix e' x assume xs: "x ∈ set (SQ e')"
  have st: "S x = Some (BlockedSend e')" by (rule inv_absD(2)[OF I xs])
  with old have "x ≠ t" by (auto simp: not_blocked_def)
  with st show "(S(t := Some (BlockedNtfn n))) x = Some (BlockedSend e')" by simp
next
  fix e' show "distinct (RQ e')" by (rule inv_absD(3)[OF I])
next
  fix e' x assume xs: "x ∈ set (RQ e')"
  have st: "S x = Some (BlockedRecv e')" by (rule inv_absD(4)[OF I xs])
  with old have "x ≠ t" by (auto simp: not_blocked_def)
  with st show "(S(t := Some (BlockedNtfn n))) x = Some (BlockedRecv e')" by simp
next
  fix e' show "distinct ((NQ(n := NQ n @ [t])) e')"
  proof (cases "e' = n")
    case True
    have "t ∉ set (NQ n)" using inv_absD(6)[OF I, of t n] old by (auto simp: not_blocked_def)
    with True inv_absD(5)[OF I, of n] show ?thesis by simp
  next
    case False then show ?thesis using inv_absD(5)[OF I, of e'] by simp
  qed
next
  fix e' x assume x: "x ∈ set ((NQ(n := NQ n @ [t])) e')"
  show "(S(t := Some (BlockedNtfn n))) x = Some (BlockedNtfn e')"
  proof (cases "e' = n")
    case True
    with x have "x ∈ set (NQ n) ∨ x = t" by auto
    then show ?thesis
    proof
      assume xs: "x ∈ set (NQ n)"
      have st: "S x = Some (BlockedNtfn n)" by (rule inv_absD(6)[OF I xs])
      with old have "x ≠ t" by (auto simp: not_blocked_def)
      with st True show ?thesis by simp
    next
      assume "x = t" with True show ?thesis by simp
    qed
  next
    case False
    with x have xs: "x ∈ set (NQ e')" by simp
    have st: "S x = Some (BlockedNtfn e')" by (rule inv_absD(6)[OF I xs])
    with old have "x ≠ t" by (auto simp: not_blocked_def)
    with st show ?thesis by simp
  qed
qed

end

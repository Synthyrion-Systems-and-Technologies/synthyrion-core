(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, PROOF-CSPACE unit 1: authority never grows down the derivation tree.

   inv_mono: every edge of the capability derivation tree (CDT) joins a child capability to a
   parent capability such that the child is "at most" the parent: same object, rights only
   shrink, a non-zero badge is inherited unchanged (badge-once).  The one exception is the
   edge from an untyped capability to the capability for an object retyped out of it.

   Strength: UNBOUNDED (all kernel states, all lengths of execution), SPEC-LEVEL (the abstract
   specification of Synthyrion_State / Synthyrion_Cap; no link to the Rust code here). *)
theory Synthyrion_CapMono
  imports Synthyrion_Chain
begin

section ‹The "at most" order on capabilities›

fun cap_le :: "cap ⇒ cap ⇒ bool" where
  "cap_le (EndpointCap o1 b1 r1) (EndpointCap o2 b2 r2) = (o1 = o2 ∧ r1 ⊆ r2 ∧ (b1 = b2 ∨ b2 = 0))"
| "cap_le (NotificationCap o1 b1 r1) (NotificationCap o2 b2 r2) = (o1 = o2 ∧ r1 ⊆ r2 ∧ (b1 = b2 ∨ b2 = 0))"
| "cap_le (CNodeCap a) (CNodeCap b) = (a = b)"
| "cap_le (ThreadCap a) (ThreadCap b) = (a = b)"
| "cap_le (VcpuCap a) (VcpuCap b) = (a = b)"
| "cap_le (IrqHandlerCap a) (IrqHandlerCap b) = (a = b)"
| "cap_le IrqControlCap IrqControlCap = True"
| "cap_le DomainCap DomainCap = True"
| "cap_le _ _ = False"

definition is_ut :: "cap ⇒ bool" where
  "is_ut c ≡ ∃b sz fr. c = UntypedCap b sz fr"

lemma is_ut_simps [simp]:
  "is_ut (UntypedCap b sz fr)" "¬ is_ut NullCap" "¬ is_ut (EndpointCap p b r)"
  "¬ is_ut (NotificationCap p b r)" "¬ is_ut (CNodeCap p)" "¬ is_ut (ThreadCap p)"
  "¬ is_ut (VcpuCap p)" "¬ is_ut (IrqHandlerCap i)" "¬ is_ut IrqControlCap" "¬ is_ut DomainCap"
  by (simp_all add: is_ut_def)

lemma cap_le_untyped_child [simp]: "¬ cap_le (UntypedCap b sz fr) p"
  by (cases p) simp_all

lemma cap_le_null_child [simp]: "¬ cap_le NullCap p"
  by (cases p) simp_all

lemma cap_le_untyped_parent [simp]: "¬ cap_le c (UntypedCap b sz fr)"
  by (cases c) simp_all

lemma cap_le_trans: "cap_le a b ⟹ cap_le b c ⟹ cap_le a c"
  by (cases a; cases b; cases c) auto

lemma cap_le_not_ut_child: "cap_le c p ⟹ ¬ is_ut c"
  by (cases c) simp_all

definition edge_ok :: "cap ⇒ cap ⇒ bool" where
  "edge_ok p c ≡ is_ut p ∨ cap_le c p"

lemma derive_cap_le: "derive_cap c rs b = Some c' ⟹ cap_le c' c"
  unfolding derive_cap_def by (cases c) (auto split: if_splits option.splits)

section ‹The invariant›

definition inv_mono :: "kstate ⇒ bool" where
  "inv_mono s ≡ ∀c p. cdt s c = Some p ⟶ edge_ok (caps s p) (caps s c)"

lemma inv_monoD: "inv_mono s ⟹ cdt s c = Some p ⟹ edge_ok (caps s p) (caps s c)"
  unfolding inv_mono_def by blast

lemma inv_mono_boot: "cdt s = (λ_. None) ⟹ inv_mono s"
  unfolding inv_mono_def by simp

lemma edge_ok_ut_child: "edge_ok p (UntypedCap b sz fr) ⟹ is_ut p"
  unfolding edge_ok_def by simp

lemma inv_mono_same_shape: "inv_mono s ⟹ same_shape s s' ⟹ inv_mono s'"
  unfolding inv_mono_def same_shape_def by simp

section ‹Preservation by the capability operations›

lemma slot_ne_of_cdt:
  assumes I: "inv_caps s" and "cdt s x = Some p"
  shows "caps s x ≠ NullCap" "caps s p ≠ NullCap"
  using inv_capsD(2)[OF I assms(2)] by blast+

lemma cdt_irrefl:
  assumes I: "inv_caps s" and "cdt s x = Some p" shows "x ≠ p"
proof
  assume e: "x = p"
  from inv_capsD(1)[OF I] obtain d :: "slot ⇒ nat" where dd: "⋀c q. cdt s c = Some q ⟹ d q < d c"
    by blast
  from dd[OF assms(2)] e show False by simp
qed

definition mono_gen :: "(slot ⇒ cap) ⇒ (slot ⇒ slot option) ⇒ bool" where
  "mono_gen c t ≡ ∀x p. t x = Some p ⟶ edge_ok (c p) (c x)"

lemma inv_mono_upd [simp]: "inv_mono (s⦇ caps := c, cdt := t ⦈) = mono_gen c t"
  unfolding inv_mono_def mono_gen_def by simp

lemma inv_mono_derive:
  assumes I: "inv_caps s" and M: "inv_mono s" and op: "cap_derive_op s src dst rs b = Some s'"
  shows "inv_mono s'"
proof -
  from op obtain c where emp: "empty_slot s dst" and dv: "derive_cap (caps s src) rs b = Some c"
    and s': "s' = s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst := Some src) ⦈"
    unfolding cap_derive_op_def by (auto split: if_splits option.splits)
  have dn: "caps s dst = NullCap" using emp by (simp add: empty_slot_def)
  have sn: "caps s src ≠ NullCap" using derive_cap_src_not_null[OF dv] .
  have ne: "src ≠ dst" using dn sn by auto
  have le: "cap_le c (caps s src)" by (rule derive_cap_le[OF dv])
  have "mono_gen ((caps s)(dst := c)) ((cdt s)(dst := Some src))"
    unfolding mono_gen_def
  proof (intro allI impI)
    fix x p assume h: "((cdt s)(dst := Some src)) x = Some p"
    show "edge_ok (((caps s)(dst := c)) p) (((caps s)(dst := c)) x)"
    proof (cases "x = dst")
      case True
      with h have "p = src" by simp
      with True le ne show ?thesis by (simp add: edge_ok_def)
    next
      case False
      with h have h0: "cdt s x = Some p" by simp
      from slot_ne_of_cdt(2)[OF I h0] dn have "p ≠ dst" by auto
      with False inv_monoD[OF M h0] show ?thesis by simp
    qed
  qed
  then show ?thesis using s' by simp
qed

lemma inv_mono_move:
  assumes I: "inv_caps s" and M: "inv_mono s" and op: "cap_move_op s src dst = Some s'"
  shows "inv_mono s'"
proof -
  from op have emp: "empty_slot s dst" and sn: "caps s src ≠ NullCap"
    and s': "s' = s⦇ caps := (caps s)(dst := caps s src, src := NullCap),
                cdt := (λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x)) ⦈"
    unfolding cap_move_op_def by (auto split: if_splits)
  have dn: "caps s dst = NullCap" using emp by (simp add: empty_slot_def)
  have ne: "src ≠ dst" using dn sn by auto
  let ?c' = "(caps s)(dst := caps s src, src := NullCap)"
  let ?t' = "(λx. if x = src then None
                          else map_option (λy. if y = src then dst else y)
                                 (if x = dst then cdt s src else cdt s x))"
  have "mono_gen ?c' ?t'"
    unfolding mono_gen_def
  proof (intro allI impI)
    fix x p assume h: "?t' x = Some p"
    then have xs: "x ≠ src" by (auto split: if_splits)
    from h xs have h2: "map_option (λy. if y = src then dst else y) (if x = dst then cdt s src else cdt s x) = Some p"
      by simp
    obtain q where hq: "(if x = dst then cdt s src else cdt s x) = Some q"
      and pq: "p = (if q = src then dst else q)"
      using h2 by (cases "if x = dst then cdt s src else cdt s x") simp_all
    define x0 where "x0 = (if x = dst then src else x)"
    have e0': "cdt s x0 = Some q" using hq by (auto simp: x0_def split: if_splits)
    have cx0: "?c' x = caps s x0" using xs ne by (auto simp: x0_def)
    from inv_monoD[OF M e0'] have em: "edge_ok (caps s q) (caps s x0)" .
    from slot_ne_of_cdt(2)[OF I e0'] dn have qd: "q ≠ dst" by auto
    show "edge_ok (?c' p) (?c' x)"
    proof (cases "q = src")
      case True
      with pq have pd: "p = dst" by simp
      have "x0 ≠ q" using cdt_irrefl[OF I e0'] by blast
      with True have x0s: "x0 ≠ src" by simp
      then have "x ≠ dst" by (auto simp: x0_def split: if_splits)
      with True pd em cx0 ne xs show ?thesis by simp
    next
      case False
      with pq have pq': "p = q" by simp
      from False qd have "?c' q = caps s q" by simp
      with pq' em cx0 show ?thesis by simp
    qed
  qed
  then show ?thesis using s' by simp
qed

lemma inv_mono_delete:
  assumes I: "inv_caps s" and M: "inv_mono s" and op: "cap_delete_op s sl = Some s'"
  shows "inv_mono s'"
proof -
  from op have s': "s' = s⦇ caps := (caps s)(sl := NullCap),
                cdt := (λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p)) ⦈"
    unfolding cap_delete_op_def by (auto split: if_splits)
  let ?c' = "(caps s)(sl := NullCap)"
  let ?t' = "(λx. if x = sl then None
                          else (case cdt s x of None ⇒ None
                                | Some p ⇒ if p = sl then cdt s sl else Some p))"
  have "mono_gen ?c' ?t'"
    unfolding mono_gen_def
  proof (intro allI impI)
    fix x p assume h: "?t' x = Some p"
    then have xs: "x ≠ sl" by (auto split: if_splits)
    from h xs obtain q where hq: "cdt s x = Some q"
      by (auto split: if_splits option.splits)
    show "edge_ok (?c' p) (?c' x)"
    proof (cases "q = sl")
      case True
      with h xs hq have hp: "cdt s sl = Some p" by simp
      have e1: "edge_ok (caps s sl) (caps s x)" using inv_monoD[OF M hq] True by simp
      have e2: "edge_ok (caps s p) (caps s sl)" using inv_monoD[OF M hp] .
      have ps: "p ≠ sl" using cdt_irrefl[OF I hp] by auto
      have "edge_ok (caps s p) (caps s x)"
        using e1 e2 unfolding edge_ok_def by (auto dest: cap_le_trans cap_le_not_ut_child)
      then show ?thesis using xs ps by simp
    next
      case False
      with h xs hq have hp: "p = q" by simp
      with False xs inv_monoD[OF M hq] show ?thesis by simp
    qed
  qed
  then show ?thesis using s' by simp
qed

lemma descendants_closed:
  "cdt s x = Some p ⟹ p ∈ descendants s sl ⟹ x ∈ descendants s sl"
proof -
  assume a: "cdt s x = Some p" and b: "p ∈ descendants s sl"
  from a have "(x, p) ∈ cdt_rel s" by (simp add: cdt_rel_def)
  moreover from b have "(p, sl) ∈ (cdt_rel s)^+" by (simp add: descendants_def)
  ultimately have "(x, sl) ∈ (cdt_rel s)^+" by (rule trancl_into_trancl2)
  then show "x ∈ descendants s sl" by (simp add: descendants_def)
qed

lemma inv_mono_revoke:
  assumes M: "inv_mono s" and op: "cap_revoke_op s sl = Some s'"
  shows "inv_mono s'"
proof -
  from op have s': "s' = s⦇ caps := (λx. if x ∈ descendants s sl then NullCap else caps s x),
                cdt := (λx. if x ∈ descendants s sl then None else cdt s x) ⦈"
    unfolding cap_revoke_op_def by (auto split: if_splits)
  have "mono_gen (λx. if x ∈ descendants s sl then NullCap else caps s x)
                 (λx. if x ∈ descendants s sl then None else cdt s x)"
    unfolding mono_gen_def
  proof (intro allI impI)
    fix x p assume h: "(if x ∈ descendants s sl then None else cdt s x) = Some p"
    then have xd: "x ∉ descendants s sl" and h0: "cdt s x = Some p" by (auto split: if_splits)
    with descendants_closed have pd: "p ∉ descendants s sl" by blast
    show "edge_ok (if p ∈ descendants s sl then NullCap else caps s p)
                  (if x ∈ descendants s sl then NullCap else caps s x)"
      using xd pd inv_monoD[OF M h0] by simp
  qed
  then show ?thesis using s' by simp
qed

lemma inv_mono_retype:
  assumes I: "inv_caps s" and M: "inv_mono s" and op: "retype_op s us dst ty = Some s'"
  shows "inv_mono s'"
proof -
  from op obtain b sz fr where
    usc: "caps s us = UntypedCap b sz fr" and emp: "empty_slot s dst"
    and s': "s' = (new_obj s (b + fr) ty)⦇
                    caps := (caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty),
                    cdt := (cdt s)(dst ↦ us) ⦈"
    unfolding retype_op_def by (auto split: cap.splits if_splits)
  have dn: "caps s dst = NullCap" using emp by (simp add: empty_slot_def)
  have ne: "us ≠ dst" using usc dn by auto
  let ?c' = "(caps s)(us := UntypedCap b sz (fr + otype_size ty), dst := new_cap (b + fr) ty)"
  have "mono_gen ?c' ((cdt s)(dst ↦ us))"
    unfolding mono_gen_def
  proof (intro allI impI)
    fix x p assume h: "((cdt s)(dst ↦ us)) x = Some p"
    show "edge_ok (?c' p) (?c' x)"
    proof (cases "x = dst")
      case True
      with h have "p = us" by simp
      with True ne show ?thesis by (simp add: edge_ok_def)
    next
      case xnd: False
      with h have h0: "cdt s x = Some p" by simp
      from slot_ne_of_cdt(2)[OF I h0] dn have pd: "p ≠ dst" by auto
      note em = inv_monoD[OF M h0]
      show ?thesis
      proof (cases "p = us")
        case True then show ?thesis using pd xnd by (simp add: edge_ok_def)
      next
        case pnu: False
        show ?thesis
        proof (cases "x = us")
          case True
          with usc em have "is_ut (caps s p)" by (auto simp: edge_ok_def)
          then show ?thesis using True pnu pd ne by (simp add: edge_ok_def)
        next
          case xnu: False
          with em pnu pd xnd ne show ?thesis by simp
        qed
      qed
    qed
  qed
  then show ?thesis using s' by simp
qed

section ‹Every user operation preserves inv_mono, hence every execution›

theorem step_inv_mono:
  assumes I: "inv_caps s" and M: "inv_mono s" and op: "step s t oper = Some s'"
  shows "inv_mono s'"
proof (cases oper)
  case (OpCopy src dst rs b)
  with op have "cap_derive_op s src dst rs b = Some s'" using step_forms(9) by blast
  then show ?thesis by (rule inv_mono_derive[OF I M])
next
  case (OpMove src dst)
  with op have "cap_move_op s src dst = Some s'" using step_forms(10) by blast
  then show ?thesis by (rule inv_mono_move[OF I M])
next
  case (OpDelete sl)
  with op have "cap_delete_op s sl = Some s'" using step_forms(11) by blast
  then show ?thesis by (rule inv_mono_delete[OF I M])
next
  case (OpRevoke sl)
  with op have "cap_revoke_op s sl = Some s'" using step_forms(12) by blast
  then show ?thesis by (rule inv_mono_revoke[OF M])
next
  case (OpRetype us dst ty)
  with op have "retype_op s us dst ty = Some s'" using step_forms(13) by blast
  then show ?thesis by (rule inv_mono_retype[OF I M])
next
  case (OpSend sl m)
  with op obtain e bd r where "send_op s t e bd m = Some s'" using step_forms(1) by blast
  then show ?thesis by (rule inv_mono_same_shape[OF M send_shape])
next
  case (OpRecv sl)
  with op obtain e bd r where "recv_op s t e = Some s'" using step_forms(2) by blast
  then show ?thesis by (rule inv_mono_same_shape[OF M recv_shape])
next
  case (OpSignal sl)
  with op obtain n bd r where "signal_op s n bd = Some s'" using step_forms(3) by blast
  then show ?thesis by (rule inv_mono_same_shape[OF M signal_shape])
next
  case (OpWait sl)
  with op obtain n bd r where "wait_op s t n = Some s'" using step_forms(4) by blast
  then show ?thesis by (rule inv_mono_same_shape[OF M wait_shape])
next
  case (OpSetPrio sl p)
  with op obtain tt where "set_prio_op s t tt p = Some s'" using step_forms(5) by blast
  then show ?thesis by (rule inv_mono_same_shape[OF M prio_shape])
next
  case (OpRestart sl)
  with op obtain tt where "restart_op s tt = Some s'" using step_forms(6) by blast
  then show ?thesis by (rule inv_mono_same_shape[OF M restart_shape])
next
  case (OpFault f)
  with op have "fault_op s t f = Some s'" using step_forms(14) by blast
  then show ?thesis by (rule inv_mono_same_shape[OF M fault_shape])
next
  case (OpIrqHandler hs i ns)
  with op obtain n bd r where "irq_set_handler_op s i n = Some s'" using step_forms(7) by blast
  then show ?thesis by (rule inv_mono_same_shape[OF M irq_shape])
next
  case (OpVcpuBind vs ts)
  with op obtain v tt where "vcpu_bind_op s v tt = Some s'" using step_forms(8) by blast
  then show ?thesis by (rule inv_mono_same_shape[OF M vcpu_shape])
qed

theorem executions_keep_inv_mono:
  assumes I: "inv_caps s0" and M: "inv_mono s0" and r: "reachable G s0 s"
  shows "inv_caps s ∧ inv_mono s"
  using r
proof induction
  case r_init then show ?case using I M by blast
next
  case (r_step s t oper s')
  from r_step.IH have i: "inv_caps s" and m: "inv_mono s" by blast+
  from step_inv_caps[OF i r_step.hyps(3)] step_inv_mono[OF i m r_step.hyps(3)] show ?case by blast
qed

theorem boot_executions_keep_inv_mono:
  assumes wf: "cd_wf d" and r: "reachable G (init_state d) s"
  shows "inv_caps s ∧ inv_mono s"
proof (rule executions_keep_inv_mono[OF init_inv_caps[OF wf] _ r])
  show "inv_mono (init_state d)" by (rule inv_mono_boot) (simp add: init_state_def)
qed

section ‹Consequences: authority containment and badge-once›

text ‹Anything below a non-untyped capability in the derivation tree is at most that capability.›
theorem descendant_le_ancestor:
  assumes M: "inv_mono s" and t: "(c, a) ∈ (cdt_rel s)^+"
  shows "is_ut (caps s a) ∨ cap_le (caps s c) (caps s a)"
  using t
proof (induction rule: trancl_induct)
  case (base y)
  then show ?case using inv_monoD[OF M] by (simp add: cdt_rel_def edge_ok_def)
next
  case (step y z)
  from step.hyps(2) have e: "edge_ok (caps s z) (caps s y)"
    using inv_monoD[OF M] by (simp add: cdt_rel_def)
  show ?case
  proof (cases "is_ut (caps s z)")
    case True then show ?thesis by simp
  next
    case False
    with e have le: "cap_le (caps s y) (caps s z)" by (simp add: edge_ok_def)
    from le cap_le_not_ut_child have "¬ is_ut (caps s y)" by blast
    with step.IH have "cap_le (caps s c) (caps s y)" by blast
    from cap_le_trans[OF this le] show ?thesis by blast
  qed
qed

corollary endpoint_descendant:
  assumes M: "inv_mono s" and t: "(c, a) ∈ (cdt_rel s)^+" and ca: "caps s a = EndpointCap p bd r"
  shows "∃bd' r'. caps s c = EndpointCap p bd' r' ∧ r' ⊆ r ∧ (bd' = bd ∨ bd = 0)"
  using descendant_le_ancestor[OF M t] ca by (cases "caps s c") auto

corollary notification_descendant:
  assumes M: "inv_mono s" and t: "(c, a) ∈ (cdt_rel s)^+" and ca: "caps s a = NotificationCap p bd r"
  shows "∃bd' r'. caps s c = NotificationCap p bd' r' ∧ r' ⊆ r ∧ (bd' = bd ∨ bd = 0)"
  using descendant_le_ancestor[OF M t] ca by (cases "caps s c") auto

text ‹Badge-once: a capability that carries a badge passes exactly that badge to every descendant;
  only an unbadged capability lets a descendant pick one.›
corollary badge_once:
  assumes M: "inv_mono s" and t: "(c, a) ∈ (cdt_rel s)^+" and ca: "caps s a = EndpointCap p bd r" and nz: "bd ≠ 0"
  shows "∃r'. caps s c = EndpointCap p bd r'"
  using endpoint_descendant[OF M t ca] nz by blast

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core abstract specification, part 5: scheduling.
   Three tiers (SCHED-PRIO-1): RT > strict priority (0..255, higher wins, round robin
   among equals) > stride (lowest pass wins).  The domain schedule is static
   (partition scheduler): it never reads any other kernel state; this is what the
   A6 non-interference theorem uses.  Scheduling is a relation: the spec says what a
   correct choice is, not how ties are broken. *)
theory Synthyrion_Sched
  imports Synthyrion_Retype
begin

section ‹Runnable threads and the choice order›

definition runnable :: "kstate ⇒ oid ⇒ bool" where
  "runnable s t ≡ ∃tc. tcbs s t = Some tc ∧ (tcb_state tc = Ready ∨ tcb_state tc = Running)"

fun tier :: "sched_class ⇒ nat" where
  "tier RtClass = 2" | "tier StrictClass = 1" | "tier StrideClass = 0"

text ‹better a b: thread a may be chosen in preference to (or tie with) b.›
definition better :: "tcb ⇒ tcb ⇒ bool" where
  "better a b ≡ tier (tcb_class b) < tier (tcb_class a)
              ∨ (tcb_class a = tcb_class b ∧
                 (case tcb_class a of StrideClass ⇒ tcb_pass a ≤ tcb_pass b
                                    | _ ⇒ tcb_prio b ≤ tcb_prio a))"

lemma better_refl: "better a a"
  by (cases "tcb_class a") (simp_all add: better_def)

section ‹Domain schedule›

definition dom_advance :: "kstate ⇒ kstate" where
  "dom_advance s ≡
     if dom_sched s = [] then s
     else if 1 < dom_left s then s⦇ dom_left := dom_left s - 1 ⦈
     else (let i = (dom_idx s + 1) mod length (dom_sched s)
           in s⦇ dom_idx := i, cur_dom := fst (dom_sched s ! i), dom_left := snd (dom_sched s ! i) ⦈)"

section ‹The thread choice›

definition set_state :: "kstate ⇒ oid ⇒ thread_state ⇒ kstate" where
  "set_state s t st ≡ (case tcbs s t of
        None ⇒ s
      | Some tc ⇒ s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_state := st ⦈) ⦈)"

definition tstate :: "kstate ⇒ oid ⇒ thread_state option" where
  "tstate s t ≡ map_option tcb_state (tcbs s t)"

definition yield :: "kstate ⇒ kstate" where
  "yield s ≡ if tstate s (cur s) = Some Running then set_state s (cur s) Ready else s"

definition charge :: "kstate ⇒ oid ⇒ kstate" where
  "charge s t ≡ (case tcbs s t of
        None ⇒ s
      | Some tc ⇒ if tcb_class tc = StrideClass
                  then s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_pass := tcb_pass tc + 1 ⦈) ⦈ else s)"

text ‹sched_choice s t: t is a correct choice in the current domain: it is runnable, in
  the current domain, and no runnable thread of the current domain is strictly preferred.›
definition sched_choice :: "kstate ⇒ oid ⇒ bool" where
  "sched_choice s t ≡ ∃tc. tcbs s t = Some tc ∧ runnable s t ∧ tcb_dom tc = cur_dom s
      ∧ (∀t' tc'. tcbs s t' = Some tc' ⟶ runnable s t' ⟶ tcb_dom tc' = cur_dom s ⟶ better tc tc')"

definition sched_step :: "kstate ⇒ kstate ⇒ bool" where
  "sched_step s s' ≡ ∃t. sched_choice s t ∧
      s' = (charge (set_state (yield s) t Running) t)⦇ cur := t ⦈"

lemma tstate_set_state: "tstate (set_state s r st) x = (if x = r ∧ tstate s r ≠ None then Some st else tstate s x)"
  by (cases "tcbs s r") (auto simp: tstate_def set_state_def)
lemma tstate_charge: "tstate (charge s r) x = tstate s x"
  by (cases "tcbs s r") (auto simp: tstate_def charge_def split: if_splits)
lemma cur_charge [simp]: "cur (charge s r) = cur s"
  by (cases "tcbs s r") (auto simp: charge_def split: if_splits)
lemma cur_set_state [simp]: "cur (set_state s r st) = cur s"
  by (cases "tcbs s r") (auto simp: set_state_def)
lemma tstate_yield: "tstate (yield s) x = (if x = cur s ∧ tstate s x = Some Running then Some Ready else tstate s x)"
  by (auto simp: yield_def tstate_set_state)

section ‹Scheduler invariant›

text ‹At most the current thread is Running.›
definition inv_sched :: "kstate ⇒ bool" where
  "inv_sched s ≡ ∀t. tstate s t = Some Running ⟶ t = cur s"

lemma sched_step_inv:
  assumes "inv_sched s" "sched_step s s'"
  shows "inv_sched s'"
proof -
  from assms(2) obtain t where s': "s' = (charge (set_state (yield s) t Running) t)⦇ cur := t ⦈"
    unfolding sched_step_def by blast
  show ?thesis
    unfolding inv_sched_def s'
  proof (intro allI impI)
    fix x assume h: "tstate (charge (set_state (yield s) t Running) t⦇ cur := t ⦈) x = Some Running"
    have "tstate (charge (set_state (yield s) t Running) t) x = Some Running"
      using h by (simp add: tstate_def)
    then have "tstate (set_state (yield s) t Running) x = Some Running" by (simp add: tstate_charge)
    then show "x = cur (charge (set_state (yield s) t Running) t⦇ cur := t ⦈)"
    proof (cases "x = t")
      case True then show ?thesis by simp
    next
      case False
      assume "tstate (set_state (yield s) t Running) x = Some Running"
      with False have "tstate (yield s) x = Some Running" by (simp add: tstate_set_state)
      then have "tstate s x = Some Running" by (auto simp: tstate_yield split: if_splits)
      moreover from ‹tstate (yield s) x = Some Running› have "x ≠ cur s ∨ tstate s x ≠ Some Running"
        by (auto simp: tstate_yield split: if_splits)
      ultimately show ?thesis using assms(1) unfolding inv_sched_def by blast
    qed
  qed
qed

section ‹Priority theorem (SCHED-PRIO-1)›

text ‹If the scheduler picks t, no runnable thread of the same domain is in a strictly higher
  tier, and among strict-priority threads none has a higher priority.›
theorem sched_respects_priority:
  assumes ch: "sched_choice s t"
    and tc: "tcbs s t = Some tc" and tc': "tcbs s t' = Some tc'"
    and r': "runnable s t'" and d': "tcb_dom tc' = cur_dom s"
  shows "tier (tcb_class tc') ≤ tier (tcb_class tc)"
    and "tcb_class tc = StrictClass ⟹ tcb_class tc' = StrictClass ⟹ tcb_prio tc' ≤ tcb_prio tc"
    and "tcb_class tc = RtClass ⟹ tcb_class tc' = RtClass ⟹ tcb_prio tc' ≤ tcb_prio tc"
proof -
  from ch tc have b: "better tc tc'" using r' d' tc' unfolding sched_choice_def by auto
  from b show "tier (tcb_class tc') ≤ tier (tcb_class tc)"
    unfolding better_def by (cases "tcb_class tc"; cases "tcb_class tc'") auto
  from b show "tcb_class tc = StrictClass ⟹ tcb_class tc' = StrictClass ⟹ tcb_prio tc' ≤ tcb_prio tc"
    unfolding better_def by auto
  from b show "tcb_class tc = RtClass ⟹ tcb_class tc' = RtClass ⟹ tcb_prio tc' ≤ tcb_prio tc"
    unfolding better_def by auto
qed

text ‹Maximum controlled priority: a thread can set another thread's priority only up to its own MCP.›
definition set_prio_op :: "kstate ⇒ oid ⇒ oid ⇒ nat ⇒ kstate option" where
  "set_prio_op s actor t p ≡
     (case (tcbs s actor, tcbs s t) of
        (Some a, Some tc) ⇒
          if p ≤ tcb_mcp a ∧ p ≤ 255
          then Some (s⦇ tcbs := (tcbs s)(t ↦ tc⦇ tcb_prio := p ⦈) ⦈)
          else None
      | _ ⇒ None)"

theorem set_prio_bounded:
  "set_prio_op s actor t p = Some s' ⟹ ∃a tc'. tcbs s actor = Some a ∧ tcbs s' t = Some tc' ∧ tcb_prio tc' ≤ tcb_mcp a ∧ tcb_prio tc' ≤ 255"
  by (cases "tcbs s actor"; cases "tcbs s t") (auto simp: set_prio_op_def split: if_splits)

end

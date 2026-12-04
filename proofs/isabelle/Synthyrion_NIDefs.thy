(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: the kernel instance of non-interference -- definitions.
   System under analysis: the domain scheduler (Tick), the thread scheduler (Sched) and
   asynchronous signals (Signal), over the abstract kernel state of Synthyrion_State.
   Domains are policy labels plus the kernel (None).  Information may flow from label a to
   label b along the edges of the authority graph (`fe`), transitively (`lflow`). *)
theory Synthyrion_NIDefs
  imports Synthyrion_RushbyInv Synthyrion_Chain
begin

section ‹Information flow between labels›

text ‹a -> b if a has any authority over b (a may write b) or b has a read-like authority over a.
  Endpoints and notification waits are treated as two-way (a receiver also changes the object).›
definition fe :: "aag ⇒ nat ⇒ nat ⇒ bool" where
  "fe G a b ≡ pol G a b ≠ {} ∨ pol G b a ∩ {Control, SyncSend, Receive, Wait} ≠ {}"

definition lflow :: "aag ⇒ nat ⇒ nat ⇒ bool" where
  "lflow G a b ≡ (fe G)^** a b"

lemma lflow_refl [simp, intro]: "lflow G a a" by (simp add: lflow_def)
lemma lflow_trans: "lflow G a b ⟹ lflow G b c ⟹ lflow G a c"
  unfolding lflow_def by (rule rtranclp_trans)
lemma lflow_step: "fe G a b ⟹ lflow G a b" unfolding lflow_def by blast

lemma fe_back_control: "Control ∈ pol G b a ⟹ fe G a b" by (auto simp: fe_def)
lemma fe_fwd: "pol G a b ≠ {} ⟹ fe G a b" by (simp add: fe_def)
lemma lflow_back_control: "Control ∈ pol G b a ⟹ lflow G a b" by (simp add: lflow_step fe_back_control)
lemma lflow_fwd: "pol G a b ≠ {} ⟹ lflow G a b" by (simp add: lflow_step fe_fwd)

text ‹The kernel (scheduler tick) is a domain that flows to everyone.›
definition dflow :: "aag ⇒ nat option ⇒ nat option ⇒ bool" where
  "dflow G d1 d2 ≡ d1 = None ∨ (∃a b. d1 = Some a ∧ d2 = Some b ∧ lflow G a b)"

lemma dflow_refl: "dflow G d d"
  unfolding dflow_def by (cases d) auto
lemma dflow_trans: "dflow G d1 d2 ⟹ dflow G d2 d3 ⟹ dflow G d1 d3"
  unfolding dflow_def using lflow_trans by blast

section ‹Views›

definition cur_view :: "aag ⇒ oid ⇒ nat ⇒ kstate ⇒ oid option" where
  "cur_view G idl u s ≡ if lflow G (lab G (cur s)) u ∧ cur s ≠ idl then Some (cur s) else None"

definition sched_pos :: "kstate ⇒ kstate ⇒ bool" where
  "sched_pos s t ≡ dom_sched s = dom_sched t ∧ dom_idx s = dom_idx t ∧ dom_left s = dom_left t
                  ∧ cur_dom s = cur_dom t"

definition ni_eq :: "aag ⇒ oid ⇒ nat ⇒ kstate ⇒ kstate ⇒ bool" where
  "ni_eq G idl u s t ≡ sched_pos s t
     ∧ cur_view G idl u s = cur_view G idl u t
     ∧ (∀x. lflow G (lab G x) u ⟶ tcbs s x = tcbs t x ∧ eps s x = eps t x ∧ ntfns s x = ntfns t x
                                   ∧ cnodes s x = cnodes t x ∧ vcpus s x = vcpus t x)
     ∧ (∀sl. lflow G (lab G (fst sl)) u ⟶ caps s sl = caps t sl ∧ cdt s sl = cdt t sl)
     ∧ (∀i. lflow G (ilab G i) u ⟶ irq_ntfn s i = irq_ntfn t i ∧ irq_state s i = irq_state t i)"

definition ni_equiv :: "aag ⇒ oid ⇒ nat option ⇒ kstate ⇒ kstate ⇒ bool" where
  "ni_equiv G idl d s t ≡ (case d of None ⇒ sched_pos s t | Some u ⇒ ni_eq G idl u s t)"

lemma ni_eq_refl: "ni_eq G idl u s s" by (simp add: ni_eq_def sched_pos_def)
lemma ni_eq_sym: "ni_eq G idl u s t ⟹ ni_eq G idl u t s"
  unfolding ni_eq_def sched_pos_def by metis
lemma ni_eq_trans: "ni_eq G idl u s t ⟹ ni_eq G idl u t r ⟹ ni_eq G idl u s r"
  unfolding ni_eq_def sched_pos_def by metis

lemma ni_equiv_refl: "ni_equiv G idl d s s"
  by (cases d) (simp_all add: ni_equiv_def ni_eq_refl sched_pos_def)
lemma ni_equiv_sym: "ni_equiv G idl d s t ⟹ ni_equiv G idl d t s"
  by (cases d) (auto simp: ni_equiv_def sched_pos_def intro: ni_eq_sym)
lemma ni_equiv_trans: "ni_equiv G idl d s t ⟹ ni_equiv G idl d t r ⟹ ni_equiv G idl d s r"
  by (cases d) (auto simp: ni_equiv_def sched_pos_def intro: ni_eq_trans)

lemma ni_equiv_sched_pos: "ni_equiv G idl d s t ⟹ sched_pos s t"
  by (cases d) (auto simp: ni_equiv_def ni_eq_def)

section ‹The invariant and the actions›

definition ni_inv :: "aag ⇒ oid ⇒ kstate ⇒ bool" where
  "ni_inv G idl s ≡ inv_caps s ∧ pas_refined G s
       ∧ (∀t tc. tcbs s t = Some tc ⟶ tcb_dom tc = lab G t)
       ∧ (cur s = idl ∨ lab G (cur s) = cur_dom s)
       ∧ tcbs s idl = None"

datatype niact = NTick | NSched oid | NSignal oid slot | NSend oid slot nat | NRecv oid slot | NWait oid slot

definition sched_apply :: "kstate ⇒ oid ⇒ kstate" where
  "sched_apply s t ≡ (charge (set_state (yield s) t Running) t)⦇ cur := t ⦈"

text ‹At a domain switch the kernel yields the outgoing thread and parks `cur` on the idle thread.›
definition ni_tick :: "oid ⇒ kstate ⇒ kstate" where
  "ni_tick idl s ≡ (let s1 = dom_advance s in
       if cur_dom s1 ≠ cur_dom s then (yield s1)⦇ cur := idl ⦈ else s1)"

definition ni_step :: "aag ⇒ oid ⇒ kstate ⇒ niact ⇒ kstate" where
  "ni_step G idl s a ≡ (case a of
       NTick ⇒ ni_tick idl s
     | NSched t ⇒ if lab G t = cur_dom s ∧ sched_choice s t then sched_apply s t else s
     | NSignal t sl ⇒ if lab G t = cur_dom s
                      then (case step s t (OpSignal sl) of Some s' ⇒ s' | None ⇒ s) else s
     | NSend t sl m ⇒ if lab G t = cur_dom s
                      then (case step s t (OpSend sl m) of Some s' ⇒ s' | None ⇒ s) else s
     | NRecv t sl ⇒ if lab G t = cur_dom s
                      then (case step s t (OpRecv sl) of Some s' ⇒ s' | None ⇒ s) else s
     | NWait t sl ⇒ if lab G t = cur_dom s
                      then (case step s t (OpWait sl) of Some s' ⇒ s' | None ⇒ s) else s)"

definition ni_dom :: "aag ⇒ niact ⇒ nat option" where
  "ni_dom G a ≡ (case a of NTick ⇒ None | NSched t ⇒ Some (lab G t) | NSignal t sl ⇒ Some (lab G t)
                  | NSend t sl m ⇒ Some (lab G t) | NRecv t sl ⇒ Some (lab G t) | NWait t sl ⇒ Some (lab G t))"

lemma ni_eq_intro:
  assumes sp: "sched_pos s s'" and cv: "cur_view G idl u s = cur_view G idl u s'"
    and h1: "⋀x. lflow G (lab G x) u ⟹ tcbs s x = tcbs s' x"
    and h2: "⋀x. lflow G (lab G x) u ⟹ eps s x = eps s' x"
    and h3: "⋀x. lflow G (lab G x) u ⟹ ntfns s x = ntfns s' x"
    and h4: "⋀x. lflow G (lab G x) u ⟹ cnodes s x = cnodes s' x"
    and h5: "⋀x. lflow G (lab G x) u ⟹ vcpus s x = vcpus s' x"
    and h6: "⋀sl. lflow G (lab G (fst sl)) u ⟹ caps s sl = caps s' sl"
    and h7: "⋀sl. lflow G (lab G (fst sl)) u ⟹ cdt s sl = cdt s' sl"
    and h8: "⋀i. lflow G (ilab G i) u ⟹ irq_ntfn s i = irq_ntfn s' i"
    and h9: "⋀i. lflow G (ilab G i) u ⟹ irq_state s i = irq_state s' i"
  shows "ni_eq G idl u s s'"
  unfolding ni_eq_def using sp cv h1 h2 h3 h4 h5 h6 h7 h8 h9 by blast

lemma ni_eqD:
  assumes "ni_eq G idl u s s'"
  shows "sched_pos s s'" "cur_view G idl u s = cur_view G idl u s'"
    and "lflow G (lab G x) u ⟹ tcbs s x = tcbs s' x" "lflow G (lab G x) u ⟹ eps s x = eps s' x"
    and "lflow G (lab G x) u ⟹ ntfns s x = ntfns s' x" "lflow G (lab G x) u ⟹ cnodes s x = cnodes s' x"
    and "lflow G (lab G x) u ⟹ vcpus s x = vcpus s' x"
    and "lflow G (lab G (fst sl)) u ⟹ caps s sl = caps s' sl" "lflow G (lab G (fst sl)) u ⟹ cdt s sl = cdt s' sl"
    and "lflow G (ilab G i) u ⟹ irq_ntfn s i = irq_ntfn s' i" "lflow G (ilab G i) u ⟹ irq_state s i = irq_state s' i"
  using assms unfolding ni_eq_def by blast+

end

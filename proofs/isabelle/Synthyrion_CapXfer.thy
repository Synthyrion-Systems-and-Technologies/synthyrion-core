(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, PROOF-CSPACE unit 5: capability transfer through IPC (grant).

   The abstract spec of Synthyrion_Ipc carries no capabilities in messages (ISABELLE_PROGRESS "NOT
   modelled: capability transfer in IPC messages").  This theory adds the transfer as a spec-level
   operation `cap_transfer_op`, defined over the capability model only:

     the sender names the endpoint capability it sends through (`epslot`), the capability it
     transfers (`src`) and the receiver's empty slot (`dst`).  It succeeds only if the endpoint
     capability carries the Grant right; the receiver gets an EXACT COPY (same object, same rights,
     same badge) recorded as a child of `src` in the derivation tree.  A transfer never rebadges,
     never adds rights, and never transfers an untyped capability.

   It is NOT yet one of the 14 operations of `Synthyrion_Step.step` (wiring it into send/receive would
   change every theorem about `step`; that is a separate unit, disclosed).  What is proved is that
   the operation, as defined, preserves inv_caps and inv_mono (hence badge-once and authority
   containment for transferred capabilities) and is guarded by Grant.

   Strength: UNBOUNDED, SPEC-LEVEL. *)
theory Synthyrion_CapXfer
  imports Synthyrion_CapMove
begin

definition cap_rights :: "cap ⇒ right set" where
  "cap_rights c ≡ (case c of EndpointCap _ _ r ⇒ r | NotificationCap _ _ r ⇒ r | _ ⇒ {})"

definition cap_transfer_op :: "kstate ⇒ slot ⇒ slot ⇒ slot ⇒ kstate option" where
  "cap_transfer_op s epslot src dst ≡
     (case caps s epslot of
        EndpointCap _ _ r ⇒
          if Grant ∈ r then cap_derive_op s src dst (cap_rights (caps s src)) None else None
      | _ ⇒ None)"

lemma transfer_derive:
  assumes "cap_transfer_op s epslot src dst = Some s'"
  shows "cap_derive_op s src dst (cap_rights (caps s src)) None = Some s'"
  using assms unfolding cap_transfer_op_def by (auto split: cap.splits if_splits)

text ‹A transfer needs the Grant right on the endpoint capability it goes through.›
theorem transfer_requires_grant:
  assumes "cap_transfer_op s epslot src dst = Some s'"
  shows "∃p bd r. caps s epslot = EndpointCap p bd r ∧ Grant ∈ r"
  using assms unfolding cap_transfer_op_def by (auto split: cap.splits if_splits)

text ‹The receiver gets an exact copy: no rebadge, no added rights, nothing untyped.›
theorem transfer_exact_copy:
  assumes "cap_transfer_op s epslot src dst = Some s'"
  shows "caps s' dst = caps s src ∧ cdt s' dst = Some src ∧ ¬ is_ut (caps s src)
         ∧ (∀x. x ≠ dst ⟶ caps s' x = caps s x ∧ cdt s' x = cdt s x)"
proof -
  from transfer_derive[OF assms] obtain c where
    emp: "empty_slot s dst" and dv: "derive_cap (caps s src) (cap_rights (caps s src)) None = Some c"
    and s': "s' = s⦇ caps := (caps s)(dst := c), cdt := (cdt s)(dst := Some src) ⦈"
    unfolding cap_derive_op_def by (auto split: if_splits option.splits)
  have cc: "c = caps s src"
    using dv by (cases "caps s src") (auto simp: derive_cap_def cap_rights_def split: if_splits)
  have nu: "¬ is_ut (caps s src)" using dv by (cases "caps s src") (auto simp: derive_cap_def)
  have dn: "caps s dst = NullCap" using emp by (simp add: empty_slot_def)
  have sn: "caps s src ≠ NullCap" using derive_cap_src_not_null[OF dv] .
  have ne: "src ≠ dst" using dn sn by auto
  show ?thesis using s' cc nu by simp
qed

theorem transfer_inv_caps:
  assumes "inv_caps s" and "cap_transfer_op s epslot src dst = Some s'"
  shows "inv_caps s'"
  by (rule cap_derive_op_inv[OF assms(1) transfer_derive[OF assms(2)]])

theorem transfer_inv_mono:
  assumes "inv_caps s" "inv_mono s" and "cap_transfer_op s epslot src dst = Some s'"
  shows "inv_mono s'"
  by (rule inv_mono_derive[OF assms(1,2) transfer_derive[OF assms(3)]])

text ‹So the transferred capability's badge is the source's, and badge-once holds below it.›
corollary transfer_keeps_badge:
  assumes "inv_caps s" "inv_mono s" and "cap_transfer_op s epslot src dst = Some s'"
    and "caps s src = EndpointCap p bd r" and "bd ≠ 0" and "(c, dst) ∈ (cdt_rel s')^+"
  shows "∃r'. caps s' c = EndpointCap p bd r'"
proof -
  have "caps s' dst = EndpointCap p bd r" using transfer_exact_copy[OF assms(3)] assms(4) by simp
  moreover have "inv_mono s'" by (rule transfer_inv_mono[OF assms(1,2,3)])
  ultimately show ?thesis using badge_once[OF _ assms(6), of p bd r] assms(5) by blast
qed

end

(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: THE IRQ HANDLER LIFECYCLE AS THE KERNEL IS ON MAIN (PROOF-ISABELLE step 3, SCALE-TONIGHT-1,
   SPEC-FOLLOWS-KERNEL-1; Lean item (4) of the divergence list, audit D-IRQ).  Written from
   crates/microkernel/src/irqctl.rs and cspace.rs (the USER-INVOKABLE gate path, rows 114-118), not from seL4
   text.  Imports Synthyrion_NtfnK: a delivery is the kernel's [raise] on the bound notification.

   KERNEL LINES MIRRORED
   * IRQControl_Get (cspace.rs:1196 cs_irq_handler_get -> irqctl.rs:139 irq_issue): needs the IRQControl
     capability with WRITE (Denied); Invalid for a line >= MAX_IRQ_LINES (256), a line already issued, or an
     exhausted generation counter (>= GEN_MASK = 2^40-1); otherwise the line gets generation next_gen + 1 (the
     counter never wraps, never resets: a revoked handler can never come back to life).
   * handler check (irqctl.rs:316-321 cs_handler_line, 120-132): the capability must be a Device capability with
     READ and WRITE (else Denied), and its generation must be the line's current one (else Invalid).
   * IRQHandler_SetNotification (irqctl.rs:325 -> irq_set 173): the signal is a Notification capability with
     WRITE whose notification exists (else Denied), ITS badge is the one the line signals; a line already bound
     (here or through the legacy path) is Invalid: NO REBIND.
   * IRQHandler_Ack (irqctl.rs:337, 189): unmask; acking an unmasked line is not an error.
   * IRQHandler_Clear (irqctl.rs:345, 202): Invalid when nothing is bound; else drop the binding and unmask.
   * IRQControl revoke (irqctl.rs:353, 219): control capability (Denied); Invalid when the line has no handler;
     else the entry, the binding and the mask go (every capability of the old generation is dead).
   * delivery (irqctl.rs:279-292 irq_fired_handler): a masked line counts a coalesced interrupt and delivers
     nothing; a bound line whose notification is gone drops the binding; else [raise n badge] and the line is
     MASKED until the ack.
   MODEL CHOICES: capability resolution is an input (rights flags, line, generation); the destination-slot
   refusals of cs_irq_handler_get (Occupied, node room) only ADD refusals; the legacy x.irqs path is the set [leg];
   hardware (the line firing, the controller mask register) is outside.
   SUPERSEDES (claims about the kernel IRQ handler; old theories untouched): Synthyrion_Ipc.irq_set_handler_op (rebind
   allowed, badge dropped), Synthyrion_Ipc.irq_event_op (signals Suc i, never unmasks).  The IRQ parts of the integrity
   and NI statements are NOT restated: no row F13b/F14/F16/F17 citation yet. *)
theory Synthyrion_IrqK
  imports Synthyrion_NtfnK
begin

section \<open>State\<close>

definition MAXL :: nat where "MAXL = 256"
definition GENMASK :: nat where "GENMASK = 2 ^ 40 - 1"

record ist =
  ent  :: "nat => nat option"
  bnd  :: "nat => (nat * nat) option"
  msk  :: "nat set"
  ngen :: nat
  coal :: nat
  leg  :: "nat set"
  ns   :: nst

datatype ires = IDenied | IInvalid | IOk | IHandler nat nat
datatype hl = HD | HI | HL nat
datatype dres = DNotOwned | DCoalesced | DDropped | DDelivered

section \<open>Operations\<close>

definition get_k :: "ist => bool => nat => ires * ist" where
  "get_k s ctrl line =
     (if \<not> ctrl then (IDenied, s)
      else if MAXL <= line \<or> ent s line \<noteq> None \<or> GENMASK <= ngen s then (IInvalid, s)
      else (IHandler line (ngen s + 1), s(| ent := (ent s)(line := Some (ngen s + 1)), ngen := ngen s + 1 |)))"

definition hline :: "ist => bool => nat => nat => hl" where
  "hline s rw line gen = (if \<not> rw then HD else if ent s line = Some gen then HL line else HI)"

definition set_k :: "ist => bool => nat => nat => bool => nat => nat => ires * ist" where
  "set_k s rw line gen sigok n badge =
     (case hline s rw line gen of
        HD => (IDenied, s)
      | HI => (IInvalid, s)
      | HL l =>
          if \<not> (sigok \<and> ntfs (ns s) n \<noteq> None) then (IDenied, s)
          else if bnd s l \<noteq> None \<or> l \<in> leg s then (IInvalid, s)
          else (IOk, s(| bnd := (bnd s)(l := Some (n, badge)) |)))"

definition ack_k :: "ist => bool => nat => nat => ires * ist" where
  "ack_k s rw line gen =
     (case hline s rw line gen of
        HD => (IDenied, s) | HI => (IInvalid, s)
      | HL l => (IOk, s(| msk := msk s - {l} |)))"

definition clear_k :: "ist => bool => nat => nat => ires * ist" where
  "clear_k s rw line gen =
     (case hline s rw line gen of
        HD => (IDenied, s) | HI => (IInvalid, s)
      | HL l => if bnd s l = None then (IInvalid, s)
                else (IOk, s(| bnd := (bnd s)(l := None), msk := msk s - {l} |)))"

definition revoke_k :: "ist => bool => nat => ires * ist" where
  "revoke_k s ctrl line =
     (if \<not> ctrl then (IDenied, s)
      else if ent s line = None then (IInvalid, s)
      else (IOk, s(| ent := (ent s)(line := None), bnd := (bnd s)(line := None), msk := msk s - {line} |)))"

definition fired_k :: "ist => nat => dres * ist" where
  "fired_k s line =
     (case bnd s line of
        None => (DNotOwned, s)
      | Some (n, b) =>
          if line \<in> msk s then (DCoalesced, s(| coal := coal s + 1 |))
          else if ntfs (ns s) n = None then (DDropped, s(| bnd := (bnd s)(line := None) |))
          else (DDelivered, s(| ns := raise_k (ns s) n b, msk := insert line (msk s) |)))"

section \<open>Invariant\<close>

definition inv_i :: "ist => bool" where
  "inv_i s == (\<forall>l g. ent s l = Some g \<longrightarrow> 0 < g \<and> g <= ngen s)
     \<and> (\<forall>l1 l2 g. ent s l1 = Some g \<longrightarrow> ent s l2 = Some g \<longrightarrow> l1 = l2)
     \<and> (\<forall>l. bnd s l \<noteq> None \<longrightarrow> ent s l \<noteq> None)
     \<and> (\<forall>l. l \<in> msk s \<longrightarrow> bnd s l \<noteq> None)"

lemma inv_iD1: "inv_i s ==> ent s l = Some g ==> 0 < g \<and> g <= ngen s" unfolding inv_i_def by blast
lemma inv_iD2: "inv_i s ==> ent s l1 = Some g ==> ent s l2 = Some g ==> l1 = l2" unfolding inv_i_def by blast
lemma inv_iD3: "inv_i s ==> bnd s l \<noteq> None ==> ent s l \<noteq> None" unfolding inv_i_def by blast
lemma inv_iD4: "inv_i s ==> l \<in> msk s ==> bnd s l \<noteq> None" unfolding inv_i_def by blast
lemma inv_iI:
  "(\<And>l g. ent s l = Some g ==> 0 < g \<and> g <= ngen s) ==>
   (\<And>l1 l2 g. ent s l1 = Some g ==> ent s l2 = Some g ==> l1 = l2) ==>
   (\<And>l. bnd s l \<noteq> None ==> ent s l \<noteq> None) ==>
   (\<And>l. l \<in> msk s ==> bnd s l \<noteq> None) ==> inv_i s"
  unfolding inv_i_def by blast

section \<open>Get\<close>

lemma get_denied_without_control: "get_k s False line = (IDenied, s)" by (simp add: get_k_def)

lemma get_refuses_a_line_already_issued:
  "ent s line \<noteq> None ==> get_k s True line = (IInvalid, s)" by (simp add: get_k_def)

lemma get_refuses_line_out_of_range: "MAXL <= line ==> get_k s True line = (IInvalid, s)" by (simp add: get_k_def)

lemma get_refuses_exhausted_counter: "GENMASK <= ngen s ==> get_k s True line = (IInvalid, s)" by (simp add: get_k_def)

theorem get_inv:
  assumes I: "inv_i s" and G: "get_k s c line = (r, s')"
  shows "inv_i s'"
proof (cases "c \<and> \<not> (MAXL <= line \<or> ent s line \<noteq> None \<or> GENMASK <= ngen s)")
  case False
  then have "s' = s" using G by (auto simp: get_k_def split: if_splits)
  with I show ?thesis by simp
next
  case True
  then have e: "s' = s(| ent := (ent s)(line := Some (ngen s + 1)), ngen := ngen s + 1 |)" and nl: "ent s line = None"
    using G by (auto simp: get_k_def)
  show ?thesis
  proof (rule inv_iI)
    fix l g assume "ent s' l = Some g"
    then show "0 < g \<and> g <= ngen s'" using e inv_iD1[OF I] by (auto split: if_splits intro: le_SucI)
  next
    fix l1 l2 g assume H: "ent s' l1 = Some g" "ent s' l2 = Some g"
    show "l1 = l2"
    proof (cases "l1 = line")
      case True
      show ?thesis
      proof (cases "l2 = line")
        case True2: True then show ?thesis using True by simp
      next
        case False2: False
        then have "ent s l2 = Some g" using H(2) e by simp
        then have "g <= ngen s" using inv_iD1[OF I] by blast
        moreover have "g = ngen s + 1" using H(1) True e by simp
        ultimately show ?thesis by simp
      qed
    next
      case False
      show ?thesis
      proof (cases "l2 = line")
        case True
        then have "g = ngen s + 1" using H(2) e by simp
        moreover have "ent s l1 = Some g" using H(1) False e by simp
        ultimately show ?thesis using inv_iD1[OF I] by fastforce
      next
        case False2: False
        then show ?thesis using H False e inv_iD2[OF I] by simp
      qed
    qed
  next
    fix l assume "bnd s' l \<noteq> None"
    then show "ent s' l \<noteq> None" using e inv_iD3[OF I] by (auto split: if_splits)
  next
    fix l assume "l \<in> msk s'" then show "bnd s' l \<noteq> None" using e inv_iD4[OF I] by simp
  qed
qed

(* a fresh generation: strictly above every generation ever issued, so a revoked handler never matches again *)
lemma get_generation_is_fresh:
  assumes I: "inv_i s" "get_k s True line = (IHandler l g, s')" "ent s l2 = Some g2"
  shows "g2 < g"
  using assms inv_iD1[OF assms(1), of l2 g2] by (auto simp: get_k_def split: if_splits)

section \<open>Handler operations\<close>

lemma stale_handler_inert:
  assumes "ent s line = Some g'" "gen \<noteq> g'"
  shows "set_k s True line gen sg n b = (IInvalid, s)" "ack_k s True line gen = (IInvalid, s)" "clear_k s True line gen = (IInvalid, s)"
  using assms by (simp_all add: set_k_def ack_k_def clear_k_def hline_def)

lemma handler_needs_read_write:
  "set_k s False line gen sg n b = (IDenied, s)" "ack_k s False line gen = (IDenied, s)" "clear_k s False line gen = (IDenied, s)"
  by (simp_all add: set_k_def ack_k_def clear_k_def hline_def)

(* NO REBIND: a bound line is refused and nothing changes (the old Synthyrion_Ipc.irq_set_handler_op rebound silently) *)
lemma set_refuses_rebind:
  assumes "ent s line = Some gen" "bnd s line \<noteq> None" "sg" "ntfs (ns s) n \<noteq> None"
  shows "set_k s True line gen sg n b = (IInvalid, s)"
  using assms by (simp add: set_k_def hline_def)

lemma set_needs_a_live_signal_capability:
  assumes "ent s line = Some gen" "\<not> (sg \<and> ntfs (ns s) n \<noteq> None)"
  shows "set_k s True line gen sg n b = (IDenied, s)"
  using assms by (simp add: set_k_def hline_def)

(* the line signals the badge of the capability it was bound with (the old irq_event_op signalled Suc i) *)
lemma set_records_the_capability_badge:
  assumes "ent s line = Some gen" "bnd s line = None" "line \<notin> leg s" "sg" "ntfs (ns s) n \<noteq> None" "set_k s True line gen sg n b = (r, s')"
  shows "r = IOk \<and> bnd s' line = Some (n, b)"
  using assms by (auto simp: set_k_def hline_def)

theorem set_inv:
  assumes I: "inv_i s" and S: "set_k s rw line gen sg n b = (r, s')"
  shows "inv_i s'"
proof (cases "hline s rw line gen")
  case HD then show ?thesis using S I by (simp add: set_k_def)
next
  case HI then show ?thesis using S I by (simp add: set_k_def)
next
  case (HL l)
  have el: "ent s l \<noteq> None" using HL by (auto simp: hline_def split: if_splits)
  show ?thesis
  proof (cases "\<not> (sg \<and> ntfs (ns s) n \<noteq> None) \<or> bnd s l \<noteq> None \<or> l \<in> leg s")
    case True then have "s' = s" using S HL by (auto simp: set_k_def split: if_splits)
    with I show ?thesis by simp
  next
    case False
    then have e: "s' = s(| bnd := (bnd s)(l := Some (n, b)) |)" using S HL by (auto simp: set_k_def)
    show ?thesis
    proof (rule inv_iI)
      fix a g assume "ent s' a = Some g" then show "0 < g \<and> g <= ngen s'" using e inv_iD1[OF I] by simp
    next
      fix a1 a2 g assume "ent s' a1 = Some g" "ent s' a2 = Some g" then show "a1 = a2" using e inv_iD2[OF I] by simp
    next
      fix a assume "bnd s' a \<noteq> None" then show "ent s' a \<noteq> None" using e inv_iD3[OF I] el by (auto split: if_splits)
    next
      fix a assume "a \<in> msk s'" then show "bnd s' a \<noteq> None" using e inv_iD4[OF I] by simp
    qed
  qed
qed

lemma ack_unmasks: "ack_k s True line gen = (IOk, s') ==> \<exists>l. hline s True line gen = HL l \<and> l \<notin> msk s'"
  by (auto simp: ack_k_def split: hl.splits)

theorem ack_inv:
  assumes I: "inv_i s" and A: "ack_k s rw line gen = (r, s')"
  shows "inv_i s'"
proof (cases "hline s rw line gen")
  case HD then show ?thesis using A I by (simp add: ack_k_def)
next
  case HI then show ?thesis using A I by (simp add: ack_k_def)
next
  case (HL l)
  then have e: "s' = s(| msk := msk s - {l} |)" using A by (simp add: ack_k_def)
  show ?thesis
  proof (rule inv_iI)
    fix a g assume "ent s' a = Some g" then show "0 < g \<and> g <= ngen s'" using e inv_iD1[OF I] by simp
  next
    fix a1 a2 g assume "ent s' a1 = Some g" "ent s' a2 = Some g" then show "a1 = a2" using e inv_iD2[OF I] by simp
  next
    fix a assume "bnd s' a \<noteq> None" then show "ent s' a \<noteq> None" using e inv_iD3[OF I] by simp
  next
    fix a assume "a \<in> msk s'" then show "bnd s' a \<noteq> None" using e inv_iD4[OF I] by simp
  qed
qed

lemma clear_unbinds_and_unmasks:
  assumes "ent s line = Some gen" "bnd s line \<noteq> None" "clear_k s True line gen = (r, s')"
  shows "r = IOk \<and> bnd s' line = None \<and> line \<notin> msk s'"
  using assms by (auto simp: clear_k_def hline_def)

lemma clear_on_unbound_is_invalid:
  assumes "ent s line = Some gen" "bnd s line = None"
  shows "clear_k s True line gen = (IInvalid, s)"
  using assms by (simp add: clear_k_def hline_def)

theorem clear_inv:
  assumes I: "inv_i s" and C: "clear_k s rw line gen = (r, s')"
  shows "inv_i s'"
proof (cases "hline s rw line gen")
  case HD then show ?thesis using C I by (simp add: clear_k_def)
next
  case HI then show ?thesis using C I by (simp add: clear_k_def)
next
  case (HL l)
  show ?thesis
  proof (cases "bnd s l = None")
    case True then have "s' = s" using C HL by (simp add: clear_k_def)
    with I show ?thesis by simp
  next
    case False
    then have e: "s' = s(| bnd := (bnd s)(l := None), msk := msk s - {l} |)" using C HL False by (simp add: clear_k_def)
    show ?thesis
    proof (rule inv_iI)
      fix a g assume "ent s' a = Some g" then show "0 < g \<and> g <= ngen s'" using e inv_iD1[OF I] by simp
    next
      fix a1 a2 g assume "ent s' a1 = Some g" "ent s' a2 = Some g" then show "a1 = a2" using e inv_iD2[OF I] by simp
    next
      fix a assume "bnd s' a \<noteq> None" then show "ent s' a \<noteq> None" using e inv_iD3[OF I] by (auto split: if_splits)
    next
      fix a assume "a \<in> msk s'" then show "bnd s' a \<noteq> None" using e inv_iD4[OF I] by (auto split: if_splits)
    qed
  qed
qed

section \<open>Revoke\<close>

lemma revoke_denied_without_control: "revoke_k s False line = (IDenied, s)" by (simp add: revoke_k_def)
lemma revoke_of_unissued_line_invalid: "ent s line = None ==> revoke_k s True line = (IInvalid, s)" by (simp add: revoke_k_def)

(* every capability of the old generation is dead, the binding and the mask are gone, and the line can be issued again
   with a strictly newer generation *)
lemma revoke_kills_old_handlers:
  assumes "ent s line = Some g" "revoke_k s True line = (IOk, s')"
  shows "hline s' True line g = HI \<and> bnd s' line = None \<and> line \<notin> msk s'"
  using assms by (auto simp: revoke_k_def hline_def)

theorem revoke_inv:
  assumes I: "inv_i s" and R: "revoke_k s c line = (r, s')"
  shows "inv_i s'"
proof (cases "c \<and> ent s line \<noteq> None")
  case False then have "s' = s" using R by (auto simp: revoke_k_def split: if_splits)
  with I show ?thesis by simp
next
  case True
  then have e: "s' = s(| ent := (ent s)(line := None), bnd := (bnd s)(line := None), msk := msk s - {line} |)"
    using R by (auto simp: revoke_k_def)
  show ?thesis
  proof (rule inv_iI)
    fix a g assume "ent s' a = Some g" then show "0 < g \<and> g <= ngen s'" using e inv_iD1[OF I] by (auto split: if_splits)
  next
    fix a1 a2 g assume "ent s' a1 = Some g" "ent s' a2 = Some g" then show "a1 = a2" using e inv_iD2[OF I] by (auto split: if_splits)
  next
    fix a assume "bnd s' a \<noteq> None" then show "ent s' a \<noteq> None" using e inv_iD3[OF I] by (auto split: if_splits)
  next
    fix a assume "a \<in> msk s'" then show "bnd s' a \<noteq> None" using e inv_iD4[OF I] by (auto split: if_splits)
  qed
qed

lemma reissue_after_revoke_is_newer:
  assumes I: "inv_i s" and "ent s line = Some g" and "revoke_k s True line = (IOk, s1)" and "get_k s1 True line = (IHandler line g2, s2)"
  shows "g < g2"
proof -
  have I1: "inv_i s1" by (rule revoke_inv[OF I assms(3)])
  have ng: "g <= ngen s" using inv_iD1[OF I assms(2)] by blast
  have "ngen s1 = ngen s" using assms(3) by (auto simp: revoke_k_def split: if_splits)
  then show ?thesis using assms(4) ng by (auto simp: get_k_def split: if_splits)
qed

section \<open>Delivery\<close>

lemma fired_unbound_not_owned: "bnd s line = None ==> fired_k s line = (DNotOwned, s)" by (simp add: fired_k_def)

(* a delivery signals the bound notification with the bound badge and MASKS the line until the ack *)
lemma delivery_masks_and_signals:
  assumes "bnd s line = Some (n, b)" "line \<notin> msk s" "ntfs (ns s) n \<noteq> None" "fired_k s line = (r, s')"
  shows "r = DDelivered \<and> line \<in> msk s' \<and> ns s' = raise_k (ns s) n b"
  using assms by (auto simp: fired_k_def split: if_splits)

(* an interrupt on a masked line is counted, not delivered: the notification state is untouched *)
lemma masked_line_coalesces:
  assumes "bnd s line = Some (n, b)" "line \<in> msk s" "fired_k s line = (r, s')"
  shows "r = DCoalesced \<and> ns s' = ns s \<and> coal s' = coal s + 1 \<and> msk s' = msk s"
  using assms by (auto simp: fired_k_def split: if_splits)

lemma binding_to_a_gone_notification_is_dropped:
  assumes "bnd s line = Some (n, b)" "line \<notin> msk s" "ntfs (ns s) n = None" "fired_k s line = (r, s')"
  shows "r = DDropped \<and> bnd s' line = None \<and> ns s' = ns s"
  using assms by (auto simp: fired_k_def split: if_splits)

theorem fired_inv:
  assumes I: "inv_i s" and F: "fired_k s line = (r, s')"
  shows "inv_i s'"
proof (cases "bnd s line")
  case None then have "s' = s" using F by (simp add: fired_k_def)
  with I show ?thesis by simp
next
  case (Some p)
  obtain n b where p: "p = (n, b)" by (cases p)
  show ?thesis
  proof (cases "line \<in> msk s")
    case True
    then have e: "s' = s(| coal := coal s + 1 |)" using F Some p by (simp add: fired_k_def)
    show ?thesis unfolding e using I by (simp add: inv_i_def)
  next
    case False
    show ?thesis
    proof (cases "ntfs (ns s) n = None")
      case True
      then have e: "s' = s(| bnd := (bnd s)(line := None) |)" using F Some p False by (simp add: fired_k_def)
      show ?thesis
      proof (rule inv_iI)
        fix a g assume "ent s' a = Some g" then show "0 < g \<and> g <= ngen s'" using e inv_iD1[OF I] by simp
      next
        fix a1 a2 g assume "ent s' a1 = Some g" "ent s' a2 = Some g" then show "a1 = a2" using e inv_iD2[OF I] by simp
      next
        fix a assume "bnd s' a \<noteq> None" then show "ent s' a \<noteq> None" using e inv_iD3[OF I] by (auto split: if_splits)
      next
        fix a assume "a \<in> msk s'" then show "bnd s' a \<noteq> None" using e inv_iD4[OF I] False by (auto split: if_splits)
      qed
    next
      case False2: False
      then have e: "s' = s(| ns := raise_k (ns s) n b, msk := insert line (msk s) |)" using F Some p False False2 by (auto simp: fired_k_def)
      show ?thesis
      proof (rule inv_iI)
        fix a g assume "ent s' a = Some g" then show "0 < g \<and> g <= ngen s'" using e inv_iD1[OF I] by simp
      next
        fix a1 a2 g assume "ent s' a1 = Some g" "ent s' a2 = Some g" then show "a1 = a2" using e inv_iD2[OF I] by simp
      next
        fix a assume "bnd s' a \<noteq> None" then show "ent s' a \<noteq> None" using e inv_iD3[OF I] by simp
      next
        fix a assume "a \<in> msk s'" then show "bnd s' a \<noteq> None" using e inv_iD4[OF I] Some by auto
      qed
    qed
  qed
qed

(* the delivery goes through the notification model: its invariant is kept *)
theorem fired_keeps_notification_inv:
  assumes "inv_n (ns s)" "fired_k s line = (r, s')"
  shows "inv_n (ns s')"
proof (cases "bnd s line")
  case None then show ?thesis using assms by (simp add: fired_k_def)
next
  case (Some p)
  obtain n b where p: "p = (n, b)" by (cases p)
  show ?thesis using assms Some p raise_inv
    by (auto simp: fired_k_def split: if_splits)
qed

section \<open>Non-vacuity\<close>

definition ix0 :: ist where
  "ix0 = (| ent = (\<lambda>l. None), bnd = (\<lambda>l. None), msk = {}, ngen = 0, coal = 0, leg = {},
            ns = (| ntfs = (\<lambda>n. if n = 0 then Some (| nword = 0, nwaiters = [], nbound = None |) else None),
                    tks = (\<lambda>t. None) |) |)"

lemma ix0_inv: "inv_i ix0" by (rule inv_iI) (simp_all add: ix0_def)

lemma lifecycle_example:
  "\<exists>s1 s2 s3 s4.
      get_k ix0 True 5 = (IHandler 5 1, s1) \<and> set_k s1 True 5 1 True 0 7 = (IOk, s2)
    \<and> fired_k s2 5 = (DDelivered, s3) \<and> fired_k s3 5 = (DCoalesced, s4)
    \<and> inv_i s4 \<and> 5 \<in> msk s4"
proof -
  obtain s1 where G: "get_k ix0 True 5 = (IHandler 5 1, s1)" by (simp add: get_k_def ix0_def MAXL_def GENMASK_def)
  have i1: "inv_i s1" by (rule get_inv[OF ix0_inv G])
  have e1: "ent s1 5 = Some 1" "bnd s1 5 = None" "leg s1 = {}" "ntfs (ns s1) 0 \<noteq> None" "msk s1 = {}"
    using G by (auto simp: get_k_def ix0_def MAXL_def GENMASK_def)
  obtain s2 where S: "set_k s1 True 5 1 True 0 7 = (IOk, s2)" using e1 by (simp add: set_k_def hline_def)
  have i2: "inv_i s2" by (rule set_inv[OF i1 S])
  have e2: "bnd s2 5 = Some (0, 7)" "msk s2 = {}" "ntfs (ns s2) 0 \<noteq> None"
    using S e1 by (auto simp: set_k_def hline_def)
  obtain s3 where F1: "fired_k s2 5 = (DDelivered, s3)" using e2 by (simp add: fired_k_def)
  have i3: "inv_i s3" by (rule fired_inv[OF i2 F1])
  have e3: "bnd s3 5 = Some (0, 7)" "5 \<in> msk s3" using F1 e2 by (auto simp: fired_k_def)
  obtain s4 where F2: "fired_k s3 5 = (DCoalesced, s4)" using e3 by (simp add: fired_k_def)
  have i4: "inv_i s4" by (rule fired_inv[OF i3 F2])
  have "5 \<in> msk s4" using F2 e3 by (auto simp: fired_k_def)
  then show ?thesis using G S F1 F2 i4 by blast
qed

end

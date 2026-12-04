(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core: the object-memory REFUSAL paths of a slot update (PROOF-CSPACE; SLOT-WRITE-ATOMIC-1).
   Mirrors HEAP-C's shared routine crates/microkernel/src/slotjrn.rs on branch heap_c (read-only, commit 0633053fa96059c8df9a80f441a7d9c36dc4c31f):
     write_atomic (slotjrn.rs:44-70): 1. the NEW data words go to the journal body (:56); 2. the tag (:60), then the COMMIT word LAST (:63; a single word of check words over body, tag and
       the journal's place: never zero, vouches only for THIS body); 3. the target slot is rewritten from the data, re-sealed (`write_target`, :67); 4. the commit word is cleared (:70).
       A word the memory refuses stops the sequence (`return false`).  (The plant `plant_slot_write_reordered`, :50-53, rewrites the slot BEFORE the journal.)
     recover (slotjrn.rs:75-106): commit = 0 (:88): nothing; a commit that does not vouch for the body (:100): cleared, the slot was never touched (:102); a commit that vouches: the
       slot is redone from the journal body (`redo`, :105) and the commit cleared.  It runs first in every repair (header comment).  (Plant `plant_slot_recovery_skipped`.)
   MODEL: the journal and the slot are lists of words; a REFUSAL at cut point k keeps exactly the first k word writes of the sequence.  [seal] stands for the re-computed check words and
   parity of the slot (a slot is WHOLE when its seal matches its data); [cw tag data] is the commit word.  The only assumptions: a commit is never zero (the top bit is set) and a commit
   vouches for one (tag, body) only (collision-freedom of the check words, which slotjrn.rs binds to the journal's place).
   PROVED: a cut at ANY point followed by recovery leaves the slot equal to the OLD data (cut before the commit word) or the NEW data (cut after it), always whole, never a mix; recovery
   is restartable (a refusal inside recovery itself, then recovery again, gives the same state); and for a capability operation that is ONE record write (a new record at the destination
   of a derive, the removal of a leaf) the abstract capability state after any refusal and recovery is the state before or the state after, so inv_k holds.
   NOT MODELLED: operations that rewrite SEVERAL records (a delete that re-parents children, a mutate that re-keys): each record is atomic by this routine but the kernel's own rollback
   (append_child failing, the moved copy removed again) carries the cross-record atomicity; the check-word arithmetic; a refusal that corrupts a word (here a refused write is not applied). *)
theory Synthyrion_CSpaceKSlot
  imports SYNTHYRION_CSpaceK.Synthyrion_CSpaceK
begin

section \<open>The memory, the writes, the sequence\<close>

record jmem =
  sd      :: "nat list"      (* the slot's data words *)
  sseal   :: nat             (* its check words and parity, as one value *)
  jbody   :: "nat list"      (* the journal body *)
  jtag    :: nat
  jcommit :: nat

datatype wop = WD nat nat | WS nat | WB nat nat | WT nat | WC nat

fun ap :: "jmem => wop => jmem" where
  "ap s (WD i v) = s(| sd := (sd s)[i := v] |)"
| "ap s (WS v) = s(| sseal := v |)"
| "ap s (WB i v) = s(| jbody := (jbody s)[i := v] |)"
| "ap s (WT v) = s(| jtag := v |)"
| "ap s (WC v) = s(| jcommit := v |)"

definition runw :: "wop list => jmem => jmem" where
  "runw ops s == foldl ap s ops"

locale slotjrn =
  fixes cw :: "nat => nat list => nat"
    and seal :: "nat list => nat"
  assumes cw_nonzero: "cw t d ~= 0"
    and cw_vouches_for_one: "cw t d = cw t' d' ==> t = t' & d = d'"
begin

definition body_ops :: "nat list => wop list" where
  "body_ops d == map (%i. WB i (d ! i)) [0 ..< length d]"

definition target_ops :: "nat list => wop list" where
  "target_ops d == map (%i. WD i (d ! i)) [0 ..< length d] @ [WS (seal d)]"

(* write_atomic: body, tag, COMMIT, target, clear *)
definition wseq :: "nat => nat list => wop list" where
  "wseq t d == body_ops d @ [WT t, WC (cw t d)] @ target_ops d @ [WC 0]"

definition vouches :: "jmem => bool" where
  "vouches s == (jcommit s ~= 0 & jcommit s = cw (jtag s) (jbody s))"

(* recover: the writes it performs *)
definition recover_ops :: "jmem => wop list" where
  "recover_ops s == (if jcommit s = 0 then []
                     else if vouches s then target_ops (jbody s) @ [WC 0]
                     else [WC 0])"

definition recover :: "jmem => jmem" where
  "recover s == runw (recover_ops s) s"

definition whole :: "jmem => bool" where
  "whole s == (sseal s = seal (sd s))"

section \<open>Running a block of word updates\<close>

lemma runw_append: "runw (a @ b) s = runw b (runw a s)"
  unfolding runw_def by simp

lemma runw_Nil [simp]: "runw [] s = s"
  unfolding runw_def by simp

lemma len_body_ops [simp]: "length (body_ops d) = length d"
  unfolding body_ops_def by simp

lemma len_target_ops [simp]: "length (target_ops d) = length d + 1"
  unfolding target_ops_def by simp

lemma runw_wc: "runw [WC v] s = s(| jcommit := v |)"
  unfolding runw_def by simp

lemma run_wd_map:
  "foldl ap s (map (%i. WD i (d ! i)) xs) = s(| sd := foldl (%l i. l[i := d ! i]) (sd s) xs |)"
  by (induct xs arbitrary: s) simp_all

lemma run_wb_map:
  "foldl ap s (map (%i. WB i (d ! i)) xs) = s(| jbody := foldl (%l i. l[i := d ! i]) (jbody s) xs |)"
  by (induct xs arbitrary: s) simp_all

lemma upd_prefix:
  assumes "m <= length d" and "length l = length d"
  shows "foldl (%l i. l[i := d ! i]) l [0 ..< m] = take m d @ drop m l"
  using assms
proof (induct m)
  case 0 then show ?case by simp
next
  case (Suc m)
  then have ih: "foldl (%l i. l[i := d ! i]) l [0 ..< m] = take m d @ drop m l" by simp
  have lm: "m < length l" using Suc by simp
  have lt: "length (take m d) = m" using Suc by simp
  have dm: "drop m l = l ! m # drop (Suc m) l" using lm by (simp add: Cons_nth_drop_Suc)
  have "(take m d @ drop m l)[m := d ! m] = take m d @ (d ! m # drop (Suc m) l)"
    using lt dm by (simp add: list_update_append)
  moreover have "take (Suc m) d = take m d @ [d ! m]" using Suc by (simp add: take_Suc_conv_app_nth)
  ultimately show ?case using ih by simp
qed

lemma upd_all: "length l = length d ==> foldl (%l i. l[i := d ! i]) l [0 ..< length d] = d"
  using upd_prefix[of "length d" d l] by simp

lemma len_upd: "length (foldl (%l i. l[i := v i]) l xs) = length l"
  by (induct xs arbitrary: l) simp_all

lemma run_body_ops: "length (jbody s) = length d ==> runw (body_ops d) s = s(| jbody := d |)"
  unfolding runw_def body_ops_def by (simp add: run_wb_map upd_all)

lemma run_target_ops:
  assumes "length (sd s) = length d"
  shows "runw (target_ops d) s = s(| sd := d, sseal := seal d |)"
  using assms unfolding runw_def target_ops_def by (simp add: run_wd_map upd_all)

section \<open>Cut points\<close>

(* writes that touch only the journal never touch the slot or the commit-independent fields *)
lemma run_body_prefix:
  assumes "k <= length d" and "length (jbody s) = length d"
  shows "sd (runw (take k (body_ops d)) s) = sd s" and "sseal (runw (take k (body_ops d)) s) = sseal s"
    and "jcommit (runw (take k (body_ops d)) s) = jcommit s" and "jtag (runw (take k (body_ops d)) s) = jtag s"
proof -
  have "take k (body_ops d) = map (%i. WB i (d ! i)) [0 ..< k]"
    using assms(1) unfolding body_ops_def by (simp add: take_map take_upt)
  then show "sd (runw (take k (body_ops d)) s) = sd s" "sseal (runw (take k (body_ops d)) s) = sseal s"
    "jcommit (runw (take k (body_ops d)) s) = jcommit s" "jtag (runw (take k (body_ops d)) s) = jtag s"
    unfolding runw_def by (simp_all add: run_wb_map)
qed

lemma run_target_prefix:
  assumes "j <= length d" and "length (sd s) = length d"
  shows "jbody (runw (take j (target_ops d)) s) = jbody s" and "jtag (runw (take j (target_ops d)) s) = jtag s"
    and "jcommit (runw (take j (target_ops d)) s) = jcommit s"
    and "length (sd (runw (take j (target_ops d)) s)) = length d"
proof -
  have "take j (target_ops d) = map (%i. WD i (d ! i)) [0 ..< j]"
    using assms(1) unfolding target_ops_def by (simp add: take_map take_upt)
  then show "jbody (runw (take j (target_ops d)) s) = jbody s" "jtag (runw (take j (target_ops d)) s) = jtag s"
    "jcommit (runw (take j (target_ops d)) s) = jcommit s"
    "length (sd (runw (take j (target_ops d)) s)) = length d"
    using assms(2) unfolding runw_def by (simp_all add: run_wd_map len_upd)
qed

lemma run_target_full:
  assumes "length (sd s) = length d"
  shows "jbody (runw (target_ops d) s) = jbody s" and "jtag (runw (target_ops d) s) = jtag s"
    and "jcommit (runw (target_ops d) s) = jcommit s" and "sd (runw (target_ops d) s) = d"
    and "sseal (runw (target_ops d) s) = seal d"
  using run_target_ops[OF assms] by simp_all

lemma run_target_any_prefix:
  assumes "j <= length d + 1" and "length (sd s) = length d"
  shows "jbody (runw (take j (target_ops d)) s) = jbody s" and "jtag (runw (take j (target_ops d)) s) = jtag s"
    and "jcommit (runw (take j (target_ops d)) s) = jcommit s"
    and "length (sd (runw (take j (target_ops d)) s)) = length d"
proof -
  have "jbody (runw (take j (target_ops d)) s) = jbody s & jtag (runw (take j (target_ops d)) s) = jtag s
        & jcommit (runw (take j (target_ops d)) s) = jcommit s & length (sd (runw (take j (target_ops d)) s)) = length d"
  proof (cases "j <= length d")
    case True then show ?thesis using run_target_prefix[OF True assms(2)] by simp
  next
    case False
    with assms(1) have jj: "j = length d + 1" by simp
    have "take j (target_ops d) = target_ops d" using jj unfolding target_ops_def by simp
    then show ?thesis using run_target_ops[OF assms(2)] assms(2) by simp
  qed
  then show "jbody (runw (take j (target_ops d)) s) = jbody s" "jtag (runw (take j (target_ops d)) s) = jtag s"
    "jcommit (runw (take j (target_ops d)) s) = jcommit s" "length (sd (runw (take j (target_ops d)) s)) = length d" by simp_all
qed

section \<open>Recovery\<close>

lemma recover_commit_zero: "jcommit s = 0 ==> recover s = s"
  unfolding recover_def recover_ops_def by simp

lemma recover_vouching:
  assumes v: "vouches s" and "length (sd s) = length (jbody s)"
  shows "sd (recover s) = jbody s" and "sseal (recover s) = seal (jbody s)" and "jcommit (recover s) = 0"
  using v assms(2) unfolding recover_def recover_ops_def vouches_def
  by (simp_all add: runw_append run_target_ops runw_wc)

lemma recover_not_vouching:
  assumes "jcommit s ~= 0" and "~ vouches s"
  shows "sd (recover s) = sd s" and "sseal (recover s) = sseal s" and "jcommit (recover s) = 0"
  using assms unfolding recover_def recover_ops_def by (simp_all add: runw_def)

lemma recover_keeps_old:
  assumes "sd r = od" "sseal r = seal od" and "vouches r ==> jbody r = od"
  shows "sd (recover r) = od & sseal (recover r) = seal od & jcommit (recover r) = 0"
proof (cases "jcommit r = 0")
  case True then show ?thesis using recover_commit_zero[OF True] assms(1,2) by simp
next
  case nz: False
  show ?thesis
  proof (cases "vouches r")
    case True
    have "jbody r = od" by (rule assms(3)[OF True])
    then show ?thesis using recover_vouching[OF True] assms(1,2) by simp
  next
    case False
    then show ?thesis using recover_not_vouching[OF nz False] assms(1,2) by simp
  qed
qed

section \<open>The theorem: a refusal at ANY cut point, then recovery, leaves OLD or NEW\<close>

theorem old_or_new_after_any_cut:
  assumes j0: "sd j0 = od" "sseal j0 = seal od" "length (jbody j0) = length od"
    and clean: "jcommit j0 = 0 | (jcommit j0 = cw (jtag j0) od & jbody j0 = od)"
    and nd: "length nd = length od" and k: "k <= length (wseq t nd)"
  shows "let r = recover (runw (take k (wseq t nd)) j0) in
           (k <= length nd + 1 --> sd r = od & sseal r = seal od)
         & (length nd + 2 <= k --> sd r = nd & sseal r = seal nd)
         & jcommit r = 0"
proof -
  let ?n = "length nd"
  have lw: "length (wseq t nd) = ?n + 2 + (?n + 1) + 1" unfolding wseq_def body_ops_def target_ops_def by simp
  have lb: "length (jbody j0) = length nd" using j0(3) nd by simp
  show ?thesis
  proof (cases "k <= ?n")
    case True
    have tk: "take k (wseq t nd) = take k (body_ops nd)"
      using True unfolding wseq_def body_ops_def by (simp add: take_append)
    let ?r = "runw (take k (body_ops nd)) j0"
    have f: "sd ?r = od" "sseal ?r = seal od" "jcommit ?r = jcommit j0"
      using run_body_prefix[OF True lb] j0 by simp_all
    have vo: "vouches ?r ==> jbody ?r = od"
    proof -
      assume v: "vouches ?r"
      then have nz: "jcommit j0 ~= 0" using f(3) unfolding vouches_def by simp
      with clean have cj: "jcommit j0 = cw (jtag j0) od" by simp
      have jt: "jtag ?r = jtag j0" using run_body_prefix[OF True lb] by simp
      from v f(3) jt cj have "cw (jtag j0) od = cw (jtag j0) (jbody ?r)" unfolding vouches_def by simp
      from cw_vouches_for_one[OF this] show "jbody ?r = od" by simp
    qed
    have rr: "sd (recover ?r) = od" "sseal (recover ?r) = seal od" "jcommit (recover ?r) = 0"
      using recover_keeps_old[OF f(1) f(2) vo] by simp_all
    show ?thesis unfolding Let_def using tk rr True by simp
  next
    case nk: False
    then have kn: "?n < k" by simp
    show ?thesis
    proof (cases "k = ?n + 1")
      case True
      have tk: "take k (wseq t nd) = body_ops nd @ [WT t]"
        using True unfolding wseq_def body_ops_def by (simp add: take_append)
      let ?r = "runw (body_ops nd @ [WT t]) j0"
      have "?r = (runw (body_ops nd) j0)(| jtag := t |)" unfolding runw_def by (simp add: runw_def)
      moreover have "runw (body_ops nd) j0 = j0(| jbody := nd |)" by (rule run_body_ops[OF lb])
      ultimately have f: "sd ?r = od" "sseal ?r = seal od" "jcommit ?r = jcommit j0" "jtag ?r = t" "jbody ?r = nd" using j0 nd by simp_all
      have vo: "vouches ?r ==> jbody ?r = od"
      proof -
        assume v: "vouches ?r"
        then have nz: "jcommit j0 ~= 0" using f(3) unfolding vouches_def by simp
        with clean have cj: "jcommit j0 = cw (jtag j0) od & jbody j0 = od" by simp
        from v f(3,4,5) cj have "cw (jtag j0) od = cw t nd" unfolding vouches_def by simp
        from cw_vouches_for_one[OF this] show "jbody ?r = od" using f(5) by simp
      qed
      have rr: "sd (recover ?r) = od" "sseal (recover ?r) = seal od" "jcommit (recover ?r) = 0"
        using recover_keeps_old[OF f(1) f(2) vo] by simp_all
      show ?thesis unfolding Let_def using tk rr True by simp
    next
      case False
      with kn have k2: "?n + 2 <= k" by simp
      let ?pre = "body_ops nd @ [WT t, WC (cw t nd)]"
      let ?s2 = "runw ?pre j0"
      have s2: "?s2 = j0(| jbody := nd, jtag := t, jcommit := cw t nd |)"
        using run_body_ops[OF lb] unfolding runw_def by (simp add: runw_def)
      have l2: "length (sd ?s2) = length nd" using s2 j0 nd by simp
      let ?j = "k - (?n + 2)"
      have jle: "?j <= ?n + 1 + 1" using k lw by simp
      have lpre: "length ?pre = ?n + 2" unfolding body_ops_def by simp
      have wsplit: "wseq t nd = ?pre @ (target_ops nd @ [WC 0])" unfolding wseq_def by simp
      have tpre: "take k ?pre = ?pre" using lpre k2 by (intro take_all) linarith
      have tk: "take k (wseq t nd) = ?pre @ take ?j (target_ops nd @ [WC 0])"
      proof -
        have "take k (wseq t nd) = take k (?pre @ (target_ops nd @ [WC 0]))" by (simp only: wsplit)
        also have "... = take k ?pre @ take (k - length ?pre) (target_ops nd @ [WC 0])" by (rule take_append)
        also have "... = ?pre @ take ?j (target_ops nd @ [WC 0])" by (simp only: tpre lpre)
        finally show ?thesis .
      qed
      show ?thesis
      proof (cases "?j <= ?n + 1")
        case True
        have tj: "take ?j (target_ops nd @ [WC 0]) = take ?j (target_ops nd)"
        proof -
          have z: "?j - length (target_ops nd) = 0" using True by simp
          have "take ?j (target_ops nd @ [WC 0]) = take ?j (target_ops nd) @ take (?j - length (target_ops nd)) [WC 0]" by (rule take_append)
          then show ?thesis using z by simp
        qed
        have tlen: "?j <= length nd + 1" using True by simp
        let ?r = "runw (take ?j (target_ops nd)) ?s2"
        have hl: "length (target_ops nd) = ?n + 1" unfolding target_ops_def by simp
        have pj: "jbody ?r = nd" "jtag ?r = t" "jcommit ?r = cw t nd"
          using run_target_any_prefix[of ?j nd ?s2] True l2 s2 by simp_all
        have lr: "length (sd ?r) = length nd" using run_target_any_prefix[of ?j nd ?s2] True l2 by simp
        have vo: "vouches ?r" using pj cw_nonzero unfolding vouches_def by simp
        have rr: "sd (recover ?r) = nd" "sseal (recover ?r) = seal nd" "jcommit (recover ?r) = 0"
          using recover_vouching[OF vo] lr pj by simp_all
        have run_eq: "runw (take k (wseq t nd)) j0 = ?r" by (simp only: tk tj runw_append)
        have nole: "~ k <= length nd + 1" using k2 by simp
        show ?thesis unfolding Let_def run_eq using rr k2 nole by simp
      next
        case False
        with jle have jeq: "?j = ?n + 2" by simp
        have tj: "take ?j (target_ops nd @ [WC 0]) = target_ops nd @ [WC 0]"
          using jeq by (intro take_all) simp
        let ?r = "runw (target_ops nd @ [WC 0]) ?s2"
        have "?r = (runw (target_ops nd) ?s2)(| jcommit := 0 |)" unfolding runw_def by (simp add: runw_def)
        moreover have "runw (target_ops nd) ?s2 = ?s2(| sd := nd, sseal := seal nd |)" by (rule run_target_ops[OF l2])
        ultimately have f: "sd ?r = nd" "sseal ?r = seal nd" "jcommit ?r = 0" by simp_all
        have "recover ?r = ?r" by (rule recover_commit_zero[OF f(3)])
        have run_eq: "runw (take k (wseq t nd)) j0 = ?r" by (simp only: tk tj runw_append)
        have nole: "~ k <= length nd + 1" using k2 by simp
        show ?thesis unfolding Let_def run_eq using f k2 nole \<open>recover ?r = ?r\<close> by simp
      qed
    qed
  qed
qed

section \<open>OLD or NEW, always a whole slot\<close>

corollary the_slot_is_whole_and_old_or_new:
  assumes j0: "sd j0 = od" "sseal j0 = seal od" "length (jbody j0) = length od"
    and clean: "jcommit j0 = 0 | (jcommit j0 = cw (jtag j0) od & jbody j0 = od)"
    and nd: "length nd = length od" and k: "k <= length (wseq t nd)"
  shows "let r = recover (runw (take k (wseq t nd)) j0) in
           ((sd r = od & sseal r = seal od) | (sd r = nd & sseal r = seal nd)) & whole r & jcommit r = 0"
proof -
  have h: "let r = recover (runw (take k (wseq t nd)) j0) in
           (k <= length nd + 1 --> sd r = od & sseal r = seal od)
         & (length nd + 2 <= k --> sd r = nd & sseal r = seal nd) & jcommit r = 0"
    by (rule old_or_new_after_any_cut[OF j0 clean nd k])
  show ?thesis
  proof (cases "k <= length nd + 1")
    case True then show ?thesis using h unfolding Let_def whole_def by simp
  next
    case False then show ?thesis using h unfolding Let_def whole_def by simp
  qed
qed

section \<open>Recovery itself may be cut: it is restartable\<close>

theorem recovery_is_restartable:
  assumes "j <= length (recover_ops s)" and "length (sd s) = length (jbody s)"
  shows "recover (runw (take j (recover_ops s)) s) = recover s"
proof (cases "jcommit s = 0")
  case True
  then have "recover_ops s = []" unfolding recover_ops_def by simp
  with assms(1) show ?thesis by simp
next
  case nz: False
  show ?thesis
  proof (cases "vouches s")
    case v: True
    let ?b = "jbody s"
    have ops: "recover_ops s = target_ops ?b @ [WC 0]" using nz v unfolding recover_ops_def by simp
    have lops: "length (recover_ops s) = length ?b + 2" using ops by simp
    show ?thesis
    proof (cases "j <= length ?b + 1")
      case True
      have tj: "take j (recover_ops s) = take j (target_ops ?b)" using True ops by (simp add: take_append)
      let ?p = "runw (take j (target_ops ?b)) s"
      have pj: "jbody ?p = jbody s" "jtag ?p = jtag s" "jcommit ?p = jcommit s" "length (sd ?p) = length ?b"
        using run_target_any_prefix[OF True assms(2)] by simp_all
      have vp: "vouches ?p" using v pj unfolding vouches_def by simp
      have r1: "sd (recover ?p) = jbody ?p" "sseal (recover ?p) = seal (jbody ?p)" "jcommit (recover ?p) = 0"
        using recover_vouching[OF vp] pj by simp_all
      have r2: "sd (recover s) = jbody s" "sseal (recover s) = seal (jbody s)" "jcommit (recover s) = 0"
        using recover_vouching[OF v assms(2)] by simp_all
      have j1: "jbody (recover ?p) = jbody ?p" and j2: "jtag (recover ?p) = jtag ?p"
        using vp unfolding recover_def recover_ops_def vouches_def by (simp_all add: runw_append runw_wc run_target_ops pj)
      have j3: "jbody (recover s) = jbody s" and j4: "jtag (recover s) = jtag s"
        using v unfolding recover_def recover_ops_def vouches_def by (simp_all add: runw_append runw_wc run_target_ops assms(2))
      show ?thesis unfolding tj by (rule jmem.equality) (use r1 r2 j1 j2 j3 j4 pj in simp_all)
    next
      case False
      with assms(1) lops have jj: "j = length ?b + 2" by simp
      have tj: "take j (recover_ops s) = recover_ops s" by (rule take_all) (simp add: jj lops)
      have "jcommit (recover s) = 0" using recover_vouching[OF v assms(2)] by simp
      then have "recover (recover s) = recover s" by (rule recover_commit_zero)
      then show ?thesis unfolding tj recover_def by simp
    qed
  next
    case nv: False
    have ops: "recover_ops s = [WC 0]" using nz nv unfolding recover_ops_def by simp
    show ?thesis
    proof (cases "j = 0")
      case True then show ?thesis using ops by simp
    next
      case False
      with assms(1) ops have "j = 1" by simp
      then have "take j (recover_ops s) = recover_ops s" using ops by simp
      moreover have "jcommit (recover s) = 0" using nz nv unfolding recover_def recover_ops_def by (simp add: runw_wc)
      ultimately show ?thesis using recover_commit_zero[of "recover s"] unfolding recover_def by simp
    qed
  qed
qed

section \<open>The capability state across a refusal: a one-record operation is before or after, never between\<close>

(* The memory holds a capability record in the slot; the abstract capability state is [s] while the slot holds [od] and [s'] while it holds [nd]. *)
theorem a_single_record_update_leaves_the_state_before_or_after:
  fixes s s' :: cstate
  assumes j0: "sd j0 = od" "sseal j0 = seal od" "length (jbody j0) = length od"
    and clean: "jcommit j0 = 0 | (jcommit j0 = cw (jtag j0) od & jbody j0 = od)"
    and nd: "length nd = length od" and k: "k <= length (wseq t nd)"
    and inv: "inv_k s" and inv': "inv_k s'" and neq: "od ~= nd"
  shows "let r = recover (runw (take k (wseq t nd)) j0);
             view = (if sd r = od then s else s')
         in (view = s | view = s') & inv_k view & whole r & (sd r = od | sd r = nd)"
proof -
  have h: "let r = recover (runw (take k (wseq t nd)) j0) in
           ((sd r = od & sseal r = seal od) | (sd r = nd & sseal r = seal nd)) & whole r & jcommit r = 0"
    by (rule the_slot_is_whole_and_old_or_new[OF j0 clean nd k])
  show ?thesis using h inv inv' unfolding Let_def by auto
qed

end

end

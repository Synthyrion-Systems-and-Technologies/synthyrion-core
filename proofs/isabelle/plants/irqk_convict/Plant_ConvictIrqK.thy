(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* PLANTS for the kernel-faithful IRQ handler model (Synthyrion_IrqK).  Each defines an operation with ONE kernel
   behaviour wrong and PROVES, on a concrete state, that the broken variant breaks what the real one keeps.  Must
   build green.  SYNTHYRION_Plant_IrqKRebind_Attempt, SYNTHYRION_Plant_IrqKNoMask_Attempt and SYNTHYRION_Plant_IrqKRevokeKeepsBind_Attempt
   try to prove the real property for the broken variant and must FAIL.
   plant 1: set_notification without the already-bound refusal (irqctl.rs:173-174 removed; the old
            Synthyrion_Ipc.irq_set_handler_op rebound silently).
   plant 2: a delivery that does not mask the line (irqctl.rs:290 `masked.insert` removed).
   plant 3: a revoke that leaves the binding behind (irqctl.rs:222 `bound.remove` removed). *)
theory Plant_ConvictIrqK
  imports SYNTHYRION_InboxK.Synthyrion_IrqK
begin

definition bad_set_rebind :: "ist => bool => nat => nat => bool => nat => nat => ires * ist" where
  "bad_set_rebind s rw line gen sigok n badge =
     (case hline s rw line gen of
        HD => (IDenied, s)
      | HI => (IInvalid, s)
      | HL l =>
          if \<not> (sigok \<and> ntfs (ns s) n \<noteq> None) then (IDenied, s)
          else (IOk, s(| bnd := (bnd s)(l := Some (n, badge)) |)))"

definition bad_fired_nomask :: "ist => nat => dres * ist" where
  "bad_fired_nomask s line =
     (case bnd s line of
        None => (DNotOwned, s)
      | Some (n, b) =>
          if line \<in> msk s then (DCoalesced, s(| coal := coal s + 1 |))
          else if ntfs (ns s) n = None then (DDropped, s(| bnd := (bnd s)(line := None) |))
          else (DDelivered, s(| ns := raise_k (ns s) n b |)))"

definition bad_revoke_keep_bind :: "ist => bool => nat => ires * ist" where
  "bad_revoke_keep_bind s ctrl line =
     (if \<not> ctrl then (IDenied, s)
      else if ent s line = None then (IInvalid, s)
      else (IOk, s(| ent := (ent s)(line := None), msk := msk s - {line} |)))"

(* a state with line 5 issued (generation 1) and bound to notification 0 with badge 7 *)
definition ix1 :: ist where
  "ix1 = ix0(| ent := (\<lambda>l. if l = 5 then Some 1 else None), bnd := (\<lambda>l. if l = 5 then Some (0, 7) else None), ngen := 1 |)"

lemma ix1_inv: "inv_i ix1"
  by (rule inv_iI) (auto simp: ix1_def ix0_def split: if_splits)

lemma rebind_facts:
  "bnd ix1 5 = Some (0, 7)
   \<and> (\<exists>s'. bad_set_rebind ix1 True 5 1 True 0 9 = (IOk, s') \<and> bnd s' 5 = Some (0, 9))
   \<and> set_k ix1 True 5 1 True 0 9 = (IInvalid, ix1)"
  by (simp add: bad_set_rebind_def set_k_def hline_def ix1_def ix0_def)

lemma plant_rebind_changes_a_live_binding:
  "inv_i ix1 \<and> bnd ix1 5 = Some (0, 7)
   \<and> (\<exists>s'. bad_set_rebind ix1 True 5 1 True 0 9 = (IOk, s') \<and> bnd s' 5 = Some (0, 9))
   \<and> set_k ix1 True 5 1 True 0 9 = (IInvalid, ix1)"
  using ix1_inv rebind_facts by blast

lemma plant_nomask_delivers_twice:
  "(\<exists>s'. bad_fired_nomask ix1 5 = (DDelivered, s') \<and> 5 \<notin> msk s'
        \<and> (\<exists>s''. bad_fired_nomask s' 5 = (DDelivered, s'')))
   \<and> (\<exists>s'. fst (fired_k ix1 5) = DDelivered \<and> snd (fired_k ix1 5) = s' \<and> 5 \<in> msk s')"
  by (simp add: bad_fired_nomask_def fired_k_def ix1_def ix0_def raise_k_def ntfs_upd_n)

lemma plant_revoke_keeps_bind_leaves_a_dangling_binding:
  "inv_i ix1 \<and> (\<exists>s'. bad_revoke_keep_bind ix1 True 5 = (IOk, s') \<and> \<not> inv_i s')"
proof -
  obtain s' where R: "bad_revoke_keep_bind ix1 True 5 = (IOk, s')" by (simp add: bad_revoke_keep_bind_def ix1_def ix0_def)
  have e: "ent s' 5 = None" "bnd s' 5 = Some (0, 7)" using R by (auto simp: bad_revoke_keep_bind_def ix1_def ix0_def)
  have "\<not> inv_i s'"
  proof
    assume I: "inv_i s'"
    show False using inv_iD3[OF I, of 5] e by simp
  qed
  then show ?thesis using ix1_inv R by blast
qed

end

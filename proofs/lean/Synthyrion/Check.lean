-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion
import Synthyrion.AxiomScan
open Synthyrion.Spec
-- 1. Every theorem in the project uses only propext, Classical.choice, Quot.sound.
--    (Fails, naming the theorem and axiom, if any proof reaches a template axiom.)
#eval Synthyrion.requireAxiomClean `Synthyrion
-- 2. The headline theorems, printed.
#print axioms inv_step
#print axioms integrity_user
#print axioms inv_reach
#print axioms schedule_strict_prio
#print axioms Synthyrion.InfoFlow.NISys.ni
#print axioms Synthyrion.PartNI.partni
#print axioms Synthyrion.Refine.Caps.absKind_injective
#print axioms Synthyrion.Refine.Caps.absKind_surjective
#print axioms Synthyrion.Refine.Caps.attenuate_refines
#print axioms Synthyrion.Refine.Pmm.get_refines
#print axioms Synthyrion.Refine.Pmm.set_refines
#print axioms Synthyrion.Refine.Pmm.clear_refines
#print axioms Synthyrion.Refine.Pmm.addr_refines
#print axioms Synthyrion.Refine.Pmm.containing_refines
#print axioms Synthyrion.Refine.Pmm.bmGet_bmSet_ne
#print axioms Synthyrion.Refine.Pmm.bmGet_bmClear_same
#print axioms Synthyrion.Refine.Vmm.make_pte_refines
#print axioms Synthyrion.Refine.Vmm.pml4_index_refines
#print axioms Synthyrion.Refine.Vmm.is_canonical_refines
#print axioms Synthyrion.Refine.Vmm.idx_recombine
#print axioms Synthyrion.Refine.Vmm.pte_addr_flags_disjoint
#print axioms Synthyrion.Refine.VmmPerms.effective_perms_refines
#print axioms Synthyrion.NIFault.fault_irq_ni
#print axioms Synthyrion.NIFault.lr
#print axioms Synthyrion.NIFault.sc
#print axioms Synthyrion.NIComb.combined_ni
#print axioms Synthyrion.NIComb.nstep_good
#print axioms Synthyrion.NIComb.lr
#print axioms Synthyrion.NIComb.sc
#print axioms Synthyrion.NISched.domain_sched_ni
#print axioms Synthyrion.NISched.nstep2_good
#print axioms Synthyrion.NISched.sc2
#print axioms Synthyrion.NISched.lr2
#print axioms Synthyrion.Spec.schedule_best
#print axioms Synthyrion.InfoFlowI.NISysI.ini
#print axioms Synthyrion.PartNI.partni_intransitive
#print axioms Synthyrion.PartNI.client_via_filter_kept
#print axioms Synthyrion.NIX.guard_ni
#print axioms Synthyrion.NIX.nstepX_good
#print axioms Synthyrion.NIX.scX
#print axioms Synthyrion.NIX.lrX
#print axioms Synthyrion.NIX.chain_server_view
#print axioms Synthyrion.NIX.client_then_guard_kept
-- 3. PROOF-MEM-HW (F18-F21, F28a): VSpace invariants, IRQ / IOPort / IOMMU authority, ABI decode round trip.
#print axioms vinv_step
#print axioms vinv_reach
#print axioms vspace_wx
#print axioms asid_unique
#print axioms no_stale_translation
#print axioms vspace_change_needs_map_cap
#print axioms map_through_held_frame_cap
#print axioms unmap_removes_every_translation
#print axioms step_map_is_vmap
#print axioms hinv_reach
#print axioms port_log_in_range
#print axioms irq_binding_needs_handler_cap
#print axioms irq_mask_needs_handler_cap
#print axioms irq_delivery_needs_handler_and_binding
#print axioms port_access_needs_cap
#print axioms iospace_change_needs_map_cap
#print axioms iospace_map_needs_frame_cap
#print axioms abi_decode_roundtrip
#print axioms abi_decode_exact
#print axioms abi_depth_257_refused
#print axioms abi_table_counts

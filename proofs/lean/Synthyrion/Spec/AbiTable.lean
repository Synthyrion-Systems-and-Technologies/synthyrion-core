-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Abi
/-!
# GENERATED -- do not edit. `extract/gen_abi_table.py` reads the ABI definition (`crates/synthyrion_abi/src/def.rs`, the `CALLS` table)
and writes one `AbiRow` per call: gate (1 kernel, 2 domain), selector, argument count, whether the row presents a capability
(`rdi` = cptr, `r9` = depth), whether the dispatcher serves it (Status::Wired). `--check` fails on any drift from the Rust.
131 rows: 117 kernel gate, 14 domain gate, 123 served.
-/
namespace Synthyrion.Spec

/-- (gate, selector, name, argument count, presents a capability, served) -/
def abiRows : List AbiRow := [
  ⟨1, 0, 0, false, true⟩, -- yield
  ⟨1, 1, 1, true, true⟩, -- send
  ⟨1, 2, 0, true, true⟩, -- recv
  ⟨1, 3, 3, true, true⟩, -- map_memory
  ⟨1, 4, 2, true, true⟩, -- unmap
  ⟨1, 5, 4, true, true⟩, -- vault_op
  ⟨1, 6, 1, false, true⟩, -- exit
  ⟨1, 32, 2, true, true⟩, -- set_partition_schedule
  ⟨1, 33, 0, true, true⟩, -- reset_partition_schedule
  ⟨1, 34, 4, true, true⟩, -- call
  ⟨1, 35, 3, true, true⟩, -- reply
  ⟨1, 36, 3, true, true⟩, -- send_caps
  ⟨1, 37, 3, true, true⟩, -- receive
  ⟨1, 38, 0, true, true⟩, -- signal
  ⟨1, 39, 0, true, true⟩, -- wait
  ⟨1, 40, 1, true, true⟩, -- bind_notification
  ⟨1, 41, 0, true, true⟩, -- unbind_notification
  ⟨1, 42, 1, true, false⟩, -- bind_irq
  ⟨1, 43, 0, true, false⟩, -- unbind_irq
  ⟨1, 44, 1, true, true⟩, -- set_fault_handler
  ⟨1, 45, 0, true, true⟩, -- clear_fault_handler
  ⟨1, 46, 0, true, true⟩, -- restart_task
  ⟨1, 47, 2, true, true⟩, -- move_task_partition
  ⟨1, 48, 4, true, true⟩, -- retype
  ⟨1, 49, 1, true, false⟩, -- revoke_untyped_step
  ⟨1, 50, 0, true, true⟩, -- destroy_root_untyped
  ⟨1, 51, 4, true, true⟩, -- create_sched_context
  ⟨1, 102, 1, true, true⟩, -- set_timeout_handler
  ⟨1, 103, 0, true, true⟩, -- clear_timeout_handler
  ⟨1, 104, 0, true, true⟩, -- sched_context_consumed
  ⟨1, 105, 0, true, true⟩, -- sched_context_yield_to
  ⟨1, 101, 4, true, true⟩, -- configure_sched_context
  ⟨1, 52, 1, true, true⟩, -- bind_sched_context
  ⟨1, 53, 0, true, true⟩, -- unbind_sched_context
  ⟨1, 54, 2, true, true⟩, -- reply_recv
  ⟨1, 55, 4, false, false⟩, -- mint_badged_endpoint
  ⟨1, 56, 1, true, true⟩, -- set_task_priority
  ⟨1, 57, 1, true, true⟩, -- set_task_mcp
  ⟨1, 58, 2, true, true⟩, -- set_task_mcp_sealed
  ⟨1, 59, 1, true, true⟩, -- clear_task_priority_sealed
  ⟨1, 60, 3, true, true⟩, -- cnode_install_initial
  ⟨1, 61, 2, true, true⟩, -- cnode_copy
  ⟨1, 62, 3, true, true⟩, -- cnode_mint
  ⟨1, 63, 1, true, true⟩, -- cnode_move
  ⟨1, 64, 4, true, true⟩, -- cnode_mutate
  ⟨1, 65, 0, true, true⟩, -- cnode_delete
  ⟨1, 66, 1, true, true⟩, -- cnode_revoke_step
  ⟨1, 67, 1, true, true⟩, -- cnode_lookup
  ⟨1, 68, 2, true, true⟩, -- slot_send
  ⟨1, 69, 2, true, true⟩, -- hv_protect
  ⟨1, 70, 1, true, false⟩, -- ept_create
  ⟨1, 71, 3, true, false⟩, -- ept_map
  ⟨1, 72, 1, true, true⟩, -- ept_unmap
  ⟨1, 73, 2, true, true⟩, -- ept_access
  ⟨1, 74, 3, true, false⟩, -- vcpu_create
  ⟨1, 75, 1, true, true⟩, -- vcpu_set_regs
  ⟨1, 76, 1, true, true⟩, -- vcpu_regs
  ⟨1, 77, 1, true, true⟩, -- vcpu_exit_info
  ⟨1, 78, 0, true, true⟩, -- vcpu_start
  ⟨1, 79, 0, true, true⟩, -- vcpu_destroy
  ⟨1, 80, 0, true, true⟩, -- vcpu_state
  ⟨1, 81, 0, true, true⟩, -- vcpu_exit_count
  ⟨1, 82, 0, true, true⟩, -- tcb_suspend
  ⟨1, 83, 0, true, true⟩, -- tcb_resume
  ⟨1, 84, 1, true, true⟩, -- tcb_write_registers
  ⟨1, 85, 1, true, true⟩, -- tcb_read_registers
  ⟨1, 86, 1, true, true⟩, -- tcb_configure
  ⟨1, 87, 4, true, true⟩, -- map_frame
  ⟨1, 88, 0, true, false⟩, -- freeze_frame
  ⟨1, 89, 1, true, true⟩, -- asid_assign
  ⟨1, 90, 2, true, true⟩, -- frame_flush
  ⟨1, 91, 2, true, true⟩, -- frame_unify
  ⟨1, 92, 2, true, true⟩, -- frame_unmap
  ⟨1, 93, 1, true, true⟩, -- iospace_create
  ⟨1, 94, 2, true, true⟩, -- iospace_attach_device
  ⟨1, 95, 3, true, true⟩, -- iospace_map
  ⟨1, 96, 1, true, true⟩, -- iospace_unmap
  ⟨1, 97, 0, true, true⟩, -- iospace_invalidate
  ⟨1, 98, 1, true, true⟩, -- iospace_destroy
  ⟨1, 99, 2, true, true⟩, -- set_task_passive
  ⟨1, 120, 4, true, true⟩, -- ring_create
  ⟨1, 121, 1, true, true⟩, -- ring_enter
  ⟨1, 100, 2, true, true⟩, -- bind_sched_context_notification
  ⟨1, 114, 2, true, true⟩, -- irq_handler_get
  ⟨1, 115, 1, true, true⟩, -- irq_handler_set_notification
  ⟨1, 116, 0, true, true⟩, -- irq_handler_ack
  ⟨1, 117, 0, true, true⟩, -- irq_handler_clear
  ⟨1, 118, 1, true, true⟩, -- irq_control_revoke
  ⟨1, 106, 4, true, true⟩, -- asid_pool_make
  ⟨1, 110, 4, true, true⟩, -- ioport_issue
  ⟨1, 111, 2, true, true⟩, -- ioport_in
  ⟨1, 112, 3, true, true⟩, -- ioport_out
  ⟨1, 113, 1, true, true⟩, -- ioport_revoke
  ⟨1, 128, 2, true, true⟩, -- vcpu_bind
  ⟨1, 129, 1, true, true⟩, -- vcpu_inject
  ⟨1, 130, 4, true, true⟩, -- vcpu_inject_event
  ⟨1, 131, 1, true, true⟩, -- vcpu_pending
  ⟨1, 132, 3, true, true⟩, -- ept_map_frame
  ⟨1, 134, 2, true, true⟩, -- vcpu_inject_virq
  ⟨1, 133, 0, true, true⟩, -- ept_destroy
  ⟨1, 136, 4, true, true⟩, -- ept_retype
  ⟨1, 140, 2, true, true⟩, -- task_admit
  ⟨1, 141, 2, true, true⟩, -- task_set_cspace
  ⟨1, 142, 2, true, true⟩, -- task_set_vspace
  ⟨1, 143, 3, true, true⟩, -- vspace_map_frame
  ⟨1, 146, 0, true, true⟩, -- frame_freeze
  ⟨1, 147, 3, true, true⟩, -- vspace_map_exec
  ⟨1, 148, 1, true, true⟩, -- vspace_donate_table
  ⟨1, 144, 1, true, true⟩, -- tcb_set_ipc_buffer
  ⟨1, 149, 1, true, true⟩, -- rvcpu_set_regs
  ⟨1, 152, 1, true, true⟩, -- rvcpu_regs
  ⟨1, 153, 1, true, true⟩, -- rvcpu_inject
  ⟨1, 154, 1, true, true⟩, -- rvcpu_clear
  ⟨1, 155, 1, true, true⟩, -- rvcpu_exit_info
  ⟨1, 145, 1, true, true⟩, -- tcb_bind_vspace
  ⟨1, 150, 2, true, true⟩, -- driver_report
  ⟨1, 151, 1, true, true⟩, -- driver_report_read
  ⟨2, 1, 0, false, true⟩, -- yield
  ⟨2, 2, 1, false, true⟩, -- exit
  ⟨2, 3, 2, false, true⟩, -- log
  ⟨2, 4, 3, false, true⟩, -- pci_read
  ⟨2, 5, 4, false, true⟩, -- pci_write
  ⟨2, 6, 2, false, true⟩, -- ipc_send
  ⟨2, 7, 2, false, true⟩, -- ipc_recv
  ⟨2, 8, 2, false, true⟩, -- dma_check
  ⟨2, 9, 0, false, true⟩, -- irq_poll
  ⟨2, 10, 3, false, true⟩, -- grant_query
  ⟨2, 11, 2, false, true⟩, -- port_in
  ⟨2, 12, 3, false, true⟩, -- port_out
  ⟨2, 39, 0, false, true⟩, -- notif_wait
  ⟨2, 40, 1, false, true⟩ -- kernel_gate
]

end Synthyrion.Spec

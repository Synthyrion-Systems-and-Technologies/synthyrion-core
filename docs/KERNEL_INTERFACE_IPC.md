# SYNTHYRION kernel interface -- IPC, notification, fault and scheduling-authority calls (lane KERNEL-IPC)

Status: **SUPERSEDED 2026-10-19: folded into `docs/kernel/SYNTHYRION_KERNEL_INTERFACE.md` section 2.3** (the `dom-storage` lane landed). This file is kept, not deleted, as the record of the first draft; edit the main document. Numbers are *stable* once a gate carries them.

### 2.3 Kernel IPC and scheduling-authority calls (lane KERNEL-IPC, owner ruling SEL4-FEATURES-1 of 2026-10-19)

These are the microkernel model's calls (`crates/microkernel/src/ipcx.rs`, a `Kernel` method each). Every one takes a `SealedCap` the kernel minted and verifies it (authentic,
unrevoked, right kind, object and rights) BEFORE acting; a refusal changes nothing. They are not `synthyrion_abi::Syscall` selectors: that enum is matched exhaustively by other crates,
so growing it is a coordinated change. The numbers below are RESERVED for their place on a gate (block 32..=47, clear of the domain gate's 1..=12 in 2.1) and are *stable* once a gate
carries them. Results use `SysResult` (`Ok(n)`, `Denied`, `Invalid`, `WouldBlock`, `Bounced`).

| nr | call | capability presented | result |
|---|---|---|---|
| 32 | `set_partition_schedule_sealed(cap, windows)` | schedule authority: `sealed_schedule_cap`, kind Task, object `SCHEDULE_OBJECT` (0), right WRITE | `Ok(windows)`; `Denied` without the authority; `Invalid` for an empty schedule, a zero-tick window or a window naming partition 0 |
| 33 | `reset_partition_schedule_sealed(cap)` (PARTITION-RESET-1) | **the same capability as 32**, checked by the same function | `Ok(windows removed)`, after which `schedule_partitioned` is exactly `schedule_2tier`; `Denied` without the authority; `Invalid` when no schedule is installed |
| 34 | `call(caller, ep, msg, caps)` | an endpoint capability over the callee with WRITE (and GRANT if `caps` is not empty) | `Ok(0)` and the caller is BLOCKED until the callee answers; read the outcome with `take_call_result`. `Denied`: not WRITE / not verified / capabilities without GRANT or a carried capability that does not verify. `Invalid`: unknown caller or callee, a call to oneself, a caller already blocked or holding an uncollected result, more than `MAX_XFER_CAPS` (3) capabilities. A refusal queues nothing and blocks nobody |
| 35 | `reply(replier, reply_cap, msg, caps)` | the one-shot reply capability `receive` handed over (kind Endpoint, object above bit 63, right WRITE; GRANT iff the call's endpoint capability held it) | `Ok(0)`: the slot is consumed and the caller wakes with `CallResult::Replied { msg, caps }`. `Invalid`: already used, or the caller died. `Denied`: not a reply capability, or presented by a task it was not issued to, or capabilities carried without GRANT. A refused reply consumes nothing |
| 36 | `send_caps(sender, ep, msg, caps)` | as 34 | `Ok(0)`, never blocks; with no capabilities it is a plain `Send`. A message that carries capabilities is read only by `receive` (the word-only `Recv` answers `Denied` and leaves it queued) |
| 37 | `receive(who, cap)` | a READ capability over the caller's own endpoint | `Ok(Received::{Empty, Msg{from,msg,caps}, Call{from,msg,reply,caps}, Bounced(msg)})`; a carried capability revoked while queued is not delivered; `Err(Denied)` / `Err(Invalid)` |

Rules for these four (each is a tested property, see `crates/microkernel/tests/kernel_ipc.rs`): a reply capability is **single use** (a copy is dead after the first use and can never answer a later call); it is **bound to the task it was issued to**; it is **revoked when the caller dies**
(and a call the callee had not yet read is taken back out of its queue); when the callee dies unanswered the caller wakes with `CallResult::Aborted`; a task blocked in a call is woken only by its answer (not by a message, not by `set_runnable`);
a capability travels only over an endpoint capability that holds GRANT, and a reply may carry one only if the call could.


#### Notification objects (feature #2)

A notification is a word of badge bits. The badge is fixed by whoever minted the signal capability (`sealed_signal_cap(notification, badge)`, badge never 0), never chosen by the signaller.
Capability objects are tagged in the top bits so they can never be mistaken for a task endpoint: wait capability = kind Endpoint, object `0x4000_0000_0000_0000 | id`, right READ; signal capability = kind
Endpoint, object `0x6000_0000_0000_0000 | slot`, right WRITE; reply capability (above) = object `0x8000_0000_0000_0000 | slot`; interrupt line = kind Device, object = the line number.

| nr | call | capability presented | result |
|---|---|---|---|
| 38 | `signal(caller, sig_cap)` | a signal capability | `Ok(0)`: the capability's badge is OR-merged into the word (bits, not counts), the first waiter is woken, and the bound task is woken. `Denied` for anything but a genuine signal capability; `Invalid` for an unknown caller |
| 39 | `wait(who, wait_cap)` | a wait capability (READ) | `Ok(word)` (never 0) and the word clears; with no pending word the task BLOCKS and the answer is `WouldBlock` (woken only by a signal; an ordinary message or `set_runnable` does not wake it; it calls `wait` again to collect). `Denied` / `Invalid` |
| 40 | `bind_notification(task_cap, wait_cap)` | a Task capability with WRITE over the task, and a wait capability | `Ok(0)`; one notification per task and one task per notification (`Invalid` otherwise). A bound task's `receive` returns `Received::Signal(word)` AHEAD of queued messages |
| 41 | `unbind_notification(task_cap)` | a Task capability with WRITE | `Ok(0)`; `Invalid` when nothing is bound. The binding can then be passed to another task |
| 42 | `bind_irq(irq_cap, sig_cap)` | the line's Device capability with WRITE, and a signal capability | `Ok(0)`; `Invalid` if the line is bound. This is how a hardware interrupt reaches a ring-3 driver domain |
| 43 | `unbind_irq(irq_cap)` | the line's Device capability with WRITE | `Ok(0)`; `Invalid` if not bound |

Kernel-side (no task capability; the trap path and boot code call these): `create_notification()`, `irq_fired(line)` (signals the line's bound capability; a revoked capability drops the binding and returns `false`). A task that exits leaves every wait queue and unbinds.

#### Fault delivery (feature #3)

A task that faults is SUSPENDED (never dispatched, not resumed by a message or `set_runnable`), and its fault message is queued at its registered handler, which may be in another address space.
The kernel's trap path reports the fault with `raise_fault(task, Fault { kind, addr, ip })`; the handler reads it with `receive` as `Received::Fault { task, fault, reply }` and ends the suspension by `reply` (the task resumes and reads the
resume word with `take_fault_resume`) or by `restart_task`. Fault kinds and their message words (stable): 1 `PageRead`, 2 `PageWrite`, 3 `PageExec`, 4 `UnknownSyscall` (`addr` = the number), 5 `UndefinedInstruction`.
Wiring the CPU's #PF / #UD / unknown-syscall paths in `kernel_legacy` / `boot_uefi` to `raise_fault` is NOT part of this lane (those files belong to other lanes); the model and its tests are.

| nr | call | capability presented | result |
|---|---|---|---|
| 44 | `set_fault_handler(task_cap, handler_ep)` | a Task capability with WRITE over the faulting task, and an Endpoint capability with WRITE over the handler | `Ok(0)`; replaces an earlier registration. `Denied` without both; `Invalid` for an unknown task or handler, or a task as its own handler. A refusal registers nothing |
| 45 | `clear_fault_handler(task_cap)` | a Task capability with WRITE | `Ok(0)`; `Invalid` when none is registered |
| 46 | `restart_task(task_cap)` | a Task capability with WRITE over a fault-suspended task | `Ok(0)`: the suspension ends, the fault's reply capability dies, an unread fault report is taken back out of the handler's queue, the restart is counted (`restarts`), the task runs. `Invalid` for a task not suspended by a fault |
| (35) | `reply(handler, reply_cap, word, [])` | the one-shot reply capability from `Received::Fault` (WRITE, never GRANT) | `Ok(0)`: the task resumes; as for a call, single use and bound to the handler |

Kernel-side: `raise_fault(task, fault) -> FaultDisposition::{Delivered{handler}, Killed, NotRunning}`. With no live handler the task is **killed** (the platform's behaviour before this existed, now explicit); a task blocked in a call, waiting on a
notification or already suspended is `NotRunning`. When a handler exits, every task suspended on it is killed (nobody remains who could restart it) and the registrations that named it are cleared.

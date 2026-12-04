# SYNTHYRION kernel interface (the surface software on top uses)

Status: **DRAFT 2, 2026-10-19** (draft 2 adds the UEFI host, the info page and per-window IOMMU unmap) (lane KERNEL-FINISH, MICROKERNEL-REAL-1; owner KERNEL-OSS-1: "easy for other software to build on"). Every line below names the
source it was read from. Anything marked **(planned)** is not in the kernel yet and is not part of the stable surface. Numbers marked *stable* are
append-only once the kernel is released.

The kernel is a microkernel: CPU ring 0 holds the kernel only. A program on top is a **ring-3 domain** (a driver, a file-system service, a network service,
an application). It owns a private address space, holds **capabilities**, and talks to the kernel with **system calls** and to other domains with **IPC**.

## 1. Domains: what a program is

| fact | value | source |
|---|---|---|
| privilege | CPU ring 3 (CS 0x2B, SS 0x33), IOPL 0, no port I/O, no privileged instruction | `domain.rs` (`load_image`), `user_as.rs` |
| image | a flat binary linked at its fixed address, with a 56-byte header | `domains/dom_usb/link.ld` |
| memory | only the pages the kernel mapped user in the domain's own page tables: image, granted MMIO pages, granted DMA pages, one read-only time page. Every other page of the machine is supervisor-only in those tables (a touch is a CPU `#PF`) | `domain.rs::build_tables` |
| W^X | code pages read+execute, data/bss/stack read+write+NX; never both | `domain.rs::build_tables` |
| fault | a CPU fault at CPL 3 stops that domain only; the kernel records vector, CR2, RIP and keeps running | `domain.rs::on_fault` |
| hang | a domain that runs more than 4 timer ticks (about 220 ms) without yielding is stopped | `domain.rs::on_tick` |
| restart | the host restarts a stopped domain from a fresh image under a restart budget; at zero the domain is Dead and its grants are revoked | `synthyrion_driver::domain::DomainHost::may_restart` |

Image header (little endian u64 words at the link address): `0` magic `"IOADOM01"` (`0x31304d4f44414f49`), `1` entry, `2` end of code (page aligned), `3` end of
initialised data, `4` end of image, `5` initial stack top, `6` reserved.

## 2. System calls

Two gates exist. The domain gate is a software interrupt (`int 0x81`, DPL 3). The kernel gate is entered with the `syscall` instruction (section 9), not by an interrupt.

### 2.1 `int 0x81`: the domain gate (driver domains; **stable**)
Registers: `rax` = number, `rdi`, `rsi`, `rdx`, `r10` = arguments. Result in `rax`. Every other register is preserved. A refused call returns `0xFFFFFFFFFFFFFFFF` (`REFUSED`)
and the kernel logs `DOM-REFUSED <domain> <reason>` (reasons are the strings in section 5). Source of truth: `crates/synthyrion_driver/src/domain.rs` (`DSys`), handler `domain.rs::dom_syscall`.

| nr | name | arguments | result |
|---|---|---|---|
| 1 | `Yield` | none | 0; the domain resumes on its next slice |
| 2 | `Exit` | `rdi` = status | does not return; status 0 = finished, anything else counts as a fault for the restart budget |
| 3 | `Log` | `rdi` = pointer into the domain's own memory, `rsi` = length (max 200) | 0, or REFUSED if the pointer is not wholly inside the image |
| 4 | `PciRead` | `rdi` = bus<<16 \| dev<<8 \| func, `rsi` = offset, `rdx` = width 1/2/4 | the value, or REFUSED |
| 5 | `PciWrite` | as `PciRead` plus `r10` = value | 0 or REFUSED. Only the command register (16-bit write of bits 0, 1, 2, 10) and the interrupt-line byte are writable; BARs, ROM and capabilities never |
| 6 | `IpcSend` | `rdi` = endpoint, `rsi` = pointer to 16 bytes | 0, or REFUSED (not granted, or the ring is full and the message was dropped and counted) |
| 7 | `IpcRecv` | `rdi` = endpoint, `rsi` = pointer to a 16-byte buffer | 1 = a message was copied, 0 = none (REFUSED if not granted). *The kernel-to-domain direction is not wired in the firmware kernel yet* **(planned)** |
| 8 | `DmaCheck` | `rdi` = physical address, `rsi` = length | 0 if the buffer is wholly inside a DMA window this domain holds, else REFUSED |
| 9 | `IrqPoll` | none | bit mask of pending interrupt lines granted to the domain; clears what it returns |
| 10 | `GrantQuery` | `rdi` = kind (1 PCI function, 2 MMIO, 3 DMA, 4 IRQ, 5 shared window), `rsi` = index among that kind's grants, `rdx` = field (0 base/id, 1 length, 2 flags: bit 0 = a shared window is writable) | the value, or REFUSED when there is no such grant. A PCI function is `bus<<16 \| dev<<8 \| func`. A domain learns its own grants this way, never from constants (DOM-STORAGE) |
| 39 | `NotifWait` | none | the badge word of the interrupt lines that fired (never 0); parks the domain until one does (see 2.3). Needs the kernel's `domain_ipc` feature |

### 2.2 `int 0x80`: the firmware kernel's proof-harness call (**not the kernel gate**; not in the UEFI release image)
**Correction 2026-11-10:** this section describes only the older firmware-kernel harness. The kernel gate that applications use is entered with the `syscall` instruction and has NO software-interrupt vector (owner ruling 2026-10-23; section 9 below); the UEFI release image has no `int 0x80` entry. Read the rest of this section as history of the harness.

`rax` selects: 0 `SYS_EXIT` (return to the kernel caller), 3 `SYS_EXIT_TASK` (scheduled task ends), 4 `SYS_XREAD`, 5 `SYS_R3REGS`, 6 `SYS_R3XMM`, any
other value is the demo "hello" call that records the caller's CPL. These are proof-harness calls (`isr_stubs.rs`). The capability-checked ABI an application
will use is the typed one in `crates/synthyrion_abi/src/lib.rs` (`Syscall`: Yield 0, Send 1, Recv 2, MapMemory 3, Unmap 4, VaultOp 5, Exit 6) with
`SealedRequest` and `authorize_sealed`. Wiring `synthyrion_abi::Syscall` onto a real gate for applications is **(planned)**; until then applications are driven
through the app-store ELF path (`ring3_run.rs::run_elf_process`) and are not part of the stable surface.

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
resume word with `take_fault_resume`) or by `restart_task`. Fault kinds and their message words (stable): 1 `PageRead`, 2 `PageWrite`, 3 `PageExec`, 4 `UnknownSyscall` (`addr` = the number), 5 `UndefinedInstruction`, 6 `CpuException` (any other CPU exception at user level; `addr` = the vector).
Wiring the CPU's #PF / #UD / unknown-syscall paths in `kernel_legacy` / `boot_uefi` to `raise_fault` is NOT part of this lane (those files belong to other lanes); the model and its tests are.

| nr | call | capability presented | result |
|---|---|---|---|
| 44 | `set_fault_handler(task_cap, handler_ep)` | a Task capability with WRITE over the faulting task, and an Endpoint capability with WRITE over the handler | `Ok(0)`; replaces an earlier registration. `Denied` without both; `Invalid` for an unknown task or handler, or a task as its own handler. A refusal registers nothing |
| 45 | `clear_fault_handler(task_cap)` | a Task capability with WRITE | `Ok(0)`; `Invalid` when none is registered |
| 46 | `restart_task(task_cap)` | a Task capability with WRITE over a fault-suspended task | `Ok(0)`: the suspension ends, the fault's reply capability dies, an unread fault report is taken back out of the handler's queue, the restart is counted (`restarts`), the task runs. `Invalid` for a task not suspended by a fault |
| (35) | `reply(handler, reply_cap, word, [])` | the one-shot reply capability from `Received::Fault` (WRITE, never GRANT) | `Ok(0)`: the task resumes; as for a call, single use and bound to the handler |

Kernel-side: `raise_fault(task, fault) -> FaultDisposition::{Delivered{handler}, Killed, NotRunning}`. With no live handler the task is **killed** (the platform's behaviour before this existed, now explicit); a task blocked in a call, waiting on a
notification or already suspended is `NotRunning`. When a handler exits, every task suspended on it is killed (nobody remains who could restart it) and the registrations that named it are cleared.

#### On the domain gate (`int 0x81`): what is wired today (feature `domain_ipc` of `kernel_legacy`)

| gate nr | call | what it does | proof |
|---|---|---|---|
| 39 | `NotifWait` (`DSys::NotifWait`, `synthyrion_domrt::notif_wait`) | returns the badge word of the interrupt lines that fired since the last wait (bit n = the n-th line the domain is bound to), never 0; with none pending the domain is **parked** and not scheduled until one fires. Waiting also re-opens the lines that fired, so clear the device's own cause first. Refused (`bad-syscall`, `notif-wait-without-binding`) when the domain holds no binding | `proofs/dom_ipc_proof.py` scenarios `irq` / `noirq` |

* **Interrupts.** The OHCI controller granted to `dom_usb` has its PCI interrupt line bound (`bind_irq`) to a signal on the domain's notification. The interrupt service routine only masks the line (level-triggered), ends the interrupt and notes it; the kernel thread turns the note into `irq_fired` (the ISR touches no microkernel state). `dom_usb` built with `irq_notify` arms the controller's retire interrupt and waits instead of polling.
* **Faults.** A CPU fault taken at CPL 3 in a domain becomes `raise_fault` (a #PF is `PageRead` / `PageWrite` / `PageExec` from the error code, #UD is `UndefinedInstruction`, any other vector is `CpuException` with the vector as the address). The fault message goes to the kernel's supervisor task, the registered handler of every domain; the host restarts the domain **only after** the supervisor's `restart_task` (the restart budget still applies). Proof: scenarios `fault` / `nosup`.
* Not wired: `boot_uefi`'s domain host (it has none yet; the kernel lane owns it), EHCI interrupts (EHCI stays polled), and a domain as the handler (the handler today is a kernel task).

## 3. Capabilities

A capability = (object kind, object id, rights). Kinds: `Memory`, `Endpoint`, `Device`, `Vault`, `Task` (`synthyrion_caps::ObjKind`). Rights bits (`synthyrion_caps::Rights`):
READ 1, WRITE 2, EXECUTE 4, MAP 8, GRANT 16, SIGN 32, DECRYPT 64. A capability can only be narrowed (`attenuate`), never widened. The unforgeable form is
`synthyrion_capauth::SealedCap` (HMAC-sealed by a kernel `CapAuthority`; `verify` also refuses revoked ones); a bare `Cap` is only the rights algebra.

### 3.1 Driver-domain grants (what the host gives a domain at start; `synthyrion_driver::Resource`)
| grant | meaning | enforced by |
|---|---|---|
| `PciFn { bus, dev, func }` | config space of that one function | `check_pci` on every `PciRead`/`PciWrite` |
| `Mmio { base, len }` | the pages of a device register window | CPU: those 4 KiB pages are user pages, nothing around them is |
| `Port { base, len }` | an I/O port range | mediated port calls (firmware-kernel QEMU proofs, via its `int 0x80` harness; see 2.2); a domain has no `in`/`out` |
| `Irq(line)` | one interrupt line | `IrqPoll` returns only granted lines |
| `Shared { base, len, rw }` | a window of ordinary RAM several domains (and the kernel) hold BY NAME, each read-only or read-write: a mailbox or sector buffer. Never overlaps an MMIO or DMA grant or another window | CPU: those pages are user pages (without W for a read-only holder) in each holder's tables and supervisor-only in every other domain's: a touch is a `#PF` |
| `Dma { base, len }` | a RAM window the device may read/write | CPU side: user pages. **Device side: bounded only where an IOMMU is programmed from the grant** (VT-d on the UEFI path **(planned for the domains)**; none on the firmware kernel: `domstat` prints `dma-device-side=UNBOUNDED(no-iommu)`) |

No two domains may hold overlapping grants (`DomainHost::grant` refuses with `Conflict`).

## 4. IPC

A message is exactly 16 bytes. An endpoint is a number 0..31; a domain holds a send mask and a receive mask (`grant_endpoints`). Rings are bounded and **drop and count**
when full (`MsgRing`, `dropped`); a domain never blocks on a slow client. The kernel's input endpoint (0) carries the USB domain's HID events:

| tag byte 0 | meaning | bytes |
|---|---|---|
| 1 | bring-up result | `[1, mouse_up, keyboard_up]` |
| 2 | mouse event | `[2, buttons (bit0 left, bit1 right, bit2 middle), dx lo, dx hi, dy lo, dy hi]` (i16 little endian) |
| 3 | keyboard boot report | `[3, r0 .. r7]` (the 8-byte USB HID boot report) |

Source: `domains/dom_usb/src/main.rs`, `domain.rs::drain_ring`.

**Domain-to-domain endpoints and shared windows (DOM-STORAGE, 2026-10-19).** The hub holds one ring per endpoint (`synthyrion_driver::domain::DomainHost::{ipc_send, ipc_recv}`, 64 messages deep, drop-and-count when full). A domain sends
where it holds the send right and receives where it holds the receive right (`grant_endpoints`); the kernel (ring 0) reads and writes any endpoint. A restarted domain begins
with empty request queues (what it had not answered is lost; its clients retry); a first start keeps what was queued for it. Bulk data (sectors, frames, file contents) does
not travel in 16-byte messages: it goes through a SHARED WINDOW the two parties both hold, and the message names the slot (`create_shared`, `grant_shared`, page tables built per
holder). `domains/dom_echo` is the worked example (a request on endpoint 4, the pattern inverted in place in a read-write window, a reply on endpoint 5; a second read-only
window; found with `GrantQuery`); `proofs/dom_multi_proof.py` proves it together with the USB domain.

## 5. Refusal names (stable strings on the serial line)

`unknown-domain`, `bad-syscall`, `pci-fn-not-granted`, `pci-fn-owned-by-another-domain`, `bar-write`, `rom-write`, `write-outside-command-register`,
`command-bits-not-the-drivers`, `bad-width`, `unaligned`, `out-of-range`, `dma-outside-window`, `dma-owned-by-another-domain`, `endpoint-not-granted`, `ipc-ring-full`,
`pointer-outside-domain`, `shared-window-not-granted`, `shared-window-read-only` (`synthyrion_driver::domain::Refusal::label`, `synthyrion_driver::CfgDenied::label`). Lifecycle lines: `DOM-GRANT`, `DOM-START`, `DOM-STOP`, `DOM-FAULT`,
`DOM-RESTART`, `DOM-DEAD`, `DOM-REFUSED`.

## 5b. The two hosts and the info page

The same domain image runs on both boot paths (`boot_legacy/kernel_legacy/src/domain.rs`, `boot_uefi/src/domain.rs`). What differs, and what a domain may rely on:

| | firmware kernel (desktop) | UEFI (test server) |
|---|---|---|
| page tables | private, rebuilt from the live ones each slice | private, built FROM NOTHING once per start: the machine's RAM identity-mapped supervisor-only in 2 MiB pages, plus exactly the granted pages user (never cloned from the firmware's tables: see the test server note below) |
| image frames | identity (the image is linked at its physical address) | frames the host allocated, mapped at the link address |
| interrupts in a domain | IF=1, slice timer stops a domain that runs 4 ticks without yielding | IF=0: **no preemption**; a domain that never yields stops the box until the platform watchdog resets it |
| time | PIT tick count at word 0 of the info page | `rdtsc` and the TSC rate (word 1) |
| device DMA bound | none (no IOMMU code) | VT-d: each controller is confined to its own DMA window by `vtd_confine` |

The **info page** (read-only, user, at `0x01FFF000`, 8-byte words): 0 = tick count (firmware) / unused, 1 = TSC rate in Hz (0 on the firmware kernel), 2 and 3 = the OHCI and EHCI DMA bases the host allocated (0 = the driver's built-in constants), 4 = a proof-only victim page, 5 = a proof-only kernel address. `synthyrion_domrt::info(i)` reads them.

**Per-window IOMMU unmap (IOMMU-UNMAP-1).** `iommu::vtd::Tables::unmap(domain_root, iova)` removes ONE 4 KiB mapping (`NotMapped` / `BadAddress` / `Conflict` by name); `commit_unmap` then issues a domain-selective IOTLB invalidation (IIRG = 2, DID). The UEFI host's `vtd_unmap(bus, devfn, base, len)` revokes a window from a confined function's domain without detaching the function: a device DMA to it then faults and is recorded. Without the invalidation a cached translation keeps serving the window (proved: the planted build leaves it out and the DMA still lands).

**What the test server taught the UEFI host (2026-10-19, measured on silicon, each one a defect the QEMU rehearsal could not show).**

1. *The firmware's live page tables are not a safe thing to walk.* On the test server they contain present, non-leaf entries that name non-table pages (0x0409_0000_0000, 0x006e_0000_0000 on a 32 GB machine); reading them took a #PF in ring 0 and a bounded walk still cloned 600 pages of garbage. The domain's address space is now built from nothing (RAM supervisor-only, granted pages user).
2. *`EFER.NXE` is not guaranteed.* The test server firmware leaves it clear, so a page-table entry with bit 63 set is a reserved-bit fault, not a no-execute page: the domain's first `push` onto its NX stack page faulted nine restarts in a row. The host turns NXE on (CPUID 0x80000001:EDX[20]) and drops the bit from every mapping when the CPU lacks it.
3. *The USB legacy handoff is a platform act.* An EHCI under the PCH keeps its firmware-owned semaphore and SMI enables until somebody takes the controller. A domain may not write the capability list (the register policy allows the command register and the interrupt-line byte only), so the host performs the handoff before the domain starts (`synthyrion_driver::legsup::ehci_take`: ask, wait, then take it).
4. *With no serial cable the only evidence is what leaves the machine.* The host streams every finished log line to the storage server as it happens (`SYNTHYRIONRESULT DOMLIVE`), beats once a second while a domain runs (each beat kicks the stage watchdog), and keeps lines logged while a domain's tables are live until the next call made outside it, because the NIC registers are deliberately not mapped there.
5. *An idle EHCI issues no DMA at all.* An unmap or a blocked-DMA witness needs a live transfer: the `plant_dmaloop` / `plant_devdma` domains turn the periodic schedule on, and the witness is the remapping unit's fault record (an EHCI only READS a list, so the victim page cannot change).

**Interrupt delivery on the UEFI host (`domain_ipc`, `boot_uefi/src/domipc.rs`).** The host runs with IF = 0 and does not reprogram the firmware's interrupt controllers, so a controller's interrupt is sampled, not vectored: PCI Status bit 3 is the asserted INTx, the kernel samples it every lap, signals the bound notification through the microkernel (`irq_fired`), and masks the line at the device (Command bit 10) until the domain waits again (`DSys::NotifWait` = 39). The contract the domain sees is the firmware host's; the delivery is not a CPU vector. Faults at CPL 3 reach a supervisor task as fault messages, and the domain restarts only after the supervisor's decision. Fail-first: `dom_plant_noirq`, `dom_plant_nosup`; proofs `proofs/dom_ipc_proof.py --uefi --scenario irq|noirq|fault|nosup`.

## 6. Runtime for domain authors (`synthyrion_domrt`)

`domains/synthyrion_domrt` is the `no_std` runtime: `yield_now`, `exit`, `log_bytes`, `pci_read`, `pci_write`, `ipc_send`, `ipc_recv`, `dma_check`, `irq_poll`, `ticks` (reads the time page at
`0x01FFF000`, PIT ticks at about 18.2 Hz in the firmware kernel), a `PollDeadline`, a 192 KiB size-class heap, and the panic handler (a panic logs `DOM-PANIC` and exits non-zero).
A domain is built with `cargo build --release` for `x86_64-unknown-none` using `domains/.cargo/config.toml` and its own `link.ld`; the kernel embeds the flat image.

## 7. Inspecting a running kernel

Shell and remote (signed `synthyrion_ctl`) commands: `domstat` (state, starts, faults, kills, refusals, restart budget left, messages, ring drops), `domkill` (stop the USB domain at the
next slice; the host restarts it). Other kernel commands: `help`, `about`, `uptime`, `ticks`, `ps`, `mem`, `usbstat`, `lspci`, `disk`, `ls`, `install`, `net`, `serve`.

## 8. What is NOT in this surface yet

Application gate (2.2), per-domain IOMMU domains on both boot paths, the UEFI (test server) domain host, port I/O grants (DOM-RTL8168). Several domains at once, domain-to-domain endpoints, kernel-to-domain IPC and shared windows are in (DOM-STORAGE); the storage domains are section 9.
Each is listed in `docs/SYNTHYRION_KERNEL_V1_FINISH_LINE.md` / MICROKERNEL-REAL-1 as work, and this file is updated in the same commit that lands it.

## 9. The ABI definition, the client crates and the guest link (KERNEL-API-1 / blocker B21; lane DOM-RTL8168, 2026-10-20)

**One source.** Every call number is a row of `crates/synthyrion_abi/src/def.rs` (`CALLS`): gate, stable selector, name, the ABI minor it first appeared in, the capability it presents, its arguments
(register order) and its result. ABI version **2.0**. A row is never edited or removed (`crates/synthyrion_abigen/abi_golden.txt` pins it; a changed or missing row fails `tests/drift.rs`); a new call is a new row.
Two gates: the **domain gate** (`int 0x81`, wired, 13 rows: section 2.1) and the **kernel gate** (entered with the `syscall` instruction, no software-interrupt vector; selectors and conventions fixed; the row count and the wired count are in the generated API reference, this paragraph's older figures of 57 rows and "no trap vector wired yet" are superseded; it began with 57 rows: the typed `synthyrion_abi::Syscall` 0..6,
the IPC / notification / fault / scheduling calls 32..46 of section 2.3, and 47..81 for what the SEL4-EQUIV and B14 lanes built: **47 `move_task_partition`, 48 `retype`, 49 `revoke_untyped_step`, 50 `destroy_root_untyped`, 51 `create_sched_context`, 52 `bind_sched_context`, 53 `unbind_sched_context`** (selectors CONFIRMED by SEL4-EQUIV as matching its calls; `retype` kind 0 = Frame, n > 0 = Untyped{frames: n}), and **54 `reply_recv`, 55 `mint_badged_endpoint`, 56 `set_task_priority`, 57 `set_task_mcp`, 58 `set_task_mcp_sealed`, 59 `clear_task_priority_sealed`** (badged endpoints, strict priorities 0..=255 with a maximum controlled priority; `receive` can now return `BadgedMsg` / `BadgedCall`). and **60 `cnode_install_initial`, 61 `cnode_copy`, 62 `cnode_mint`, 63 `cnode_move`, 64 `cnode_mutate`, 65 `cnode_delete`, 66 `cnode_revoke_step`, 67 `cnode_lookup`, 68 `slot_send`** (CNodes, capability slots and the derivation tree; arguments that do not fit four registers travel as a record of little-endian u64 words in the caller's memory: install_initial `{kind, object, rights, badge}`, mint `{mask, badge}`, mutate `{mask, has_badge, badge}`, lookup writes `{empty, kind, object, rights, badge}`). `retype`'s `kind` argument is `0` = Frame, `n` = Untyped{frames: n}, `RETYPE_KIND_CNODE_FLAG (1 << 32) | bits` = CNode{bits}. and the hypervisor objects of B14 (`microkernel/src/vcpu.rs`, `SYNTHYRION_KERNEL_INTERFACE_VCPU.md`): **69 `hv_protect`, 70 `ept_create`, 71 `ept_map`, 72 `ept_unmap`, 73 `ept_access`, 74 `vcpu_create`, 75 `vcpu_set_regs`, 76 `vcpu_regs`, 77 `vcpu_exit_info`, 78 `vcpu_start`, 79 `vcpu_destroy`, 80 `vcpu_state`, 81 `vcpu_exit_count`**. Capability results (`ept_create`, `vcpu_create`) are written at `out_ptr`, as for `retype`. Register files travel as 18 u64 words (rip, rsp, rflags, rax rcx rdx rbx rbp rsi rdi r8..r15), exit info as 5 (reason, qualification, gpa, rip, instr_len). B14 CONFIRMED these selectors against `vcpu.rs`. `ept_access`'s `access` is one EPT bit (exactly one of R=1, W=2, X=4: Read / Write / Execute); `vcpu_create` takes the HV capability (WRITE) in `rdi` and the EPT (READ) and task (WRITE) capabilities by pointer; `vcpu_set_regs` answers INVALID while the state is Running or Dead; `reply` 35 with word 0 resumes the guest and any other word stops it. HvError words 3 and 4 are never produced (3 and 4 stay WOULD_BLOCK / BOUNCED). Status words gain EXHAUSTED 5, ALREADY_MAPPED 6, WRITE_EXECUTE 7, HITS_PROTECTED 8, UNMAPPED 9, PROTECTION 10 (`HvError` / the EPT walk answers); EPT bits R=1 W=2 X=4; `vcpu_state` answers Stopped 0, Runnable 1, Running 2, Waiting 3, Dead 4. The VMM uses the existing `set_fault_handler` 44, `receive` 37 (fault kind 7 = VmExit) and `reply` 35; `vcpu_enter`, `vcpu_exited` and `vcpu_poll` are trap-path only and have NO selector. 57 kernel-gate rows and 13 domain-gate rows, 70 calls in all). Kernel-gate registers: `rax` = selector,
`rdi` = the ADDRESS (cptr) of the presented capability in the caller's own capability table (0 = none; ABI 2.0), `r9` = its depth in bits (1 to 64), `rsi, rdx, r10, r8` = arguments; result `rax` = status (OK 0, DENIED 1, INVALID 2, WOULD_BLOCK 3, BOUNCED 4), `rdx` = value.

**ABI 2.0 (DISPATCH-1, owner rulings CAPS-SEL4-MODEL-1 / ABI-CPTR-1) changes how a capability is presented, so it is a new MAJOR version.** `rdi` is no longer a pointer to sealed bytes: it is a capability ADDRESS (`cptr`) in the CALLER'S OWN CSpace and `r9` is its depth in bits (1 ..= 64); every capability-valued argument of one call is a cptr resolved at that same depth; a capability a call creates is installed in a CNode slot the caller names. Sealed capabilities never leave the kernel. The old convention (a pointer to sealed bytes) was never wired, so nothing broke. The dispatcher is `microkernel::gate` (`Kernel::kernel_gate`): it serves exactly the rows marked `Wired` (first batch: **0 `yield`, 1 `send`, 2 `recv`, 3 `map_memory`, 4 `unmap`, 6 `exit`, 34 `call` without a capability list, 38 `signal`**) and answers every other selector `NOT_WIRED` (17) and changes nothing. New status words: `NOT_WIRED` 17 and `LOOKUP` 18 (14 to 16 are the IO-space words NO_IOMMU, BUSY, HARDWARE that landed first) (the address named nothing the caller holds: no root, a guard that does not match, an empty slot); a depth the CSpace cannot satisfy is `INVALID`, a slot holding the wrong kind of capability or too few rights is `DENIED`. The rows that still read "pointer to a sealed capability" in their descriptions are being converted family by family as they are wired.

**The entry is `syscall` ONLY; there is NO `int 0x80` (owner ruling 2026-10-23: the images use LSTAR, seL4's x86-64 entry is `syscall`, and a second vector is a second attack surface to prove).** DISPATCH-1 3b/3c/3d: `synthyrion_hal::synthyrion_gate_stub` captures `rax` (selector), `rdi` (cptr), `r9` (depth) and `rsi, rdx, r10, r8`, calls the kernel gate, returns `rax` = status and `rdx` = value, and scrubs every other register before `sysretq`. The caller's memory is reached by WALKING ITS PAGE TABLES (`microkernel::UserSpace`: USER and WRITABLE ANDed down the walk, canonical lower half only, every page validated before a byte moves). Proven on the booted image by `boot_uefi --features gate_scene` (`proofs/gate_uefi_proof.py`; `smp_x86_matrix.py --gate` at -smp 2, 4 and 8; VM, QEMU TCG): a CPL-3 program calls yield, exit, signal, retype, cnode_mint / delete / lookup / revoke_step and the refusals (a missing right, a kernel pointer, depth 0 and 257, an unserved selector). NOT yet exercised from ring 3 on an image: send, recv, call, map_memory and unmap (host-tested only; the boot capabilities hold no endpoint), and any task switch on this entry (a yield resumes the caller; a blocking call retires it in this harness).

B5 (lane X86-KERNEL) adds **82 `tcb_suspend`, 83 `tcb_resume`, 84 `tcb_write_registers`, 85 `tcb_read_registers`, 86 `tcb_configure`** (the TCB operations over a Task capability; semantics in `SYNTHYRION_KERNEL_INTERFACE_TCB_BOOT.md`; the kernel gate now has 62 rows).

KERNEL-EXEC-MAP-1 (lane X86-KERNEL) adds **87 `map_frame`, 88 `freeze_frame`** (map a retyped frame into a task, W^X by capability: a writable mapping needs an UNFROZEN frame, an executable one a FROZEN frame plus the map-exec authority, never both; `freeze_frame` drops the frame's write right for good). Status words: Denied 1, Invalid 2, Occupied 6, WriteXorExecute 7, NotFrozen 9, Frozen 10. The kernel methods (`Kernel::map_frame`, `Kernel::freeze_frame`) are proven in `microkernel/tests/sel4_equiv.rs`; the selectors are defined here and generated into `synthyrion_client` and the C header; the trap-path dispatcher does not route them yet (the dispatcher change B2 names as remaining), so the rows are `Defined`, not `Wired` (the kernel gate now has 64 rows).

B13 (lane X86-KERNEL) adds **89 `asid_assign`, 90 `frame_flush`, 91 `frame_unify`, 92 `frame_unmap`** (ASID pools, cache-maintenance plans and unmapping a frame by its capability; semantics and what is proven in `SYNTHYRION_KERNEL_B13_ASID_LARGE_FRAMES_CACHE.md`; the kernel gate now has 68 rows) and three new `retype` kinds: `RETYPE_KIND_LARGE_FRAME_FLAG | 1` = a 2 MiB frame, `| 2` = a 1 GiB frame, `RETYPE_KIND_ASID_POOL_FLAG | pcids` = an ASID pool. New status words: `FrozenOverlap` 11 (a large frame over frozen code), cache calls `Empty` 12 and `OutOfFrame` 13. Like rows 87/88 these are `Defined`, not `Wired`: the trap-path dispatcher (the B2 remainder) does not route them yet.

F10 (lane B0-FS, IOMMU-TITAN-1) adds **93 `iospace_create`, 94 `iospace_attach_device`, 95 `iospace_map`, 96 `iospace_unmap`, 97 `iospace_invalidate`, 98 `iospace_destroy`** (the DMA address spaces of the IOMMU as capability-gated calls; semantics, the decoder `Kernel::syscall_iospace` and what is proven in `SYNTHYRION_F20_KIOMMU_2026-10-22.md`). The IOMMU authority is held only by the root task and is never minted outside the boot. New status words, appended: `NO_IOMMU` 14, `BUSY` 15, `HARDWARE` 16 (11 to 13 are the B13 words above and are not reused); the other causes reuse the generic words (Denied 1, Invalid 2, Exhausted 5, `ALREADY_MAPPED` 6, `WRITE_EXECUTE` 7, `UNMAPPED` 9). **WIRED 2026-10-25 (lane KERNEL-IOMMU, `SYNTHYRION_F20_F19_GATE_WIRING_2026-10-25.md`): rows 93-98 are served by the kernel gate in ABI 2.0 form (`rdi` = the cptr, `r9` = the depth; the IOMMU authority and the frame are cptr arguments too; `write` is 0 or 1) and call the `cs_iospace_*` methods.**

F19 (lane KERNEL-IOMMU) adds **110 `ioport_issue`, 111 `ioport_in`, 112 `ioport_out`, 113 `ioport_revoke`** (x86 I/O port ranges as capability objects: the IOPortControl, held only by the root task, issues IOPort capabilities over ranges; revoke withdraws them; the decoder is `Kernel::syscall_ioport`; semantics, refusals and limits in `SYNTHYRION_F19_IOPORT_2026-10-24.md`). Selectors 110-115 belong to this lane. Status words reuse the generic ones (Denied 1, Invalid 2, Exhausted 5, `BUSY` 15 for a range that overlaps a live one). **WIRED 2026-10-25: all four are served by the kernel gate, the capability presented as the cptr at `r9` bits. `ioport_in` / `ioport_out` touch no port: an allowed access comes back as `After::Port(PortAccess)` for the arch layer to perform (an `in` puts the word it read in `rdx`); a refusal returns `After::Return` and carries no access. 111 and 112 are not ring-eligible (a ring entry cannot carry `After::Port`).**

F10 MCS 2/n (lane B0-FS) adds **99 `set_task_passive`** (schedule WRITE; `task`, `passive` = 0 or 1; `Ok(1)` when the task was passive before): a passive task has no time of its own and is dispatched only while it runs on a scheduling context, which a `call` donates (no new selector for the donation itself: it is the existing `call`/`reply`; the context returns when the call is answered or aborted). Semantics, what is proven and what is not: `SYNTHYRION_F10_MCS_DONATION_2026-10-23.md`. Like the other kernel-gate rows it is `Defined`: no trap vector carries it yet.

F10 MCS 4/n adds **100 `bind_sched_context_notification`** (schedule WRITE; `sched_context`, `notification`; `Invalid` unless the context has no owner, holder or notification and the notification exists and has no context): a passive task woken by a signal on the notification (as a waiter or as the task it is bound to) is lent the context until it waits again, exits, or the notification is destroyed. Semantics and limits: `SYNTHYRION_F10_MCS_NOTIF_2026-10-23.md`. `Defined`: no trap vector carries it yet.

**Generated from it, checked against it.**
* Rust client `crates/synthyrion_client` (`no_std`): `generated.rs` holds `sel_kernel::*` / `sel_domain::*` constants and one typed wrapper per call (`domain::port_out(&mut t, port, width, value)`,
  `kernel::send(&mut t, cap, msg)`) over a `DomainTransport` / `KernelTransport` (the crate is `forbid(unsafe_code)`: the `int 0x81` instruction stays in the domain runtime `synthyrion_domrt`, which implements `DomainTransport`; that impl is `synthyrion_domrt::Int81Gate`, so the generated client has its real consumer).
* C header `include/synthyrion_abi.h` in the exported tree (`crates/synthyrion_abigen/include/synthyrion_abi.h` in the development tree): version macros, `SYNTHYRION_SEL_<GATE>_<NAME>` selectors, status words, the `SYNTHYRION_CALLS(X)` table and the `synthyrion_invoke` prototype a binding supplies.
* `cargo run -p synthyrion_abigen -- --write` regenerates both; `-- --check` (and `cargo test -p synthyrion_abigen`) regenerates in memory and fails on any difference. The test also checks `DSys` and `Syscall` against
  the definition, compiles the header with clang and `_Static_assert`s every selector, and carries a plant for each check (hand-edited header or client, renumbered definition, moved `DSys`/`Syscall`, removed or renumbered golden row).

**Guest link (SYNTHYRION as a guest).** `crates/synthyrion_guestlink`: frames `magic "AG", wire version 1, kind, seq u32, len u16, payload (<= 1024), CRC-32` carrying HELLO / HELLO_ACK (ABI version + table id, major mismatch refused),
PING / PONG, GET_ABI / ABI_INFO, GET_CALL / CALL_INFO (the host enumerates the guest's call table), COMMAND / COMMAND_REPLY (an opaque signed envelope handed unchanged to the guest's command sink; the CRC detects corruption, the
signature inside the envelope is the only authority) and ERROR(code). A `no_std`, allocation-free `Responder` is the guest side; `synthyrion_guestctl` (feature `std`) is the host-side reference client over a TCP socket or a pipe
(QEMU: `-device virtio-serial -chardev socket,id=g,host=127.0.0.1,port=4555,server=on,wait=off -device virtserialport,chardev=g,name=synthyrion.guest.0`). **Not yet:** the guest-side virtio-console driver (the virtqueues) that
feeds `Responder::feed`, and any trap vector for the kernel gate.

## 10. The storage domains (DOM-STORAGE, 2026-10-19; feature `storage_domain`)

AHCI and the SYNTHYRIONFS file system are ring-3 domains. The kernel holds no AHCI register, DMA buffer or command code and no file-system code in this build; it keeps every DECISION about which disk may be written
(boot-disk identity, foreign-OS fingerprints, install / wipe / A-B refusals, the unknown-boot-source refusal) and runs them unchanged over a block device whose other end is IPC. Wire protocol, endpoints,
windows and image slots: `boot_legacy/kernel_legacy/src/dom_storage_proto.rs` (included by path by the kernel and both domains, so there is one copy).

| domain | holds | source |
|---|---|---|
| `dom_ahci` | exactly: the controller's PCI function, its ABAR pages (sized from PxImplemented), its IRQ line, the DMA window `0x1CA0000..+0x6000` (command list, received-FIS area, command table, three one-sector bounce buffers), the sector windows `WIN_AHCI_K` / `WIN_AHCI_FS` (read-write) and the kernel's policy page (read-only) | the unchanged `ahci_hw.rs` / `ahci_dma.rs` |
| `dom_synthyrionfs` | no hardware at all: the file-system sector window `WIN_AHCI_FS` and the kernel mailbox `WIN_FS_K` (read-write) | the unchanged `synthyrion_fs::volume::DiskVolume` |

* **Endpoints.** kernel -> driver 8 (answered on 9); file system -> driver 11 (answered on 10); kernel -> file system 16 (answered on 17). Only the kernel can send on 8 and 16, so which client a block request came from is the
  endpoint it arrived on, never a field the sender fills in.
* **The driver's two clients.** The kernel's client is trusted (any port, any LBA). The file-system client is CONFINED to the one port and LBA range the kernel wrote into the policy page (which the driver maps
  READ-ONLY, so the policy survives a driver restart and a compromised driver cannot widen it): anything else is refused `region-not-granted` (and logged). The policy is derived from the partition table the kernel just read
  from the one disk that carries the running kernel's measured bytes.
* **File-system calls** (kernel client): mount-or-format, scrub, resolve / lookup / create by PATH, read-all, replace, sync (one commit), autocommit; capabilities stay in the domain behind integer handles; file contents
  travel in the mailbox (16 KiB per call today).
* **Restart.** The driver re-brings-up its ports on first use; the file-system domain repeats a block request that gets no answer (a sector read or write is idempotent and one client's requests are answered in
  order, so an answer to the repeat proves the original already ran). The SYNTHYRIONFS commit rules (data blocks first, one superblock write last) decide what a cut between writes means; the proofs below show it never tears.
* **What is NOT bounded.** The DEVICE side of the controller's DMA: the firmware kernel has no IOMMU code, so a malicious DEVICE could still DMA anywhere (`DOM-HOST storage ready ... device DMA side UNBOUNDED`). The CPU side is
  hardware-enforced. The UEFI (test server) path has VT-d; the storage domains are not on it yet.
* **Proofs** (QEMU; each RED first by a plant): `proofs/dom_storage_proof.py` (`refuse`, `fault`, `kill-between`, `kill-midcmd`, `kill-noretry`) and the existing K5 proof re-run with `synthyrionfs_install_proof.py --storage-domain`.

## 10. PC hardware driver domains (DRIVER-COVERAGE-1, 2026-10-19; firmware host, QEMU-proven, polled)

Four domains beyond USB HID, all first-party, all built on the same host: `dom_e1000` (Intel 8254x / 82574L NIC; driver logic `crates/synthyrion_e1000`, written from Intel's datasheet, ruling DRIVER-E1000-1), `dom_nvme` (NVMe), `dom_xhci` (xHCI + USB mass storage incl. SuperSpeed), `dom_acpi` (ACPI soft-off/reset).
The kernel side is `boot_legacy/kernel_legacy/src/domain_hw.rs` (+ `domain_nvme.rs`, `domain_xhci.rs`, `domain_acpi.rs`, `domain_blk.rs`): it walks PCI past bus 0 (`pci_walk`), sizes the BAR itself, grants one PCI function + its BAR pages + DMA + one window, and runs a bounded client.

| piece | address | note |
|---|---|---|
| image slots | 0x0215_0000 (e1000, xhci; exclusive), 0x021A_0000 (nvme), 0x021F_0000 len 0x10000 (acpi: no heap) | `region_map` judges overlaps |
| shared windows | e1000 frames 0x1CD_0000 (0x9000), nvme 0x1CE_0000 (0x3000), acpi tables 0x1ED_0000 (0x4_0000, read-only to the domain), xhci 0x1F3_0000 (0x3000) | windows and DMA may now sit between 0x1E0_0000 and the info page (second PT) |
| DMA | e1000 0x1E1_0000 (0x9_0000), nvme 0x1EA_0000 (0x1_0000), xhci 0x1C0_0000+0xE000 and 0x1F2_0000 (0x5000) | |
| protocols | frame ring `domains/synthyrion_domnic` (host-tested); block request window `domains/dom_nvme/src/proto.rs`; ACPI `domains/dom_acpi/src/proto.rs` (endpoints 20/21) | one definition each, `#[path]`-included by domain and kernel |

The ACPI domain holds no device. It proposes `(port, value)`; the kernel writes only if `port` is the PM1a control port (or the FADT reset register) it read from the FADT itself and `value` is a bare sleep command. Evidence and limits: `docs/drivers/DRIVER_COVERAGE_PLAN_2026-10-19.md` sections 7 and 8.

F21 U3 (lane KERNEL-VSPACE, 2026-10-25) **wires** B13's rows **89 `asid_assign`, 90 `frame_flush`, 91 `frame_unify`, 92 `frame_unmap`** and adds **106 `asid_pool_make`** (all `Wired`; `gate/asid_rows.rs`, by-pointer methods in `asidcs.rs`, `tests/gate_asid.rs`). Changes to the B13 text above, made on purpose because the rows were `Defined` only (no client could depend on them): `asid_assign` takes a **Task capability** (WRITE) naming whose address space is bound, not a raw root number, and never binds the kernel's own space; `frame_flush` / `frame_unify` answer the **number of lines**, never an address (a physical address returned to a caller is a flush+reload aid); `frame_unmap` takes a Task capability and returns no PCID (the kernel queues the TLB invalidation: `take_tlb_invalidations`); `RETYPE_KIND_ASID_POOL_FLAG` is now **refused** by `retype` (`INVALID`: a pool owns a PCID range no other pool shares and is minted only by row 106 with WRITE on the ASID control), and a new `RETYPE_KIND_ASID_CONTROL_FLAG` (`1 << 37`) retypes the one ASID control. The kernel gate has 5 more `Wired` rows.

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE ABI DEFINITION -- the one source file every SYNTHYRION call number, argument list and wire convention is declared in** (KERNEL-API-1 / blocker B21, lane DOM-RTL8168,
//! 2026-10-20).
//!
//! Everything a program needs to call the kernel is a row of [`CALLS`]: which gate carries it, its stable selector, its name, the ABI version it first appeared in, the
//! capability it presents, its arguments and its result. Nothing else in the tree is allowed to be the authority for a number:
//!
//! * the Rust client crate `synthyrion_client` (`generated.rs`) and the C header `crates/synthyrion_abigen/include/synthyrion_abi.h` are GENERATED from this table by `synthyrion_abigen`, and a test
//!   (`synthyrion_abigen/tests/drift.rs`) regenerates both and fails on any byte of difference, so editing a number here without regenerating -- or editing a generated file by
//!   hand -- turns a check red;
//! * `synthyrion_driver::domain::DSys` and [`crate::Syscall`] are CHECKED against it by the same test (a selector that moved in either place convicts);
//! * the append-only rule (a row never changes selector or name, never disappears) is pinned by `synthyrion_abigen/abi_golden.txt`.
//!
//! WHICH GATES EXIST (see docs/kernel/SYNTHYRION_KERNEL_INTERFACE.md):
//! * [`Gate::Domain`] -- `int 0x81`, the driver-domain gate. **Wired and stable.** `rax` = selector, `rdi`, `rsi`, `rdx`, `r10` = arguments, result in `rax`; a refused call returns
//!   [`REFUSED`].
//! * [`Gate::Kernel`] -- the capability gate applications and services use (the typed `synthyrion_abi::Syscall` plus the microkernel's IPC, notification, fault, scheduling and object calls).
//!   **ABI 2.0 (ABI-CPTR-1):** `rax` = selector, `rdi` = the presented capability's ADDRESS (`cptr`) in the CALLER'S OWN CSpace (0 = none), `r9` = its depth in bits (1 ..= 64), `rsi`, `rdx`, `r10`, `r8` = arguments; result `rax` = status ([`status`]), `rdx` = value.
//!   Rows marked [`Status::Wired`] are served by `microkernel::gate` (the dispatcher) and pinned equal to it by `synthyrion_abi/tests/wired_matches_dispatcher.rs`; any other selector answers `NOT_WIRED` and changes nothing. A `Defined` row's selector and name are fixed but its handler does not exist yet. A [`Status::Superseded`] row (ABI-SUPERSEDE-1) is a golden row a later Wired row replaces: kept forever, never served, `NOT_WIRED`.
//!
//! `no_std`, no allocation, no unsafe; pure data.

/// The ABI version: `(major, minor)`. A row may only be ADDED within a major version; its [`CallDef::since`] says in which minor. A change to an existing row's selector,
/// name, argument order or meaning is a new major version.
///
/// **2.0 (DISPATCH-1, ABI-CPTR-1, owner ruling CAPS-SEL4-MODEL-1 "build seL4's model"):** the kernel gate no longer presents a capability as a pointer to sealed bytes. `rdi` is a capability ADDRESS
/// (`cptr`) in the CALLER'S OWN CSpace and `r9` the number of its bits to resolve (`depth`, 1 ..= 64); every capability-valued argument of a call is a cptr resolved at that same depth; a capability a call
/// creates is installed in a CNode slot the caller names. Sealed capabilities never leave the kernel. This is a change of meaning, so it is a new MAJOR version. No caller existed (the kernel gate was
/// Defined, not wired), so nothing was broken; the domain gate (`int 0x81`) is unchanged.
pub const ABI_VERSION: (u16, u16) = (2, 0);

/// What the domain gate returns for a refused call.
pub const REFUSED: u64 = u64::MAX;

/// `retype`'s `kind` argument: `0` = Frame, `n` (1 ..= 0xFFFF_FFFF) = Untyped { frames: n }, and `RETYPE_KIND_CNODE_FLAG | bits` = CNode { bits } (`1 <= bits <= 8`).
pub const RETYPE_KIND_CNODE_FLAG: u64 = 1 << 32;
/// B13: `RETYPE_KIND_LARGE_FRAME_FLAG | 1` = a 2 MiB frame, `| 2` = a 1 GiB frame (both naturally aligned; the padding is charged to the region).
pub const RETYPE_KIND_LARGE_FRAME_FLAG: u64 = 1 << 33;
/// B13: `RETYPE_KIND_ASID_POOL_FLAG | pcids` (`1 <= pcids <= 4095`) = an ASID pool of that many PCIDs. **F21 U1/U3: REFUSED (`INVALID`) by `retype`**: a pool owns a range of the 4,095 PCIDs that no other pool may share, so it is
/// minted only by `asid_pool_make` (row 106) with a WRITE capability on the ASID control. The constant is kept so an old client's call is refused by name, not decoded as something else.
pub const RETYPE_KIND_ASID_POOL_FLAG: u64 = 1 << 34;
/// F21 U3: `RETYPE_KIND_ASID_CONTROL_FLAG` = the ASID control (seL4 `ASIDControl`), charged one frame; at most ONE exists in a kernel (a second is `INVALID`). The low bits are ignored.
pub const RETYPE_KIND_ASID_CONTROL_FLAG: u64 = 1 << 39;
/// DISPATCH-1 (2/n): `RETYPE_KIND_TASK_FLAG` = a task object (born parked and confined, charged one frame); `RETYPE_KIND_NOTIFICATION_FLAG` = a notification object (charged one frame). The low bits are ignored.
pub const RETYPE_KIND_TASK_FLAG: u64 = 1 << 35;
pub const RETYPE_KIND_NOTIFICATION_FLAG: u64 = 1 << 36;
/// KERNEL-VIRT (F22a): `RETYPE_KIND_VCPU_FLAG | family` = a VCPU, charged one frame, born unbound; `family` 0 = Intel VT-x, 1 = AMD-V, 2 = ARM (stage-2 + GICv2 virtual interrupts; 3 = a RISC-V VCPU (H extension); anything else names nothing). The capability lands in the
/// destination slot as the VCPU capability (kind Task, READ | WRITE).
pub const RETYPE_KIND_VCPU_FLAG: u64 = 1 << 37;
/// KERNEL-VIRT (F22b / B25) RESERVED: `RETYPE_KIND_EPT_FLAG | family` = an EPT (0) or NPT (1) guest-physical space, charged one frame, empty; the capability will land in the destination slot as the EPT
/// capability (kind Memory, READ | WRITE | MAP | GRANT). The dispatcher answers INVALID for this word until F22b lands.
pub const RETYPE_KIND_EPT_FLAG: u64 = 1 << 38;
/// HEAP-1 E5 (F21): `RETYPE_KIND_EPT_TABLE_FLAG` = one paging-structure table (PDPT, PD or PT) of a guest-physical space, charged one frame, born empty and unbound; the capability lands in the destination
/// slot as an object capability (kind Memory, READ | WRITE | MAP) that `ept_install_table` (138) links into a space. The low bits are ignored.
pub const RETYPE_KIND_EPT_TABLE_FLAG: u64 = 1 << 40;

/// Kernel-gate status words (`rax` on return); the value, if any, is in `rdx`. They mirror `synthyrion_abi::SysResult`.
pub mod status {
    pub const OK: u64 = 0;
    pub const DENIED: u64 = 1;
    pub const INVALID: u64 = 2;
    pub const WOULD_BLOCK: u64 = 3;
    pub const BOUNCED: u64 = 4;
    // the hypervisor objects (VCPU / EPT; `microkernel::vcpu::HvError` and the access answers)
    pub const EXHAUSTED: u64 = 5;
    pub const ALREADY_MAPPED: u64 = 6;
    pub const WRITE_EXECUTE: u64 = 7;
    pub const HITS_PROTECTED: u64 = 8;
    pub const UNMAPPED: u64 = 9;
    pub const PROTECTION: u64 = 10;
    // the IO spaces (`microkernel::IoError`; F10): no IOMMU backend attached, a device already bound to a space, the unit refused or timed out
    pub const NO_IOMMU: u64 = 14;
    pub const BUSY: u64 = 15;
    pub const HARDWARE: u64 = 16;
    // the kernel-gate dispatcher (DISPATCH-1)
    /// The selector is not served by the dispatcher (a Defined row that is not wired yet, or no row at all). Nothing was changed.
    pub const NOT_WIRED: u64 = 17;
    /// The capability address did not resolve in the caller's CSpace (no root, a guard that does not match) or names an empty slot.
    pub const LOOKUP: u64 = 18;
    // the submission/completion ring (ASYNC-RING, L5-PREFREEZE-1; docs/kernel/SYNTHYRION_ASYNC_RING_2026-10-22.md)
    /// `ring_enter` served nothing because the completion queue is full (the user has not reaped). Nothing was consumed.
    pub const RING_FULL: u64 = 19;
    /// A ring completion: the entry was not served because an earlier entry of its LINK chain failed.
    pub const CANCELED: u64 = 20;
    /// A ring completion: the selector cannot be carried by a ring (it can block, yield, retire the caller or open a ring). Nothing was served.
    pub const NOT_RINGABLE: u64 = 21;
    /// HEAP-1 E1/E5: a guest mapping (or a table install) needs a paging-structure table that is not installed in the space. `rdx` carries the level to retype and install first (3 = PDPT, 2 = PD, 1 = PT).
    /// Nothing was allocated and nothing changed.
    pub const MISSING_LEVEL: u64 = 22;
}

/// Every kernel-gate status word, by name (the generators render this list).
pub const STATUS_WORDS: &[(&str, u64)] = &[
    ("OK", status::OK),
    ("DENIED", status::DENIED),
    ("INVALID", status::INVALID),
    ("WOULD_BLOCK", status::WOULD_BLOCK),
    ("BOUNCED", status::BOUNCED),
    ("EXHAUSTED", status::EXHAUSTED),
    ("ALREADY_MAPPED", status::ALREADY_MAPPED),
    ("WRITE_EXECUTE", status::WRITE_EXECUTE),
    ("HITS_PROTECTED", status::HITS_PROTECTED),
    ("UNMAPPED", status::UNMAPPED),
    ("PROTECTION", status::PROTECTION),
    ("NO_IOMMU", status::NO_IOMMU),
    ("BUSY", status::BUSY),
    ("HARDWARE", status::HARDWARE),
    ("NOT_WIRED", status::NOT_WIRED),
    ("LOOKUP", status::LOOKUP),
    ("RING_FULL", status::RING_FULL),
    ("CANCELED", status::CANCELED),
    ("NOT_RINGABLE", status::NOT_RINGABLE),
    ("MISSING_LEVEL", status::MISSING_LEVEL),
];

/// The submission/completion ring's layout words (the generators render them into the client and the C header; a test pins them equal to `synthyrion_ring`'s). Entries are 8-word (64 B) submissions
/// and 4-word (32 B) completions; the header is 8 words with `sq_tail` and `cq_head` written by user code and `sq_head` / `cq_tail` a kernel-written mirror that the kernel never reads back.
pub const RING_CONSTS: &[(&str, u64)] = &[
    ("MAX_BITS", 8),
    ("ENTER_BUDGET", 32),
    ("HDR_BYTES", 64),
    ("SQE_BYTES", 64),
    ("CQE_BYTES", 32),
    ("MAGIC", 0x474E_4952_544E_5953),
    ("VERSION", 1),
    ("H_SQ_ENTRIES", 16),
    ("H_CQ_ENTRIES", 24),
    ("H_SQ_TAIL", 32),
    ("H_SQ_HEAD", 40),
    ("H_CQ_HEAD", 48),
    ("H_CQ_TAIL", 56),
    ("FLAG_LINK", 1),
    ("IN_FLIGHT", u64::MAX),
];

/// The capability-kind encoding (`synthyrion_capauth`'s `kind_byte`: the first byte of every sealed capability, and the `kind` word of `cnode_install_initial`'s record).
/// Append-only: Task stays 5; Notification = 6 arrives with SEL4-EQUIV (8).
pub const CAP_KINDS: &[(&str, u64)] = &[("MEMORY", 1), ("ENDPOINT", 2), ("DEVICE", 3), ("VAULT", 4), ("TASK", 5), ("NOTIFICATION", 6)];

/// EPT permission / access bits (`ept_map`'s `perms`, `ept_access`'s `access`).
pub const EPT_R: u64 = 1;
pub const EPT_W: u64 = 2;
pub const EPT_X: u64 = 4;
/// `vcpu_state` answers.
pub const VCPU_STATES: &[(&str, u64)] = &[("STOPPED", 0), ("RUNNABLE", 1), ("RUNNING", 2), ("WAITING", 3), ("DEAD", 4)];

/// Which trap a call travels through.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Gate {
    /// The capability gate. Entered with the `syscall` instruction (owner ruling 2026-10-23); it has no software-interrupt vector. The number [`Gate::vector`] returns for it is a retired planned value that nothing answers.
    Kernel,
    /// `int 0x81`: the driver-domain gate.
    Domain,
}

impl Gate {
    pub const ALL: [Gate; 2] = [Gate::Kernel, Gate::Domain];
    /// A stable small number for the gate (used in generated code and the wire protocol).
    pub const fn id(self) -> u8 {
        match self {
            Gate::Kernel => 1,
            Gate::Domain => 2,
        }
    }
    pub const fn name(self) -> &'static str {
        match self {
            Gate::Kernel => "kernel",
            Gate::Domain => "domain",
        }
    }
    /// The software-interrupt vector of the DOMAIN gate (`int 0x81`). The kernel gate is entered with the `syscall` instruction; the number returned for it is a retired planned value that nothing answers.
    pub const fn vector(self) -> u8 {
        match self {
            Gate::Kernel => 0x80,
            Gate::Domain => 0x81,
        }
    }
    /// How many non-capability arguments a call on this gate may take (`rsi,rdx,r10,r8` / `rdi,rsi,rdx,r10`).
    pub const fn max_args(self) -> usize {
        4
    }
}

/// The type of an argument as it travels in a 64-bit register.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    /// An unsigned integer.
    U64,
    /// One machine word of message payload.
    Word,
    /// A byte length or an element count.
    Len,
    /// A pointer into the caller's own memory (the kernel checks it lies wholly inside memory the caller holds).
    Ptr,
}

impl Ty {
    pub const fn c_name(self) -> &'static str {
        match self {
            Ty::U64 | Ty::Word | Ty::Len | Ty::Ptr => "uint64_t",
        }
    }
    pub const fn doc(self) -> &'static str {
        match self {
            Ty::U64 => "integer",
            Ty::Word => "message word",
            Ty::Len => "length/count",
            Ty::Ptr => "pointer into the caller's memory",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Arg {
    pub name: &'static str,
    pub ty: Ty,
}

/// (macros, not `const fn`: a reference to a temporary built by a function call in argument position is not promoted to `'static`; a struct literal is)
macro_rules! a {
    ($name:expr, $ty:expr) => {
        Arg { name: $name, ty: $ty }
    };
}

/// How firm a row is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    /// Wired to a trap vector and exercised on it.
    Wired,
    /// Selector and conventions are fixed; no trap vector carries it yet.
    Defined,
    /// ABI-SUPERSEDE-1: an append-only golden row that a later row replaces. The selector and name stay in the golden file forever (nothing is ever deleted); the dispatcher does NOT serve it, so
    /// it answers `NOT_WIRED` exactly like a `Defined` row, and `.0` is the selector of the Wired row that does the same job (the table test checks that the successor exists and is Wired).
    Superseded(u32),
}

/// One call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CallDef {
    pub gate: Gate,
    pub selector: u32,
    /// `snake_case`, unique within its gate.
    pub name: &'static str,
    /// The ABI `(major, minor)` this row first appeared in.
    pub since: (u16, u16),
    pub status: Status,
    /// The capability presented in `rdi` (kernel gate) -- `""` for none -- as `kind RIGHTS`.
    pub cap: &'static str,
    pub args: &'static [Arg],
    /// What the result means.
    pub ret: &'static str,
}

const V10: (u16, u16) = (1, 0);

macro_rules! k {
    ($sel:expr, $name:expr, $cap:expr, $args:expr, $ret:expr) => {
        CallDef { gate: Gate::Kernel, selector: $sel, name: $name, since: V10, status: Status::Defined, cap: $cap, args: $args, ret: $ret }
    };
}
/// A kernel-gate row that IS wired: the dispatcher (`microkernel::gate`) serves it and `synthyrion_abi/tests/wired_matches_dispatcher.rs` pins the two lists equal.
macro_rules! kw {
    ($sel:expr, $name:expr, $cap:expr, $args:expr, $ret:expr) => {
        CallDef { gate: Gate::Kernel, selector: $sel, name: $name, since: V10, status: Status::Wired, cap: $cap, args: $args, ret: $ret }
    };
}
/// A kernel-gate row that is SUPERSEDED by the Wired row `$by` (ABI-SUPERSEDE-1): kept in the table and the golden file, never served.
macro_rules! ks {
    ($sel:expr, $name:expr, $cap:expr, $args:expr, $ret:expr, $by:expr) => {
        CallDef { gate: Gate::Kernel, selector: $sel, name: $name, since: V10, status: Status::Superseded($by), cap: $cap, args: $args, ret: $ret }
    };
}
macro_rules! d {
    ($sel:expr, $name:expr, $args:expr, $ret:expr) => {
        CallDef { gate: Gate::Domain, selector: $sel, name: $name, since: V10, status: Status::Wired, cap: "", args: $args, ret: $ret }
    };
}

/// EVERY CALL. Append-only: add rows, never edit or remove one (the golden list and the drift test convict it).
pub const CALLS: &[CallDef] = &[
    // ---- kernel gate: the typed application ABI (`synthyrion_abi::Syscall`) ----
    kw!(0, "yield", "", &[], "0"),
    kw!(1, "send", "endpoint WRITE", &[a!("msg", Ty::Word)], "status; Ok(0)"),
    kw!(2, "recv", "endpoint READ", &[], "status; Ok(word) | WouldBlock | Bounced(word)"),
    kw!(3, "map_memory", "memory MAP", &[a!("vaddr", Ty::U64), a!("len", Ty::Len), a!("flags", Ty::U64)], "status"),
    kw!(4, "unmap", "memory MAP", &[a!("vaddr", Ty::U64), a!("len", Ty::Len)], "status"),
    kw!(5, "vault_op", "vault SIGN", &[a!("word0", Ty::Word), a!("word1", Ty::Word), a!("word2", Ty::Word), a!("word3", Ty::Word)], "status; Ok(the number of operations the VAULT has performed for the caller, this one included). The kernel's VaultOp takes FOUR WORDS and no user pointer: nothing crosses the boundary by reference. The kernel binds the caller's id and the four words into one 40-byte request and the key vault authenticates it; the evidence stays in the kernel (never key extraction). DENIED when the vault refuses or the caller holds no grant over the key (the counter does not move); INVALID when no vault is attached or it holds no such key"),
    kw!(6, "exit", "", &[a!("status", Ty::U64)], "does not return"),
    // ---- kernel gate: scheduling authority, IPC, notification, fault delivery (microkernel `ipcx.rs`; SYNTHYRION_KERNEL_INTERFACE.md 2.3) ----
    kw!(32, "set_partition_schedule", "schedule WRITE", &[a!("windows_ptr", Ty::Ptr), a!("count", Ty::Len)], "status; Ok(windows). count windows of two u64 words {partition, ticks} are read from windows_ptr; count 0 or above the kernel's window limit, a pointer outside the caller's memory, a zero-tick window or partition 0 are INVALID"),
    kw!(33, "reset_partition_schedule", "schedule WRITE", &[], "status; Ok(windows removed)"),
    kw!(34, "call", "endpoint WRITE at rdi (+GRANT to carry capabilities)", &[a!("msg", Ty::Word), a!("caps_ptr", Ty::Ptr), a!("caps_len", Ty::Len), a!("reply_slots", Ty::Word)], "status; Ok(0) and the caller blocks until the reply. reply_slots = (receive CNode cptr << 16) | first slot index: where the capabilities the REPLY carries are installed when this call resumes (cptr resolved at depth r9 in the caller's CSpace, a Memory capability with WRITE for a CNode; capability i goes to slot first+i, occupied or out-of-range slots and revoked sources drop that capability, never the answer; 0 names none and the reply's capabilities are dropped). caps_ptr names caps_len little-endian words (at most 3, MAX_XFER_CAPS; more is INVALID), each a cptr, at the same depth r9, of a NON-EMPTY slot of the caller's own CSpace: the capabilities travel with the call and are installed in the receiver's slots at ITS receive (see receive). Carrying any needs GRANT on the endpoint capability (DENIED without; nothing queued). A carried cptr that resolves nowhere is LOOKUP and nothing is queued. caps_len 0 carries nothing (caps_ptr is not read)"),
    kw!(35, "reply", "the reply capability in the caller's reply slot (kept by the kernel; never a pointer)", &[a!("msg", Ty::Word), a!("caps_ptr", Ty::Ptr), a!("caps_len", Ty::Len)], "status; Ok(0), single use. Answers the call (or fault) the caller's last receive took: the slot is consumed on success and kept on a refusal; INVALID with nothing pending; caps_ptr names caps_len words (at most 3; more is INVALID), each a cptr at depth r9 of a NON-EMPTY slot of the REPLIER's own CSpace; they are installed in the slots the caller named in call.reply_slots when it resumes. Carrying any needs GRANT on the reply capability (inherited from the call's endpoint capability): without it the reply is DENIED and NOTHING is consumed (the slot is kept, the caller stays blocked). A carried cptr that resolves nowhere is LOOKUP, also consuming nothing. A reply to a fault carries nothing"),
    kw!(36, "send_caps", "endpoint WRITE at rdi (+GRANT to carry capabilities)", &[a!("msg", Ty::Word), a!("caps_ptr", Ty::Ptr), a!("caps_len", Ty::Len)], "status; Ok(0), never blocks. As call: caps_ptr names caps_len cptrs (at most 3) of capabilities in the sender's own CSpace, snapshotted AT SEND (seL4 extraCaps) and installed at the receiver's receive; GRANT is needed to carry any (DENIED without, nothing queued); caps_len 0 is a plain send"),
    kw!(37, "receive", "endpoint READ at rdi, the caller's OWN endpoint", &[a!("out_ptr", Ty::Ptr), a!("recv_cnode_cptr", Ty::U64), a!("first_index", Ty::U64)], "status OK; value = the kind (0 Empty, 1 Msg, 2 Call, 3 Bounced, 4 Signal, 5 BadgedMsg, 6 BadgedCall, 7 Fault); seven words are written at out_ptr: {kind, from, msg, badge, ncaps_installed, task, ncaps_sent}. A Call, BadgedCall or Fault stores its one-shot reply capability in the caller's reply slot (ONE per task: a receive while it is occupied is INVALID and consumes nothing). The capabilities the message carried are installed in slots first_index, first_index+1, .. of the CNode named by the Memory capability (WRITE) at recv_cnode_cptr (same depth; 0 = none named: nothing installed): each copy is a CHILD of the sender's capability (revoking it revokes the copy) with the rights the sender held when it sent. A capability is NOT delivered when its slot is out of range or occupied (nothing is overwritten), when the sender's capability was deleted or revoked since, or when recv_cnode_cptr is not a usable CNode capability: the message is delivered all the same, ncaps_installed counts what was installed and ncaps_sent what the sender sent. An out_ptr the caller cannot write is INVALID and consumes nothing"),
    kw!(38, "signal", "signal WRITE", &[], "status; Ok(0)"),
    kw!(39, "wait", "notification READ at rdi", &[], "status; value = the badge word (never 0). A pending word is returned at once and clears; with none the caller BLOCKS (Ok(0) and it is not resumed) until a signal wakes it, which hands it the word as the resume value. DENIED for a capability that is not a notification with READ (nothing blocks); LOOKUP for an empty slot; INVALID for a task that is already held or a notification that no longer exists. A wait whose notification is destroyed resumes INVALID"),
    kw!(40, "bind_notification", "task WRITE at rdi", &[a!("wait_cptr", Ty::Word)], "status; wait_cptr is a cptr (same depth r9) of a notification capability with READ in the caller's own CSpace; the task and the notification are bound to each other (a bound task's receive returns the notification's pending word first). INVALID when either side is already bound, DENIED for a capability of the wrong kind or without the right"),
    kw!(41, "unbind_notification", "task WRITE at rdi", &[], "status; releases the task's bound notification (it may then be bound again). INVALID when nothing is bound"),
    ks!(42, "bind_irq", "device WRITE", &[a!("signal_cap_ptr", Ty::Ptr)], "SUPERSEDED by 115 irq_handler_set_notification (ABI-SUPERSEDE-1; F18: a line is bound through its IRQHandler, not a generic line capability); never served, answers NOT_WIRED. Was: status", 115),
    ks!(43, "unbind_irq", "device WRITE", &[], "SUPERSEDED by 117 irq_handler_clear (ABI-SUPERSEDE-1; F18); never served, answers NOT_WIRED. Was: status", 117),
    kw!(44, "set_fault_handler", "task WRITE", &[a!("handler_cptr", Ty::U64)], "status; the handler is an Endpoint capability with WRITE at handler_cptr in the caller's CSpace (same depth as rdi); a READ-only endpoint or a capability of another kind is DENIED"),
    kw!(45, "clear_fault_handler", "task WRITE", &[], "status"),
    kw!(46, "restart_task", "task WRITE", &[], "status"),
    // ---- kernel gate: partitions, untyped memory and scheduling contexts (SEL4-EQUIV (2)); selectors assigned by KERNEL-API-1 ----
    kw!(47, "move_task_partition", "schedule WRITE", &[a!("task", Ty::U64), a!("partition", Ty::U64)], "status"),
    kw!(48, "retype", "untyped WRITE (rdi); the destination CNode is a Memory capability with WRITE named by dest_cptr", &[a!("kind", Ty::U64), a!("count", Ty::Len), a!("dest_cptr", Ty::U64), a!("dest_index", Ty::U64)], "status; Ok(count). The new capabilities are installed in the destination CNode's slots dest_index .. dest_index+count (all empty, or nothing is made); kind: 0 = Frame, n = Untyped{frames:n}, RETYPE_KIND_CNODE_FLAG | bits = CNode{bits}, RETYPE_KIND_LARGE_FRAME_FLAG | 1 = Frame2M and | 2 = Frame1G, RETYPE_KIND_ASID_POOL_FLAG | pcids = AsidPool{pcids}, RETYPE_KIND_TASK_FLAG = Task, RETYPE_KIND_NOTIFICATION_FLAG = Notification; any other kind is INVALID. ABI 2.0: dest_cptr is resolved at the same depth (r9) as rdi"),
    ks!(49, "revoke_untyped_step", "untyped WRITE", &[a!("budget", Ty::Len)], "SUPERSEDED by 66 cnode_revoke_step (ABI-SUPERSEDE-1); never served, answers NOT_WIRED. Was: status; Ok(objects revoked in this step); call again until done", 66),
    kw!(50, "destroy_root_untyped", "untyped WRITE", &[], "status; Ok(objects destroyed)"),
    kw!(51, "create_sched_context", "untyped WRITE (rdi)", &[a!("budget", Ty::U64), a!("period", Ty::U64), a!("dest_cptr", Ty::U64), a!("dest_index", Ty::U64)], "status; Ok(1). ABI 2.0: the scheduling-context capability is installed in slot dest_index of the CNode at dest_cptr (the retype convention), never written out as bytes; an occupied slot is ALREADY_MAPPED. On a SEALED kernel (every booted kernel seals object creation, RELEASE-SEAL-FINDING-1) a retype shows no authority over CPU time: the only context it makes is an UNCONFIGURED one (budget 0 and period 0: OK, value 1) and ANY other budget or period is DENIED before it is judged; the context gets its budget and period only from row 101 configure_sched_context, which needs the schedule authority. On an unsealed kernel (a boot-time self-test kernel): 0 < budget <= period, else INVALID"),
    kw!(102, "set_timeout_handler", "task WRITE", &[a!("handler_cptr", Ty::U64)], "status; F10 (seL4 TCB_SetTimeoutEndpoint): the handler's endpoint (WRITE) at handler_cptr receives this task's TIMEOUT faults (fault code 8: addr = the scheduling context, ip = its budget) when its budget runs out; the task is suspended until the handler replies or restarts it; a task cannot be its own handler (INVALID)"),
    kw!(103, "clear_timeout_handler", "task WRITE", &[], "status; an exhausted budget then only throttles the task; INVALID when none is set"),
    kw!(104, "sched_context_consumed", "sched-context WRITE", &[], "status; Ok(ticks): F10 (seL4 SchedContext_Consumed): the dispatches charged to the scheduling context at rdi since its consumed time was last read; the count resets"),
    kw!(105, "sched_context_yield_to", "sched-context WRITE", &[], "status; F10 (seL4 SchedContext_YieldTo): the task running on the scheduling context at rdi runs first among the tasks at its priority at the next priority-tier decision, and the caller yields; the task must be in the priority tier (else INVALID), in the caller's scheduling partition and at most the caller's MCP (else DENIED); never ahead of a higher priority"),
    kw!(101, "configure_sched_context", "schedule WRITE", &[a!("sc_cptr", Ty::U64), a!("budget", Ty::U64), a!("period", Ty::U64), a!("core", Ty::U64)], "status; F10 SchedControl (seL4 SchedControl_Configure): the scheduling context (WRITE) at sc_cptr in the caller's CSpace gets budget and period, its refills restart full, and it runs only on core (per-core SchedControl; a core the kernel does not schedule is INVALID); 0 < budget <= period, else INVALID; without the schedule authority at rdi DENIED. Once object creation is sealed a retyped context is UNCONFIGURED (create_sched_context with budget 0 and period 0; any other budget is DENIED) and this is the only way it gets CPU time"),
    kw!(52, "bind_sched_context", "sched-context WRITE", &[a!("task_cptr", Ty::U64)], "status; the Task capability (WRITE) is at task_cptr in the caller's CSpace, same depth as rdi"),
    kw!(53, "unbind_sched_context", "sched-context WRITE", &[], "status"),
    // ---- kernel gate: reply_recv, badged endpoints and strict priorities (SEL4-EQUIV (4), (5)); selectors assigned by KERNEL-API-1 ----
    kw!(54, "reply_recv", "endpoint READ at rdi, the caller's OWN endpoint (and the reply slot)", &[a!("msg", Ty::Word), a!("out_ptr", Ty::Ptr)], "status; answers the pending call, then receives on the endpoint in one step: the Received record is written at out_ptr as for receive, value = its kind. Both halves are checked before either happens: no pending reply, an unwritable out_ptr or a non-own endpoint is refused and changes nothing"),
    ks!(55, "mint_badged_endpoint", "", &[a!("target", Ty::U64), a!("badge", Ty::U64), a!("rights", Ty::U64), a!("out_ptr", Ty::Ptr)], "SUPERSEDED by 62 cnode_mint (ABI-SUPERSEDE-1); never served, answers NOT_WIRED. Was: status; the badged endpoint capability is written at out_ptr (the kernel checks the caller may mint)", 62),
    kw!(56, "set_task_priority", "task WRITE (the TARGET; the caller is the authority)", &[a!("prio", Ty::U64)], "status; priorities 0..=255, bounded by the authority's maximum controlled priority"),
    kw!(57, "set_task_mcp", "task WRITE (the TARGET; the caller is the authority)", &[a!("mcp", Ty::U64)], "status; sets the target's maximum controlled priority, never above the caller's own"),
    kw!(58, "set_task_mcp_sealed", "schedule WRITE", &[a!("task", Ty::U64), a!("mcp", Ty::U64)], "status"),
    kw!(59, "clear_task_priority_sealed", "schedule WRITE", &[a!("task", Ty::U64)], "status"),
    // ---- kernel gate: CNodes, capability slots and the derivation tree (SEL4-EQUIV (6)); selectors assigned by KERNEL-API-1. Records are little-endian u64 words in the caller's memory. ----
    kw!(60, "cnode_install_initial", "schedule WRITE (the boot authority)", &[a!("cnode_cptr", Ty::U64), a!("idx", Ty::U64), a!("spec_ptr", Ty::Ptr)], "status; the CNode (Memory, WRITE) is at cnode_cptr in the caller's CSpace, same depth as rdi; an object that is a reserved authority (schedule, spawn, sandbox, exec-map, IOMMU, hypervisor) is DENIED; spec = {kind (CAP_KINDS), object, rights, badge}: installs a root-of-derivation capability in the CNode slot (needs WRITE on the CNode)"),
    kw!(61, "cnode_copy", "cnode WRITE (the destination slot, an EMPTY slot named by rdi)", &[a!("src_cptr", Ty::U64), a!("mask", Ty::U64)], "status; the copy is a child of the source in the derivation tree, rights attenuated by mask (a mask with a bit no right claims is INVALID); an occupied destination is ALREADY_MAPPED; every slot is a cptr at depth r9"),
    kw!(62, "cnode_mint", "cnode WRITE (the destination slot, an EMPTY slot named by rdi)", &[a!("src_cptr", Ty::U64), a!("mask", Ty::U64), a!("badge", Ty::U64)], "status; a copy that also stamps a badge, once, on an unbadged endpoint capability"),
    kw!(63, "cnode_move", "cnode WRITE (the destination slot, an EMPTY slot named by rdi)", &[a!("src_cptr", Ty::U64)], "status; the source slot becomes empty, the derivation tree is unchanged"),
    kw!(64, "cnode_mutate", "cnode WRITE (the destination slot, an EMPTY slot named by rdi)", &[a!("src_cptr", Ty::U64), a!("mask", Ty::U64), a!("has_badge", Ty::U64), a!("badge", Ty::U64)], "status; a move that attenuates and, when has_badge is 1, re-badges"),
    kw!(65, "cnode_delete", "cnode WRITE (the slot named by rdi)", &[], "status; empties the slot"),
    kw!(66, "cnode_revoke_step", "cnode WRITE (the slot named by rdi)", &[a!("budget", Ty::Len)], "status; Ok(remaining): the number of descendants still alive after this step, 0 = done; call again until 0 (preemptible, budgeted)"),
    kw!(67, "cnode_lookup", "cnode READ (the slot named by rdi)", &[a!("out_ptr", Ty::Ptr)], "status; five words are written at out_ptr: {empty (1 or 0), kind (CAP_KINDS), object, rights, badge}; an empty slot answers OK with empty = 1"),
    kw!(68, "slot_send", "cnode READ", &[a!("idx", Ty::U64), a!("msg", Ty::Word)], "status; sends through the ENDPOINT capability (WRITE) held in the slot, carrying that capability's badge"),
    // ---- kernel gate: the hypervisor objects -- EPT address spaces and VCPUs (B14, microkernel/src/vcpu.rs; selectors CONFIRMED by B14). HvError -> status: Denied 1, Invalid 2, Exhausted 5, AlreadyMapped 6, WriteExecute 7, HitsProtected 8 (words 3 and 4 are WOULD_BLOCK / BOUNCED and are never produced by an HvError). The VMM side uses set_fault_handler 44, receive 37 (Received::Fault, kind code 7 = VmExit, addr = exit reason, ip = guest RIP) and reply 35 (word 0 = resume, non-zero = stop the VCPU); vcpu_enter / vcpu_exited / vcpu_poll are trap-path only and have no selector. ----
    kw!(69, "hv_protect", "device(HV_OBJECT) WRITE", &[a!("base", Ty::U64), a!("len", Ty::Len)], "status; declares a host-physical range no guest may be mapped onto (HitsProtected afterwards)"),
    ks!(70, "ept_create", "device(HV_OBJECT) WRITE", &[a!("out_ptr", Ty::Ptr)], "SUPERSEDED by 136 ept_retype (ABI-SUPERSEDE-1; F22a/F22b: a space is a retyped object made into a CSpace slot, not a capability written as bytes); never served, answers NOT_WIRED. Was: status; the new EPT capability is written at out_ptr (same convention as retype)", 136),
    ks!(71, "ept_map", "ept MAP", &[a!("gpa", Ty::U64), a!("frame_cap_ptr", Ty::Ptr), a!("perms", Ty::U64)], "SUPERSEDED by 132 ept_map_frame (ABI-SUPERSEDE-1; ABI 2.0: the frame is a cptr, not a pointer to sealed bytes); never served, answers NOT_WIRED. Was: status; perms R=1 W=2 X=4, never W+X; gpa 4 KiB aligned; the frame capability needs MAP plus READ / WRITE for what is mapped", 132),
    kw!(72, "ept_unmap", "ept MAP", &[a!("gpa", Ty::U64)], "status"),
    kw!(73, "ept_access", "ept READ", &[a!("gpa", Ty::U64), a!("access", Ty::U64)], "status; `access` is ONE of the EPT bits (R=1, W=2, X=4, exactly one set) = hypervisor::Access Read / Write / Execute; Ok(host frame offset) in rdx, or UNMAPPED / PROTECTION, exactly as the hardware walk must answer"),
    ks!(74, "vcpu_create", "device(HV_OBJECT) WRITE", &[a!("ept_cap_ptr", Ty::Ptr), a!("task_cap_ptr", Ty::Ptr), a!("out_ptr", Ty::Ptr)], "SUPERSEDED by 48 retype with RETYPE_KIND_VCPU_FLAG, then 128 vcpu_bind (ABI-SUPERSEDE-1; F22a: the VCPU is a retyped object and is bound once, for life, by cptr); never served, answers NOT_WIRED. Was: status; presented by pointer: the HV capability (WRITE) in rdi, the EPT capability (READ) at ept_cap_ptr, the task capability (WRITE) at task_cap_ptr; the minted VCPU capability is written at out_ptr, as retype does; one VCPU per task", 48),
    kw!(75, "vcpu_set_regs", "vcpu WRITE", &[a!("regs_ptr", Ty::Ptr)], "status; 18 u64 words: rip, rsp, rflags, rax rcx rdx rbx rbp rsi rdi r8..r15; INVALID while the VCPU state is Running or Dead"),
    kw!(76, "vcpu_regs", "vcpu READ", &[a!("out_ptr", Ty::Ptr)], "status; the same 18 words are written at out_ptr"),
    kw!(77, "vcpu_exit_info", "vcpu READ", &[a!("out_ptr", Ty::Ptr)], "status; 5 u64 words at out_ptr: reason, qualification, gpa, rip, instr_len"),
    kw!(78, "vcpu_start", "vcpu WRITE", &[], "status; Stopped -> Runnable"),
    kw!(79, "vcpu_destroy", "vcpu WRITE", &[], "status"),
    kw!(80, "vcpu_state", "vcpu READ", &[], "status; Ok(state) in rdx, numbered in the order of the VcpuState enum: Stopped 0, Runnable 1, Running 2, Waiting 3, Dead 4"),
    kw!(81, "vcpu_exit_count", "vcpu READ", &[], "status; Ok(exits so far) in rdx"),
    // ---- B5 (lane X86-KERNEL): the TCB operations as capability-gated calls. Presented capability = a Task capability; SEL4-EQUIVALENCE F8. ----
    kw!(82, "tcb_suspend", "task WRITE", &[], "status; idempotent; the task is not dispatched and no wake reaches it until tcb_resume"),
    kw!(83, "tcb_resume", "task WRITE", &[], "status; INVALID when the task is not suspended; ends only the suspension (a task blocked on a call, wait or fault stays blocked on that)"),
    kw!(84, "tcb_write_registers", "task WRITE", &[a!("regs_ptr", Ty::Ptr)], "status; 18 u64 words: rax rbx rcx rdx rsi rdi rbp rsp r8..r15 (0..15), rip (16), rflags (17); INVALID while the task is running, and for flags with IOPL/NT/VM/VIF/VIP set or bit 1 clear"),
    kw!(85, "tcb_read_registers", "task READ", &[a!("out_ptr", Ty::Ptr)], "status; the same 18 words are written at out_ptr; INVALID while the task is running"),
    kw!(86, "tcb_configure", "task WRITE (the TARGET; the caller is the authority)", &[a!("config_ptr", Ty::Ptr)], "status; the TARGET Task capability (WRITE) is presented at rdi and the CALLER is the authority (its own maximum controlled priority bounds priority and mcp); config = 5 u64 words: present-mask (bit0 priority, bit1 mcp, bit2 weight, bit3 fault handler), priority, mcp, weight, fault_handler_endpoint_cptr (an Endpoint capability with WRITE in the caller's CSpace, same depth as rdi); ALL-OR-NOTHING; DENIED above the authority's maximum controlled priority"),
    // ---- KERNEL-EXEC-MAP-1 (lane X86-KERNEL): mapping a retyped frame, W^X by capability (microkernel/src/objects.rs `map_frame`, `freeze_frame`; SEL4-EQUIVALENCE F5). MapError -> status: Denied 1, Invalid 2, Occupied 6, WriteXorExecute 7, NotFrozen 9, Frozen 10 (3 and 4 are WOULD_BLOCK / BOUNCED, 5 and 8 belong to HvError and are never produced here). ----
    kw!(87, "map_frame", "frame MAP (+ WRITE for a writable mapping)", &[a!("task_cptr", Ty::U64), a!("virt", Ty::U64), a!("flags", Ty::U64), a!("exec_auth_cptr", Ty::U64)], "status; ABI 2.0: the frame is the capability at rdi, the Task capability (WRITE) at task_cptr names the address space (same depth r9); flags bit0 = writable, bit1 = executable, nothing above (INVALID); write + execute is WRITE_XOR_EXECUTE (7) whatever else is wrong; an executable mapping (flags == 2) presents the map-exec authority (a Task capability on the exec-map object with MAP + EXECUTE) at exec_auth_cptr (0 = nothing presented = DENIED) and needs a FROZEN frame (NOT_FROZEN otherwise); virt 4 KiB aligned and canonical; the page is installed PRESENT | USER, plus WRITABLE for a writable mapping; a writable mapping needs WRITE on the frame capability and a frame that has NOT been frozen; the mapping holds a reference on the frame; ALREADY_MAPPED when virt already holds a page; a frame capability the caller does not hold answers LOOKUP"),
    k!(88, "freeze_frame", "frame WRITE", &[], "status; drops the frame's write right for good (until the object is deleted): its contents stay, every later writable mapping is FROZEN; WRITE_XOR_EXECUTE while the frame still has a writable mapping (unmap it first)"),
    // ---- B13 (lane X86-KERNEL): ASID pools, cache maintenance and unmapping a frame by its capability (microkernel/src/objects.rs; docs/kernel/SYNTHYRION_KERNEL_B13_ASID_LARGE_FRAMES_CACHE.md). The presented capability is the one named in the row. MapError -> status: as rows 87/88, plus FrozenOverlap 11 (a large frame over frozen code). Cache calls: FlushError -> Denied 1, Invalid 2, Empty 12, OutOfFrame 13. ----
    kw!(89, "asid_assign", "asid-pool WRITE (rdi); the task whose address space is bound is a Task capability with WRITE named by task_cptr (resolved at the same depth, r9)", &[a!("task_cptr", Ty::U64)], "status; binds the address space of that task to the pool (one pool per space); INVALID for a task that is not placed in an address space, for a space already assigned, and for a capability that is not a pool; EXHAUSTED when the pool table of assignments is full (1,024); no PCID is consumed until its first switch"),
    kw!(90, "frame_flush", "frame READ", &[a!("off", Ty::U64), a!("len", Ty::U64)], "status; Ok(line count): the lines to flush cover bytes [off, off + len) of the frame, never outside it (OUT_OF_FRAME); EMPTY for len 0. The kernel never returns a physical address (an address is the caller's own mapping's business: a flush+reload primitive must not learn where a frame lives)"),
    kw!(91, "frame_unify", "frame READ", &[a!("off", Ty::U64), a!("len", Ty::U64)], "status; Ok(line count): the same plan and the same range check as frame_flush (x86's instruction cache is coherent with data writes: the arch work is the line walk and a serialising instruction)"),
    kw!(92, "frame_unmap", "frame MAP (rdi); the task is a Task capability with WRITE named by task_cptr (resolved at the same depth, r9)", &[a!("task_cptr", Ty::U64), a!("virt", Ty::U64)], "status; removes the mapping of this frame at virt in that task's address space WITHOUT destroying the frame (4 KiB, 2 MiB or 1 GiB); INVALID for an address this frame is not mapped at. The TLB invalidation is queued by the kernel (`take_tlb_invalidations`): no PCID is returned"),
    // ---- F10 (lane B0-FS, IOMMU-TITAN-1): IO SPACES, the DMA address spaces of the IOMMU, as capability-gated calls (microkernel/src/iospace.rs and iosys.rs; docs/kernel/SYNTHYRION_F20_KIOMMU_2026-10-22.md). `microkernel::IoError` -> status: Denied 1, Invalid 2, Exhausted 5, Conflict = ALREADY_MAPPED 6, WriteXorExecute = WRITE_EXECUTE 7, NotMapped = UNMAPPED 9, NoIommu = NO_IOMMU 14, Busy = BUSY 15, Hardware = HARDWARE 16. A capability argument is presented by pointer (`*_cap_ptr`, the same convention as `ept_map`); the IOMMU authority itself is held only by the root task (the boot hands it over as a boot device) and is never minted outside the boot. ----
    kw!(93, "iospace_create", "device(IOMMU_OBJECT) WRITE (the IOMMU authority, named by rdi)", &[a!("dest_cptr", Ty::U64)], "status; the new IO-space capability (device, READ|WRITE|MAP) is installed in the EMPTY slot dest_cptr as a child of the authority's slot, never written out as bytes; an occupied destination is ALREADY_MAPPED, an unresolvable one LOOKUP/INVALID, INVALID at the space limit (16), NO_IOMMU when no backend is attached; nothing is asked of the backend when the destination is refused"),
    kw!(94, "iospace_attach_device", "iospace WRITE (the space, named by rdi)", &[a!("devid", Ty::U64), a!("auth_cptr", Ty::U64)], "status; devid = bus << 8 | devfn (at most 0xFFFF, else INVALID); the IOMMU authority is a capability in the caller's CSpace named by auth_cptr (which devices a driver may be given is the bootstrap's decision, not the driver's); BUSY when the device is already in a space; EXHAUSTED when 256 devices are bound; from now on its DMA reaches only what the space maps"),
    kw!(95, "iospace_map", "iospace MAP (the space, named by rdi)", &[a!("iova", Ty::U64), a!("frame_cptr", Ty::U64), a!("write", Ty::U64)], "status; write is 0 or 1 (anything else INVALID); iova 4 KiB aligned and below 2^48; the frame is a Memory capability in the caller's CSpace named by frame_cptr: it needs MAP (+ WRITE for a writable mapping) and names a retyped frame, whose REAL physical address the kernel resolves (a caller never supplies one); WRITE_EXECUTE for a writable mapping of a frozen frame; ALREADY_MAPPED when the iova is taken; EXHAUSTED when 4,096 mappings are held"),
    kw!(96, "iospace_unmap", "iospace MAP (the space, named by rdi)", &[a!("iova", Ty::U64)], "status; returns only after the unit has dropped every cached translation of the page (HARDWARE and the kernel's record is KEPT when it did not answer); UNMAPPED when nothing is mapped there"),
    kw!(97, "iospace_invalidate", "iospace MAP (the space, named by rdi)", &[], "status; drops every cached translation of the space and waits"),
    kw!(98, "iospace_destroy", "iospace WRITE (the space, named by rdi)", &[a!("auth_cptr", Ty::U64)], "status; the IOMMU authority is a capability in the caller's CSpace named by auth_cptr; every page is unmapped and every device returns to DENY (never pass-through); every capability for the space is dead afterwards (the revoke)"),
    // ---- F10 MCS 2/n (lane B0-FS): passive servers. A call donates the CALLER's scheduling context to a receiver that runs on none (no new selector: it is the existing `call`/`reply`); this marks a task passive. ----
    kw!(99, "set_task_passive", "schedule WRITE", &[a!("task", Ty::U64), a!("passive", Ty::U64)], "status; passive is 0 or 1 (anything else INVALID); Ok(1) when the task was passive before, Ok(0) when it was not. A passive task has no time of its own: it is dispatched only while it runs on a scheduling context, which a call donates (and which returns when the call is answered or aborted)"),
    // ---- the submission/completion ring (ASYNC-RING; selectors 116..=127 are reserved for it). A ring carries ordinary kernel-gate calls: one `ring_enter` serves up to ENTER_BUDGET of them, in order, each with its own completion. ----
    kw!(120, "ring_create", "untyped WRITE", &[a!("geometry", Ty::U64), a!("base", Ty::Ptr), a!("dest_cptr", Ty::U64), a!("dest_index", Ty::U64)], "status; geometry = sq_bits | cq_bits << 8 (1 <= sq_bits <= cq_bits <= MAX_BITS); the caller supplies the ring memory at base (4096-aligned, HDR_BYTES + SQE_BYTES << sq_bits + CQE_BYTES << cq_bits bytes of memory it can read and write, probed by writing the header); the ring OBJECT (charged one frame to the untyped, bound to the caller) is installed as a Memory capability (READ | WRITE) in the CNode capability at dest_cptr, slot dest_index"),
    kw!(121, "ring_enter", "ring (memory) WRITE, the ring's owner only", &[a!("to_submit", Ty::Len)], "status; Ok with rdx = consumed | pending << 32 (serves at most min(to_submit, pending, ENTER_BUDGET) submissions in order, one completion each), or RING_FULL when nothing could be served because the completion queue is full; INVALID when the ring memory is unreadable/unwritable or an index is corrupt"),
    // ---- F10 MCS 4/n (lane B0-FS): notification-side donation. A scheduling context bound to a notification is lent to a passive task a signal on it wakes, and returns when that task waits again.
    kw!(100, "bind_sched_context_notification", "schedule WRITE", &[a!("sched_context", Ty::U64), a!("notification", Ty::U64)], "status; the context must have no owner, no holder and no notification, and the notification must exist and have no context (else INVALID). A passive task woken by a signal on the notification (as a waiter, or as the task it is bound to) then runs on, is charged to and is throttled by the context until it waits again, or exits, or the notification is destroyed"),
    // ---- F18 (SEL4-EQUIV, DISPATCH-1): IRQControl / IRQHandler objects (microkernel/src/irqctl.rs; selectors 114..=118). The capabilities are found by pointer in the caller's own CSpace at depth r9.
    kw!(114, "irq_handler_get", "device(IRQ_CONTROL_OBJECT) WRITE at rdi", &[a!("line", Ty::U64), a!("dest_cptr", Ty::U64)], "status; installs the handler capability for `line` (Device, READ|WRITE) in the EMPTY slot dest_cptr (same depth) as a child of the control's slot; at most one live handler per line. DENIED for a capability that is not the control or lacks WRITE; LOOKUP for an unresolvable control; ALREADY_MAPPED for an occupied destination; INVALID for a line out of range or already issued. A refusal issues nothing"),
    kw!(115, "irq_handler_set_notification", "device(IRQ handler) READ|WRITE at rdi", &[a!("signal_cptr", Ty::U64)], "status; binds the handler's line to the notification capability (WRITE) at signal_cptr (same depth): its badge is what the line signals. LOOKUP for an empty or unresolvable handler slot or signal slot; DENIED for a handler slot of the wrong kind or without READ|WRITE, a capability that is not a live handler, or a signal capability that is not a notification with WRITE; INVALID when the line is already bound or the handler is stale (revoked)"),
    kw!(116, "irq_handler_ack", "device(IRQ handler) READ|WRITE at rdi", &[], "status; unmasks the line: after a delivered interrupt the line stays masked until this ack. LOOKUP for an empty or unresolvable slot; DENIED for the wrong kind, a missing right or a capability that is not a live handler; INVALID for a stale handler"),
    kw!(117, "irq_handler_clear", "device(IRQ handler) READ|WRITE at rdi", &[], "status; removes the line's notification binding and unmasks it; the handler stays valid. LOOKUP for an empty or unresolvable slot; DENIED for the wrong kind, a missing right or a capability that is not a live handler; INVALID when nothing is bound or the handler is stale"),
    kw!(118, "irq_control_revoke", "device(IRQ_CONTROL_OBJECT) WRITE at rdi", &[a!("line", Ty::U64)], "status; removes the line's binding, mask and handler entry (the line can be issued again); every capability of the old generation is dead (INVALID from then on). LOOKUP for an empty or unresolvable slot; DENIED for a capability that is not the control or lacks WRITE; INVALID for a line out of range or with no live handler"),
    // ---- F21 U3 (lane KERNEL-VSPACE): minting an ASID pool (microkernel/src/asidcs.rs; docs/kernel/SYNTHYRION_KERNEL_B13_ASID_LARGE_FRAMES_CACHE.md section 8). Rows 89..=92 above are wired by the same unit. Status words as retype: Denied 1, Invalid 2, Exhausted 5 (no free PCID range, the pool table is full, or the region is full), plus the CSpace lookup statuses. ----
    kw!(106, "asid_pool_make", "asid-control WRITE (rdi); the untyped is a Memory capability with WRITE named by ut_cptr and the destination CNode a Memory capability with WRITE named by dest_cptr (all resolved at the same depth, r9)", &[a!("ut_cptr", Ty::U64), a!("pcids", Ty::U64), a!("dest_cptr", Ty::U64), a!("dest_index", Ty::U64)], "status; Ok(pcids). The new pool capability is installed in the destination CNode's slot dest_index (it must be empty). The pool owns pcids hardware PCIDs (1 ..= 4095) that no other live pool shares; INVALID for pcids 0 or above 4095, for a presented capability that is not the ASID control, and for a second ASID control; EXHAUSTED when no free range of that size is left or the pool table (64) is full. The ASID control itself is made by retype with RETYPE_KIND_ASID_CONTROL_FLAG (one per kernel)"),
    // ---- F19 (lane KERNEL-IOMMU): x86 I/O PORT RANGES as capability objects (microkernel/src/ioport.rs; selectors 110..=115 are this lane's: 114 and 115 are spare). `microkernel::IoPortError` -> status: Denied, NeverGrantable and OutOfRange 1, Invalid and Stale 2, Exhausted 5, Overlap = BUSY 15. ----
    kw!(110, "ioport_issue", "device(IOPORT_CONTROL_OBJECT) WRITE (the IOPortControl, named by rdi)", &[a!("first", Ty::U64), a!("last", Ty::U64), a!("rights", Ty::U64), a!("dest_cptr", Ty::U64)], "status; the new IOPort capability (device, READ and/or WRITE) is installed in the EMPTY slot dest_cptr as a child of the control's slot; first and last at most 0xFFFF and first <= last, rights only READ (in) and/or WRITE (out), else INVALID; DENIED for a range containing a port no capability may cover (PCI configuration 0xCF8..0xCFF, the 8259s, the PIT, PS/2, 0x61, CMOS, COM1/COM2); BUSY when the range overlaps a live one; EXHAUSTED when the table is full"),
    kw!(111, "ioport_in", "ioport READ (named by rdi)", &[a!("port", Ty::U64), a!("width", Ty::U64)], "status; OK means the access is allowed and the ARCH LAYER performs it (the kernel decides, it does not touch the port): After::Port, and the word read goes to rdx; width 1, 2 or 4 (else INVALID) and the whole access inside the range the capability was issued for (else DENIED); INVALID for a revoked capability; a refusal performs nothing; not ring-eligible"),
    kw!(112, "ioport_out", "ioport WRITE (named by rdi)", &[a!("port", Ty::U64), a!("width", Ty::U64), a!("value", Ty::U64)], "status; OK means the access is allowed and the ARCH LAYER performs it (After::Port); width 1, 2 or 4 and the value fits the width (else INVALID); the whole access inside the issued range (else DENIED); INVALID for a revoked capability; a refusal performs nothing; not ring-eligible"),
    kw!(113, "ioport_revoke", "device(IOPORT_CONTROL_OBJECT) WRITE (the IOPortControl, named by rdi)", &[a!("port", Ty::U64)], "status; revokes the live range that contains port (INVALID when none): every capability issued for it is dead at once and its ports can be issued again"),
    // ---- KERNEL-VIRT (2026-10-24): the VCPU and EPT / NPT objects over the capability gate (microkernel/src/gate_virt.rs; docs/kernel/SYNTHYRION_KERNEL_INTERFACE_VCPU.md 12.10). Rows 69, 72, 73 and 75 ..= 81 above
    // are WIRED by the same dispatcher (their conventions were already ABI 2.0). The objects are MADE by `retype` (selector 48) with the kind words RETYPE_KIND_VCPU_FLAG / RETYPE_KIND_EPT_FLAG and arrive in the
    // destination slot as the VCPU capability (kind Task, READ|WRITE) / the EPT capability (kind Memory, READ|WRITE|MAP|GRANT); rows 70, 71 and 74 pass capabilities as pointers to sealed bytes, which ABI 2.0 forbids, so they stay Defined and
    // are SUPERSEDED by retype and `ept_map_frame`. Selectors 134 ..= 139 are reserved for this group. HvError -> status as for rows 69 ..= 81 (Denied 1, Invalid 2, Exhausted 5, AlreadyMapped 6, WriteExecute 7, HitsProtected 8). ----
    kw!(128, "vcpu_bind", "vcpu WRITE", &[a!("task_cptr", Ty::U64), a!("ept_cptr", Ty::U64)], "status; binds the VCPU, ONCE and for life, to the task named by task_cptr (a Task capability with WRITE, a live task, one VCPU per task) and the EPT / NPT space named by ept_cptr (a Memory capability with MAP, made for the VCPU's own hardware family): INVALID when it is already bound, Dead, the task is gone or already carries a VCPU, or the families differ; DENIED for a capability of the wrong kind or without the right"),
    kw!(129, "vcpu_inject", "vcpu WRITE", &[a!("vector", Ty::U64)], "status; makes the external interrupt vector pending (vector 0 ..= 255, anything larger INVALID, never truncated); it is injected at the first entry the guest can take it (IF set, no STI / MOV-SS shadow), else the kernel asks for a window"),
    kw!(130, "vcpu_inject_event", "vcpu WRITE", &[a!("kind", Ty::U64), a!("vector", Ty::U64), a!("error", Ty::U64), a!("insn_len", Ty::U64)], "status; injects one event: kind 0 external, 1 NMI, 2 hardware exception, 3 software interrupt (else INVALID); error = code | 1 << 32 when an error code is present (a code without the presence bit, or bits 33 and up, INVALID); vector and insn_len 0 ..= 255 exactly. Validated at the call against what Intel and AMD refuse at entry (INVALID, nothing queued); ONE non-external event is pending at a time (a second is INVALID and the first is kept)"),
    kw!(131, "vcpu_pending", "vcpu READ", &[a!("out_ptr", Ty::Ptr)], "status; 6 u64 words at out_ptr: pending external vectors, event present, its kind, vector, error code | 1 << 32 when present, instruction length (the record is probed writable before anything is read)"),
    kw!(132, "ept_map_frame", "ept MAP", &[a!("gpa", Ty::U64), a!("frame_cptr", Ty::U64), a!("perms", Ty::U64)], "status; maps the 4 KiB guest-physical page gpa to the host frame named by frame_cptr (a Memory capability with MAP, plus READ for read or execute and WRITE for write: the guest never gets more than the mapper held); perms R = 1, W = 2, X = 4 and no other bit (INVALID); ALREADY_MAPPED, WRITE_EXECUTE, HITS_PROTECTED as the kernel answers; an NPT space also refuses execute-only and write-only (INVALID)"),
    kw!(134, "vcpu_inject_virq", "vcpu WRITE", &[a!("intid", Ty::U64), a!("priority", Ty::U64)], "status; ARM VCPUs only (made by retype with RETYPE_KIND_VCPU_FLAG | 2; any other VCPU is INVALID): makes the virtual interrupt intid pending at priority (a lower value is more urgent); intid 16 ..= 1019 and priority 0 ..= 255 exactly (anything else INVALID, never truncated: 2^32 + 42 is not 42); a repeat of a pending intid is one interrupt (OK); EXHAUSTED when 32 distinct INTIDs are already pending; it is written into a free GICH list register at the next entry (highest priority first, what does not fit stays pending)"),
    kw!(133, "ept_destroy", "ept WRITE", &[], "status; deletes the space, its mappings and every capability to it (they stop verifying), and leaves every VCPU bound to it Dead; WRITE on the EPT capability is required (a READ or MAP-only capability is DENIED); the frame the space was charged to its untyped stays charged until that untyped is revoked"),
    kw!(136, "ept_retype", "untyped WRITE (rdi); the hypervisor authority (Device, HV_OBJECT, WRITE) at hv_cptr; the destination CNode is a Memory capability with WRITE named by dest_cptr", &[a!("hv_cptr", Ty::U64), a!("family", Ty::U64), a!("dest_cptr", Ty::U64), a!("dest_index", Ty::U64)], "status; Ok(1). The untyped is charged ONE frame for an EMPTY guest-physical space whose capability (Memory, READ | WRITE | MAP | GRANT) lands in slot dest_index of the destination CNode as a child of the untyped, so revoking the untyped deletes the space. family is exactly 0 (Intel EPT), 1 (AMD NPT) or 2 (ARM stage-2: a present entry is readable, no execute-only page; F22b); anything else is INVALID, never masked; a VCPU of the other family cannot bind to the space. ABI 2.0: hv_cptr, dest_cptr are cptrs at the depth in r9. DENIED without the hypervisor authority (wrong kind, wrong object, no WRITE) or without WRITE on the untyped; EXHAUSTED when the region or the space table is full; an occupied destination slot is refused and nothing is made"),
    kw!(138, "ept_install_table", "ept MAP (rdi); the table object (Memory, MAP) at table_cptr", &[a!("table_cptr", Ty::U64), a!("level", Ty::U64), a!("gpa", Ty::U64)], "status; links a retyped paging-structure table (made by `retype` with RETYPE_KIND_EPT_TABLE_FLAG) into the space as the table of `level` (3 = PDPT, 2 = PD, 1 = PT) covering `gpa`, which must be aligned to the span the table covers (512 GiB, 1 GiB, 2 MiB). Refused: MISSING_LEVEL (rdx = the missing level above it), ALREADY_MAPPED (the slot is taken), INVALID (a level outside 1..3, a misaligned address, a table already installed), DENIED (no MAP on either capability). A table is installed once. After it, `ept_map_frame` for an address in its span lands; before it, `ept_map_frame` answers MISSING_LEVEL with the level to install"),
    // ---- F24 b (ROWS lane): a root task admits the task it retyped and gives it a CSpace (microkernel/src/gate_taskcfg.rs). ABI-CPTR-1: rdi is the authority's cptr, every further capability a cptr at the same depth. ----
    kw!(140, "task_admit", "spawn authority WRITE", &[a!("task", Ty::U64), a!("confined", Ty::U64)], "status; rdi is the spawn authority (Task capability on the spawn object, WRITE) and task a Task capability (WRITE) for a freshly retyped task: OK releases it. confined is 0 (kernel partition) or 1 (sandbox partition), else INVALID. A task that is not fresh, or a second admission, is INVALID; DENIED without the authority, with the wrong kind, or when releasing it unconfined would split the domains; a refused call changes nothing"),
    kw!(141, "task_set_cspace", "schedule authority WRITE", &[a!("task", Ty::U64), a!("cnode", Ty::U64)], "status; rdi is the schedule authority (Task capability on the schedule object, WRITE), task a Task capability (WRITE) and cnode a CNode (Memory) capability (READ), all cptrs at the caller's depth: the CNode becomes the root of that task's CSpace. DENIED without the authority or with a wrong kind or right; INVALID for a CNode that is gone or a task that does not exist; a refused call changes nothing"),
    kw!(142, "task_set_vspace", "schedule authority WRITE", &[a!("task", Ty::U64), a!("root_table", Ty::U64)], "status; Ok(root). rdi is the schedule authority (Task capability on the schedule object, WRITE), task a Task capability (WRITE) for a task retyped and admitted CONFINED (140 with confined = 1), root_table a frame (Memory capability, WRITE, a free 4 KiB frame retyped from an untyped; both cptrs at the caller's depth): the kernel places the task in a fresh address space of its own whose ROOT TABLE IS THAT FRAME (charged to its untyped; never the kernel's or the caller's tree) and which takes every further table page from frames donated with row 148; value is the root (a label, not a physical address). DENIED with the root in value when the kernel is armed with no partition schedule (install one naming that root, row 32, and call again); INVALID for a task that is fresh, not admitted confined, already placed or gone; a refused call changes nothing"),
    kw!(143, "vspace_map_frame", "frame MAP (+ WRITE for a writable mapping)", &[a!("task", Ty::U64), a!("virt", Ty::U64), a!("flags", Ty::U64)], "status; rdi is a frame (Memory capability, MAP; WRITE for a writable mapping) retyped from an untyped, task a Task capability (WRITE) for a task placed in a space of its own (INVALID for the kernel's tree or a parked task), virt a 4 KiB aligned canonical address, flags 0 or 1 (writable); any other flags value, an executable mapping included, is INVALID. ALREADY_MAPPED when virt holds a page, FROZEN for a writable mapping of a frozen frame, DENIED without the right; every rule of the by-pointer map applies"),
    kw!(146, "frame_freeze", "frame WRITE", &[], "status; drops the frame's write right for good (until the object is deleted): its contents stay, every later writable mapping of it is FROZEN, and it becomes eligible for an executable mapping (row 147). rdi is a frame (Memory capability, WRITE); WRITE_XOR_EXECUTE (7) while the frame still has a live writable mapping (unmap it first, row 92); DENIED for the wrong kind or right, an untyped region or a dead object; a refused call changes nothing. The by-pointer form of the Defined row 88"),
    kw!(147, "vspace_map_exec", "frame MAP (rdi); the map-exec authority is a Task capability on the map-exec object with MAP and EXECUTE", &[a!("task", Ty::U64), a!("virt", Ty::U64), a!("exec_auth", Ty::U64)], "status; maps a FROZEN frame read + execute (never writable) at virt in the space of the task named by task (a Task capability, WRITE, placed in a space of its own: INVALID for the kernel's tree or a parked task); exec_auth is the map-exec authority's slot, all cptrs at the caller's depth. DENIED without the authority or with a wrong kind; NOT_FROZEN (9) for a frame that still has its write right; WRITE_XOR_EXECUTE (7) while a writable mapping of the frame is live; ALREADY_MAPPED when virt holds a page"),
    kw!(148, "vspace_donate_table", "frame WRITE (rdi); the task whose space receives the page is a Task capability with WRITE named by task, same depth", &[a!("task", Ty::U64)], "status; the frame (Memory capability, WRITE) retyped from an untyped becomes a PAGE-TABLE page of the space of the task named by task (a task placed in a space of its own: INVALID for the kernel's tree, a parked task, or a frame that is not a free 4 KiB frame - mapped, frozen, already a table or writable by a device). It is a table page for good (a data mapping of it is DENIED); a map the donated pages cannot cover is EXHAUSTED and installs nothing; revoking the untyped it came from destroys the space and parks its tasks"),
    kw!(144, "tcb_set_ipc_buffer", "task WRITE (the TARGET)", &[a!("vaddr", Ty::U64)], "status; the target Task capability (WRITE) is at rdi in the caller's CSpace; vaddr must be 512-byte aligned and the whole buffer must lie inside one range the target has mapped, else INVALID; 0 unbinds; DENIED without WRITE or for a capability of another kind, INVALID for a task awaiting placement (no address space); a refused call changes nothing"),
    // ---- F25d: the ring-3 gate rows of the RISC-V VCPU (HYPERVISOR-PLACE-1). A RISC-V VCPU is made by `retype` (RETYPE_KIND_VCPU_FLAG | 3) and is the SAME kind of capability as an x86 one (a Task capability over the
    // VCPU id), so the rows that carry no architecture-specific word -- vcpu_bind 128, vcpu_start 78, vcpu_destroy 79, vcpu_state 80, vcpu_exit_count 81 -- serve it by the object's own family. The rows below are the
    // ones whose words are RISC-V's: a 32-word register image (pc, x1..x31), a virtual interrupt LINE and the 4-word trap record. Selectors 149 and 152..155 (150 and 151 are the driver report rows; 138, 140..148 belong to the F21 and F24 chains). ----
    kw!(149, "rvcpu_set_regs", "vcpu WRITE", &[a!("regs_ptr", Ty::Ptr)], "status; 32 u64 words: pc, x1..x31 (x0 is zero and not carried); only a RISC-V VCPU (any other is DENIED); INVALID while the VCPU state is Running or Dead"),
    kw!(152, "rvcpu_regs", "vcpu READ", &[a!("out_ptr", Ty::Ptr)], "status; the same 32 words are written at out_ptr; only a RISC-V VCPU"),
    kw!(153, "rvcpu_inject", "vcpu WRITE", &[a!("line", Ty::U64)], "status; raises a virtual interrupt line in the hvip image of THIS VCPU: 0 = VSSIP (software), 1 = VSTIP (timer), 2 = VSEIP (external); anything else INVALID, never masked; the line is carried by every entry of this VCPU until rvcpu_clear"),
    kw!(154, "rvcpu_clear", "vcpu WRITE", &[a!("line", Ty::U64)], "status; clears a virtual interrupt line (0 software, 1 timer, 2 external; anything else INVALID)"),
    kw!(155, "rvcpu_exit_info", "vcpu READ", &[a!("out_ptr", Ty::Ptr)], "status; 4 u64 words at out_ptr: scause, stval, htval, htinst of the last guest trap; INVALID while the VCPU has not exited yet; only a RISC-V VCPU"),
    kw!(145, "tcb_bind_vspace", "task WRITE (the TARGET, a fresh task the caller retyped)", &[a!("vspace", Ty::U64)], "status; the target Task capability (WRITE) is at rdi and vspace is a cptr, at the same depth, of the DONOR Task capability (WRITE) whose address space the target will run in. INVALID for a donor that is not a retyped task, runs in the kernel space, or whose root names no page-table tree, and for a target that is not fresh and unplaced; DENIED for a donor or target capability without WRITE or of another kind, for a donor whose space is bound to another partition, and for a bind that would split the domains; the target is placed in the donor's space; a refused call changes nothing"),
    // ---- F28a U5: the CPL-3 driver report channels as ABI rows (they were three private syscall numbers outside the table) ----
    kw!(150, "driver_report", "device WRITE", &[a!("slot", Ty::U64), a!("value", Ty::U64)], "status; rdi is a Device capability (WRITE) the caller holds: the kernel stores value in report slot `slot` (0 .. DRIVER_REPORT_SLOTS = 16), a diagnostic latch a driver's owner reads back, carrying no authority. INVALID for a slot out of range; DENIED for the wrong kind or without WRITE; a refused call stores nothing"),
    kw!(151, "driver_report_read", "device READ", &[a!("slot", Ty::U64)], "status; rdi is a Device capability (READ) the caller holds: Ok(word) is the last value stored in report slot `slot` by driver_report, or u64::MAX when nothing was stored. INVALID for a slot out of range; DENIED for the wrong kind or without READ"),
    // ---- domain gate (`int 0x81`): `synthyrion_driver::domain::DSys` ----
    d!(1, "yield", &[], "0; the domain resumes on its next slice"),
    d!(2, "exit", &[a!("status", Ty::U64)], "does not return"),
    d!(3, "log", &[a!("ptr", Ty::Ptr), a!("len", Ty::Len)], "0, or REFUSED"),
    d!(4, "pci_read", &[a!("bdf", Ty::U64), a!("offset", Ty::U64), a!("width", Ty::U64)], "the value, or REFUSED"),
    d!(5, "pci_write", &[a!("bdf", Ty::U64), a!("offset", Ty::U64), a!("width", Ty::U64), a!("value", Ty::U64)], "0, or REFUSED"),
    d!(6, "ipc_send", &[a!("endpoint", Ty::U64), a!("msg_ptr", Ty::Ptr)], "0, or REFUSED"),
    d!(7, "ipc_recv", &[a!("endpoint", Ty::U64), a!("buf_ptr", Ty::Ptr)], "1 = a 16-byte message was copied, 0 = none, or REFUSED"),
    d!(8, "dma_check", &[a!("addr", Ty::U64), a!("len", Ty::Len)], "0 if wholly inside a DMA window the domain holds, else REFUSED"),
    d!(9, "irq_poll", &[], "bit mask of pending granted interrupt lines; clears what it returns"),
    d!(10, "grant_query", &[a!("kind", Ty::U64), a!("index", Ty::U64), a!("field", Ty::U64)], "the value, or REFUSED when there is no such grant"),
    d!(11, "port_in", &[a!("port", Ty::U64), a!("width", Ty::U64)], "the value, or REFUSED (no Port grant covers it)"),
    d!(12, "port_out", &[a!("port", Ty::U64), a!("width", Ty::U64), a!("value", Ty::U64)], "0, or REFUSED"),
    d!(39, "notif_wait", &[], "the badge word of the interrupt lines that fired (never 0), parking the domain until one does; or REFUSED"),
    d!(40, "kernel_gate", &[a!("block_ptr", Ty::Ptr)], "the kernel gate's status word, or REFUSED when the host did not grant the domain the gate or the 56-byte call block (selector, cptr, depth, four args) lies outside the domain; F27a R1: a ring-3 VMM forwards capability-gate calls through this"),
];

/// Why a table is not a valid ABI definition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AbiError {
    /// Two rows of one gate share a selector (the row index of the second).
    DuplicateSelector(usize),
    /// Two rows of one gate share a name.
    DuplicateName(usize),
    /// A row has more arguments than the gate has registers for.
    TooManyArgs(usize),
    /// A name is empty or not `snake_case` (`[a-z][a-z0-9_]*`).
    BadName(usize),
    /// A row claims a version newer than [`ABI_VERSION`].
    FromTheFuture(usize),
    /// A row presents a capability on the domain gate (which has none).
    CapOnDomainGate(usize),
    /// The same argument name twice in one row.
    DuplicateArg(usize),
}

fn snake(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty() && b[0].is_ascii_lowercase() && b.iter().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == b'_')
}

/// Check a table: unique selectors and names per gate, argument counts within the gate's registers, snake_case names, no row newer than the ABI version.
pub fn validate(calls: &[CallDef]) -> Result<(), AbiError> {
    for (i, c) in calls.iter().enumerate() {
        if !snake(c.name) || c.args.iter().any(|x| !snake(x.name)) {
            return Err(AbiError::BadName(i));
        }
        if c.args.len() > c.gate.max_args() {
            return Err(AbiError::TooManyArgs(i));
        }
        if c.since > ABI_VERSION {
            return Err(AbiError::FromTheFuture(i));
        }
        if c.gate == Gate::Domain && !c.cap.is_empty() {
            return Err(AbiError::CapOnDomainGate(i));
        }
        for (j, x) in c.args.iter().enumerate() {
            if c.args[..j].iter().any(|y| y.name == x.name) {
                return Err(AbiError::DuplicateArg(i));
            }
        }
        for p in &calls[..i] {
            if p.gate == c.gate && p.selector == c.selector {
                return Err(AbiError::DuplicateSelector(i));
            }
            if p.gate == c.gate && p.name == c.name {
                return Err(AbiError::DuplicateName(i));
            }
        }
    }
    Ok(())
}

/// Look a call up by gate and selector.
pub fn by_selector(gate: Gate, selector: u32) -> Option<&'static CallDef> {
    CALLS.iter().find(|c| c.gate == gate && c.selector == selector)
}

/// Look a call up by gate and name.
pub fn by_name(gate: Gate, name: &str) -> Option<&'static CallDef> {
    CALLS.iter().find(|c| c.gate == gate && c.name == name)
}

/// A stable 64-bit identity of the whole table (FNV-1a over gate, selector, name, since and every argument name/type). NOT a security measure: it lets two peers (a guest
/// and the host's reference client) notice they were built from different tables without exchanging the table.
pub fn table_id() -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut put = |b: &[u8]| {
        for &x in b {
            h ^= u64::from(x);
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h ^= 0xff;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    };
    for c in CALLS {
        put(&[c.gate.id()]);
        put(&c.selector.to_le_bytes());
        put(c.name.as_bytes());
        put(&c.since.0.to_le_bytes());
        put(&c.since.1.to_le_bytes());
        put(c.cap.as_bytes());
        for x in c.args {
            put(x.name.as_bytes());
            put(&[x.ty as u8]);
        }
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_shipped_table_is_valid() {
        assert_eq!(validate(CALLS), Ok(()));
    }

    #[test]
    fn a_duplicate_selector_is_convicted() {
        let mut v = [CALLS[0]; 3];
        v[1] = CALLS[1];
        v[2] = CALLS[2];
        v[2].selector = CALLS[1].selector; // the plant
        v[2].name = "other";
        assert_eq!(validate(&v), Err(AbiError::DuplicateSelector(2)));
    }

    #[test]
    fn table_id_moves_with_a_selector() {
        let before = table_id();
        assert_eq!(before, table_id());
        assert_ne!(before, 0);
    }
}

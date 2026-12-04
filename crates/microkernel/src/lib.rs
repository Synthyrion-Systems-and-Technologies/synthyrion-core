// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — microkernel core (logic model).
//!
//! The build plan chooses a **microkernel**: a tiny trusted core that does only three things — schedule
//! tasks, pass messages (IPC), and enforce capabilities — with drivers and services in userspace. This
//! crate is that core's *logic*, written as a normal host-testable crate (the plan's "first artifact is a
//! normal crate, verified, before it goes bare-metal") with `#![forbid(unsafe_code)]`. It has no hardware
//! dependency yet: memory, timers, and context-switch are modeled so the policy — **every syscall is
//! authority-checked before it acts** — can be tested exhaustively.
//!
//! Authority flows entirely through [`synthyrion_caps::Cap`] / [`synthyrion_abi`]: a task may only `Send` on an
//! endpoint it holds a `WRITE` cap for, `Recv` with `READ`, etc. The dispatcher calls
//! [`synthyrion_abi::authorize`] first and returns [`synthyrion_abi::SysResult::Denied`] otherwise — the single,
//! auditable failure mode, exactly as a compromised-guest threat model requires.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::vec::Vec;

#[allow(deprecated)] // `authorize` is the deprecated rights-containment predicate; the only in-crate use
                     // is the equally-deprecated `Kernel::syscall`, which names the reason at its call.
use synthyrion_abi::{authorize, Request, Syscall, SysResult};
use synthyrion_caps::{Cap, ObjKind, Rights};

/// Real-time parameters of an admitted hard-real-time task. Present only on tasks that passed the
/// schedulability test ([`synthyrion_sched_rt::edf_schedulable`]/`rms_schedulable`) — they get the top scheduling
/// tier, dispatched by deadline. Best-effort tasks carry `None` and live in the stride tier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RtParams {
    /// Release period.
    pub period: u64,
    /// Absolute deadline of the current job — the EDF key. Set forward by `period` at each release.
    pub deadline: u64,
}

/// One entry of a task's endpoint queue (owner ruling RECOMMENDATIONS-ACCEPTED-1, BOUNCE; lane KERNEL-NEXT,
/// 2026-10-09). A `Msg` carries its sender so that, if this task exits (or its box is disposed) with it still
/// queued, it goes BACK to the sender as a `Bounce` -- which the sender's `Recv` returns as
/// [`SysResult::Bounced`] -- instead of being dropped while the sender holds an `Ok`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Delivery {
    Msg { from: u64, msg: u64 },
    Bounce { msg: u64 },
    /// A message that carries more than one word -- capabilities, a reply right, a fault report (lane KERNEL-IPC, `ipcx.rs`). The
    /// word-only `Recv` never consumes one (it cannot be handed a capability); [`Kernel::receive`] does.
    Rich(ipcx::Rich),
}

/// Deliveries (messages and calls) a task's inbox holds. A full inbox REFUSES the next one (`WouldBlock` to a sender or caller). A fault report never uses the inbox (it waits in the
/// faulting task's own reply slot, so a full inbox cannot make another task's fault fail): the queue never grows, so it can be charged to the task object up front.
pub const INBOX_CAP: usize = 32;
/// Word messages one task may have queued at receivers (or returned to it as unread bounces) at once. Every bounce is the return of one of these, so bounces never need a
/// slot beyond the ones reserved here.
pub const MAX_OUTSTANDING_SENDS: usize = 32;
/// Slots the inbox is built with: incoming deliveries plus the reserved bounce slots. A LITERAL (64) since F29-HEAL 2b-iii part B U1, so the WCET binder can take it as the named capacity of a loop row
/// (`wcet_constants.tsv` needs `const NAME: usize = <literal>;`); the assert below pins it to the sum it stands for.
pub const INBOX_SLOTS: usize = 64;
const _: () = assert!(INBOX_SLOTS == INBOX_CAP + MAX_OUTSTANDING_SENDS && INBOX_SLOTS == 64, "INBOX_SLOTS = INBOX_CAP + MAX_OUTSTANDING_SENDS = 64");
/// The most bytes a task object's inbox can hold: every slot at the size of the largest delivery (the delivery itself; its capability list is a fixed array inside it, `ipcx::CapList`).
pub const INBOX_BYTES: usize = INBOX_SLOTS * core::mem::size_of::<Delivery>();
/// Bytes of a task's row and of its ONE reply slot (a task has at most one outstanding call or fault: `ipc_invariants`).
pub const TASK_ROW_BYTES: usize = core::mem::size_of::<Task>();
pub const REPLY_SLOT_BYTES: usize = core::mem::size_of::<ipcx::ReplySlot>();
/// Everything one task object holds: its row, its reply slot and its whole inbox.
pub const TASK_OBJECT_BYTES: usize = TASK_ROW_BYTES + REPLY_SLOT_BYTES + INBOX_BYTES;
/// Frames a retyped TASK object is charged: the frames its LAYOUT occupies (`taskframe::task_frames()`: core, scalar, call, journal, inbox ring, vault evidence), charged at creation (TASK-OBJECT-CHARGE-1; HEAP-1 unit 1b-3 switches
/// the charge from the heap-sized figure to this one when the ring moves into the frames). This is what makes "no dynamic kernel allocation" true of the message queue and the reply table. [`TASK_OBJECT_BYTES`] stays as the
/// size of the heap row it replaces.
pub const TASK_OBJECT_FRAMES: usize = taskframe::task_frames();
/// The words of a task object's layout (core, scalar, call, journal, inbox ring, vault evidence): the charge is exactly the frames these occupy.
pub const TASK_LAYOUT_WORDS: usize = taskframe::TASK_WORDS;

use tasktable::{Task, TaskTable};

/// **The versioned `VaultOp` result.** A 32-byte MAC and a 4,627-byte ML-DSA-87 signature are both
/// legitimate evidence, and they do not fit one field.
///
/// This used to be a bare `Option<[u8; 32]>`, which silently decided the question: a post-quantum
/// signature could not be recorded at all, so the only operation the kernel could witness was the
/// classical MAC. The alternatives were costed and rejected —
///
/// * **widen the field to 4,627 bytes** — puts 4.5 KB in every task control block to carry 32 bytes
///   in the common case, on a kernel that runs on a machine with one disk and no network;
/// * **truncate the signature to 32 bytes** — the same mistake as `hmac_sha512(..)[..32]`: it fits the
///   old shape, it compiles, and a truncated ML-DSA-87 signature verifies as nothing at all, so the
///   "evidence" would be evidence of no property whatsoever;
/// * **store only a hash of the signature** — a hash the kernel computes is a hash the kernel could
///   compute without the vault, so it stops being evidence the operation happened.
///
/// So the evidence carries its own discriminant. `version()` is MANDATORY and answerable without the
/// key: a record that cannot say which primitive produced it cannot be checked by anything that did
/// not already know, which is the same defect the AEAD seal and the password record were versioned to
/// remove.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum VaultEvidence {
    /// v1 — `HMAC-SHA-512(sealed key, request)[..32]` from `keyvault::Vault::sign`.
    Mac([u8; 32]),
    /// v2 — an ML-DSA-87 detached signature (FIPS 204) from `keyvault::Vault::sign_pq`.
    MlDsa87(Vec<u8>),
}

impl VaultEvidence {
    /// Which scheme produced this evidence — the disclosure, readable with no key.
    pub fn version(&self) -> u32 {
        match self {
            VaultEvidence::Mac(_) => 1,
            VaultEvidence::MlDsa87(_) => 2,
        }
    }

    /// The evidence bytes. Widths differ by version ON PURPOSE; a caller comparing lengths across
    /// versions is asking the wrong question.
    pub fn bytes(&self) -> &[u8] {
        match self {
            VaultEvidence::Mac(t) => &t[..],
            VaultEvidence::MlDsa87(s) => &s[..],
        }
    }

    /// True when this is post-quantum evidence. Named rather than left to `version() == 2` so the
    /// security property is what a reader sees at the call site.
    pub fn is_post_quantum(&self) -> bool {
        matches!(self, VaultEvidence::MlDsa87(_))
    }
}

/// Which tier ran on a two-tier dispatch ([`Kernel::schedule_2tier`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dispatch {
    /// A runnable admitted real-time task was dispatched by earliest deadline.
    RealTime(u64),
    /// No real-time task was runnable, so a best-effort task ran under proportional-share stride.
    BestEffort(u64),
    /// Nothing was runnable.
    Idle,
}

// Two concerns lived in this file, which reached 2,158 lines against `regress` rule
// R2-file-size's 1,200 ceiling. This is the LAST file in the tree that should be at risk of a
// silent whole-file clobber, so each now has its own door and each header states its seam:
//
//   `space.rs`     where memory lives — address spaces, the frame arena, every mapping call
//   `bindings.rs`  what a task is bound TO — a share, a vault key, a file page, a volume
//
// What stays here is TASKS AND AUTHORITY: the task table, the stride scheduler, capability
// minting and revocation, and the syscall entry that dispatches into both of the above.
// `impl Kernel` is split across all three files, which is the point: the type is one thing, the
// questions it answers are three, and the file boundary is drawn on the question.
mod asidcs;
mod asidobj;
mod tlbcores;
pub use tlbcores::{ShootPlan, MAX_TLB_CORES};
pub use asidobj::{ASID_CONTROL_FRAMES, MAX_ASID_POOLS, MAX_ASID_SPACES};
mod partsched;
mod bindings;
mod bootinfo;
mod cspace;
mod filedoor;
mod guardmap;
mod gate;
mod ring;
#[cfg(test)]
mod reap_drain_tests;
mod userwalk;
mod ipcx;
mod epochs;
mod epochtab;
mod limits;
mod bidx;
mod framelist;
mod ioport;
mod iospace;
mod iosys;
mod irqctl;
mod reserved;
mod objects;
mod objhdr;
mod slotjrn;
mod objstore;
mod objmem;
mod modelram;
pub mod selfheal;
pub mod selfheal_tick;
pub use selfheal_tick::{tick_quanta_due, TICK_SCRUB_UNITS};
mod framemap;
mod tasktable;
#[cfg(test)]
mod taskscrub;
#[cfg(test)]
mod taskscrub_diff;
#[cfg(test)]
mod taskscrub_cut;
#[cfg(test)]
mod inboxcount;
#[cfg(test)]
mod capreuse;
#[cfg(test)]
mod u2passes;
#[cfg(test)]
mod u3passes;
mod chainstore;
mod inboxcodec;
#[allow(dead_code)] // HEAP-1 unit 1: wired by the task row store (taskrow.rs, next stage)
mod rowseal;
#[allow(dead_code)] // HEAP-1 unit 1: wired by the retype Task arm after HEAP-C unit 4 lands
mod taskrow;
#[allow(dead_code)] // HEAP-1 unit 1: wired by the retype Task arm after HEAP-C unit 4 lands
mod inboxring;
#[allow(dead_code)] // HEAP-1 unit 1: wired by the retype Task arm after HEAP-C unit 4 lands
mod vaultevid;
#[allow(dead_code)] // HEAP-1 unit 1: wired by the retype Task arm after HEAP-C unit 4 lands
mod taskframe;
mod pairrec;
mod pvtime;
mod smpcore;
mod timeprot;
mod rootidx;
mod space;
mod tablemem;
mod spaceview;
pub use synthyrion_vmm::{default_entry_map, default_tables_mut_map, LeafTableMem, TableMem};
pub use tablemem::{table_cost_frames, RegionMap, TableError, TABLE_COST_FRAMES, TABLE_EMU_FRAMES};
mod frametab;
mod pooltab;
mod framelink;
mod mapchain;
pub use mapchain::MAP_DROP_GUARD;
mod sharetab;
mod taskstate;
mod tcb;
mod tcb_vspace;
mod vcpu;
mod gate_virt;
mod gate_taskcfg;
mod gate_driver;
mod gate_vspace;
pub use gate_taskcfg::TASKCFG_SELECTORS;
pub use gate_driver::{DRIVER_REPORT_SLOTS, DRIVER_SELECTORS};
pub use gate_vspace::VSPACE_SELECTORS;
pub use gate_virt::VIRT_SELECTORS;

pub use cspace::{CsError, LookupFault, SlotHead, SlotRetypeError, SlotView, CASCADE_PER_CALL, CNODE_MAX_BITS, CAP_NODE_BYTES, CNODE_SIDECAR_BYTES, CNODE_EMPTY_SLOT_BYTES, CNODE_RECORD_BYTES, CNODE_OBJECT_BYTES, CNODE_SLOT_BYTES, cnode_frames};
pub use asidcs::{ArchHooks, CacheExec, SpaceExec, TableRead, VsError, MAX_FLUSH_LINES};
pub use asidobj::{TlbDrain, TlbInval, MAX_TLB_PENDING};
pub use objects::{hdr_frames_for, region_frames_for, device_hdr_frames_for, HEADERS_PER_FRAME, DeviceRegionError, MAX_DEVICE_FRAMES, MAX_DEVICE_REGIONS, DomainIsolation, FlushError, SpaceSwitch, Unmapped, EXEC_MAP_OBJECT, MapError, priority_next, inherited_priorities, ObjError, RetypeKind, RevokeStep, FRAME_OBJ_BASE, MAX_RETYPE, MAX_SCHED_CONTEXTS, SCHED_CONTEXT_BASE, UNTYPED_BASE};
pub use objects::objcontain::OBJ_CONTAIN_FUEL;
pub use space::MAX_MAP_PAGES;
pub use ipcx::{MAX_SIGNAL_SLOTS, MAX_BADGED_ENDPOINTS, CapList, CapListFull, CallResult, Fault, FaultDisposition, FaultKind, Received, MAX_XFER_CAPS, SCHEDULE_OBJECT};
pub use modelram::ModelRam;
pub use userwalk::{PhysMem, UserSpace, WindowHeld, WindowLock, MAX_USER_COPY};
pub use gate::{selector_is_heavy, After, GateCall, GateReturn, UserMem, NOT_WIRED, UNDO_INCOMPLETE, WIRED, st as gate_st};
pub use hypervisor::inject::Inject;
pub use vcpu::{EPT_GUEST_WX, DmaFault, GuestIoError, Backend, ExitDisposition, ExitInfo, HvError, VcpuEntry, VcpuPoll, VcpuRegs, VcpuState, EPT_BASE, HV_OBJECT, MAX_EPTS, MAX_VCPUS, MAX_VIRQS, VCPU_BASE, VMEXIT_EPT_VIOLATION, VMEXIT_INTERRUPT_WINDOW, VMEXIT_PREEMPTION_TIMER, RvEntry, RvExit, RvRegs, RvVirq, RvVsCsrs, RV_EXIT_GUEST_FETCH, RV_EXIT_GUEST_LOAD, RV_EXIT_GUEST_STORE, RV_EXIT_VIRTUAL_INSTRUCTION, RV_EXIT_VS_ECALL, RV_VSEIP, RV_VSSIP, RV_VSTIP, VMEXIT_NMI_WINDOW, VMEXIT_SVM_IRET, VMEXIT_SVM_STEP};
pub use ring::{ring_ok, RING_CREATE, RING_ENTER};

pub use space::{SpaceBirth, SpaceHeapCensus, FRAME_ARENA_BASE, KERNEL_ASPACE_ROOT};
pub use ipcx::{device_object, irq_line_object, irq_object_line, DEVICE_ID_BASE, DEVICE_ID_LIMIT, IRQ_LINE_BASE, IRQ_LINE_LIMIT};
pub use ioport::{port_never_grantable, range_touches_never_grantable, IoPortCall, IoPortError, IoPortReply, PortAccess, IOPORT_BASE, IOPORT_CONTROL_OBJECT, MAX_IOPORT_RANGES, NEVER_GRANTABLE_PORTS, SYS_IOPORT_IN, SYS_IOPORT_ISSUE, SYS_IOPORT_OUT, SYS_IOPORT_REVOKE};
#[cfg(feature = "fault_injection")]
pub use iospace::io_scan_steps;
pub use iospace::{IoError, IoMmu, SpaceHandle, IOMMU_OBJECT, IOSPACE_BASE, IOSPACE_FRAMES, IOVA_LIMIT, MAX_IOSPACES, MAX_IO_DEVICES, MAX_IO_MAPS};
pub use synthyrion_capauth::SealedCap;
pub use irqctl::{IrqDelivery, IRQ_CONTROL_OBJECT, IRQ_HANDLER_BASE, MAX_IRQ_LINES};
pub use reserved::{is_reserved_authority, KERNEL_OBJECT_FLOOR, RESERVED_AUTHORITY_OBJECTS};
pub use iosys::{IoCall, IoReply, SYS_IOSPACE_ATTACH_DEVICE, SYS_IOSPACE_CREATE, SYS_IOSPACE_DESTROY, SYS_IOSPACE_INVALIDATE, SYS_IOSPACE_MAP, SYS_IOSPACE_UNMAP};
/// What a refused spawn returns: task ids count up from 1, so 0 is never a task.
pub const NO_TASK: u64 = 0;
pub use bootinfo::{image_word_index, BootDevice, BootError, BootInfo, ImageDesc, BOOTINFO_HEADER_WORDS, IMAGE_DESC_WORDS, MAX_BOOT_IMAGE, BootReadback, BootInfoError, DeviceDesc, RootTask, UntypedDesc, BOOTINFO_MAGIC, BOOTINFO_VERSION, MAX_BOOT_DEVICES, MAX_BOOT_UNTYPED, SLOT_FIRST_UNTYPED, SLOT_NULL, SLOT_ROOT_CNODE, SLOT_ROOT_TASK, SLOT_SCHEDULE, SLOT_SPAWN};
pub use tcb::{regs_valid, TcbConfig, IPC_BUFFER_BYTES, RFLAGS_FORBIDDEN, TCB_REGS, TCB_RFLAGS, TCB_RIP};
pub use filedoor::{BackingError, FileBacking, FileId};
#[cfg(any(test, feature = "file-host"))]
pub use filedoor::file_door_marker;
/// K21: the dependency-free decision functions, model-checked standalone. See `pure.rs`.
pub use epochs::{CapStatus, EpochTable, KernelAuthority, EPOCH_DEAD, EPOCH_MAX_LIVE, EPOCH_PROBES};
pub use epochtab::EPOCH_TABLE_FRAMES;
pub use sharetab::{RESERVED_TABLE_FRAMES, SHARE_TABLE_FRAMES};
/// The model arena every kernel gets unless its builder names another size ([`Kernel::init_in_with_arena`]): 65,536 frames, a 256 MiB MODEL (see `space::FRAME_ARENA_FRAMES`). Re-exported so a boot root can name "the default" without a bare number.
pub const DEFAULT_MODEL_ARENA_FRAMES: usize = space::FRAME_ARENA_FRAMES;
/// The smallest model arena [`Kernel::init_in_with_arena`] builds: the share table's reserved frames plus one (a compile-time constant; anything smaller could not hold the share table).
pub const MIN_MODEL_ARENA_FRAMES: usize = SHARE_TABLE_FRAMES + 1;
/// **HEAPROW-INBOX-1c: the BOOT-TASK RESERVE.** Every task made before the boot hand-off (the legacy spawn paths: the root task, first-party boot tasks) is BORN IN FRAMES, in a slot of a reserve taken from the
/// arena at construction, `task_frames()` frames (48 KiB) each: no task row is a heap row. `MAX_BOOT_TASKS` is the CEILING: the measured maximum of pre-seal spawns over the PRODUCTION boot scenes (root task
/// included; boot_riscv64 setup 7 + 4 roll-callers = 11, boot_uefi smp up to 16 cores), so a production scene reserves at most this and its own measured count (a scene that spawns more is refused with
/// `Limit::Tasks` and fails loudly). Arena cost: 48 KiB x tasks (at the ceiling, 768 KiB).
pub const MAX_BOOT_TASKS: usize = 16;
/// **THE RESERVE OF THE PLAIN MODEL CONSTRUCTORS** (`with_secret`, `with_secret_and_arena`, `init_in`, `init_in_with_arena`): [`MAX_BOOT_TASKS`], the measured ceiling (HEAPROW-INBOX unit 6 flipped the model
/// default; until then the plain constructors named NO reserve and kept the legacy heap boot rows, which are deleted). Arena cost: 48 KiB x [`MAX_BOOT_TASKS`] = 768 KiB of the model arena, taken from the top just
/// below the share table, so every address at the start of the arena is unchanged. A model/test kernel that spawns more tasks before the hand-off names its own count (`with_secret_model_boot_reserve`).
pub const MODEL_BOOT_TASKS: usize = MAX_BOOT_TASKS;
/// The reserve of the plain REAL-MEMORY constructors (`with_secret_and_memory`, `init_in_with_memory_or_model`, `check_memory`, `region_untyped_frames`): the same default.
pub const MODEL_MEMORY_BOOT_TASKS: usize = MODEL_BOOT_TASKS;
/// The arena frames the model default reserve takes: `boot_reserve_frames(MODEL_BOOT_TASKS)` = 16 x 12 = 192. A test whose arithmetic counts the kernel's own frames adds this NAMED constant, never a literal.
pub const MODEL_BOOT_RESERVE_FRAMES: usize = boot_reserve_frames(MODEL_BOOT_TASKS);
/// The frames a FRESH plain (model or real-memory) kernel holds before it has handed out one: its share table plus its boot-task reserve. A test that counts the kernel's own frames uses this NAMED constant.
pub const MODEL_KERNEL_OWN_FRAMES: usize = SHARE_TABLE_FRAMES + MODEL_BOOT_RESERVE_FRAMES;
/// A reserve of NO boot task (a test that wants a kernel that refuses every pre-seal spawn): a plain `usize::MAX` request is clamped to nothing, never a heap row (there are none).
pub const LEGACY_BOOT_TASKS: usize = usize::MAX;
/// The arena frames a reserve of `tasks` boot tasks takes ([`LEGACY_BOOT_TASKS`] takes none).
pub const fn boot_reserve_frames(tasks: usize) -> usize {
    if tasks == LEGACY_BOOT_TASKS {
        0
    } else {
        tasks.saturating_mul(taskframe::task_frames())
    }
}
pub use limits::{Limit, LimitStats, EPOCH_CAP, EPOCH_FIXED_OBJECTS, EPOCH_KIND_BOUNDS, MAX_CAP_NODES, MAX_CNODES, MAX_IRQ_BINDINGS, MAX_NOTIFICATIONS, MAX_PARTITION_WINDOWS, MAX_SHARES, MAX_TASKS};
pub mod pure;
/// The largest proportional-share weight the kernel accepts: [`STRIDE1`]. Past it the stride `STRIDE1 / weight` is 0 (SEL4-EQUIV, 2026-10-20).
pub const MAX_WEIGHT: u64 = STRIDE1;

/// Why a weight was refused at the API boundary. A refused call changes nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WeightError {
    /// The weight is above [`MAX_WEIGHT`]: its stride would be 0 and the task could never fall behind.
    AboveMaximum,
    /// No such task.
    UnknownTask,
}

pub use pure::{
    major_frame, partition_next, regions_overlap, stride_advance, stride_join, stride_next, stride_spawn_pass, window_at, Candidate,
    Window, STRIDE1,
};

// **THE ADMISSION TOKEN IS NOT THE KERNEL'S ANY MORE (B0, lane SEL4-EQUIV, 2026-10-20).** The kernel used to depend on `synthyrion_appreg` (and through it on
// `synthyrion_admit`, `synthyrion_mldsa`, `synthyrion_seqspine` and `synthyrion_predict`: about 6,200 lines of signature-verifying admission policy) only to read one bit,
// `requires_sandbox`, from an `&Admitted`. Verifying an application's admission is a job for the layer that creates sandboxes (L1, the Titan platform,
// OS-LAYERS-3), not for the 4,000-line kernel. The kernel now asks for AUTHORITY instead: [`Kernel::spawn_authorized`] needs a spawn capability the
// kernel itself minted ([`Kernel::sealed_spawn_cap`]) and is told, by whoever holds it, whether the task is to be confined. `synthyrion_appreg::KernelAdmit`
// puts the old `spawn_admitted(&Admitted, weight)` names back on `Kernel` for callers that hold an `Admitted`, so the compile-time token guarantee still
// holds on that path; it is no longer a property of the kernel crate.

pub use bindings::{VaultOutcome, VaultService};
#[cfg(any(test, feature = "vault-host"))]
pub use bindings::vault_seam_marker;
#[cfg(any(test, feature = "file-host"))]
use filedoor::FsBinding;
use space::Spaces;

/// The microkernel: a task table, a run queue, and message endpoints. Deterministic and side-effect-free
/// so it can be unit-tested; the bare-metal port swaps the modeled pieces (timer, MMU, trap entry) for HAL
/// calls without changing this policy.
pub struct Kernel {
    tasks: TaskTable,
    run_queue: VecDeque<u64>,
    next_id: u64,
    /// The real page-table trees the persisting syscalls act in — see [`Spaces`]. This is what makes
    /// `Task::aspace_root` load-bearing rather than recorded.
    spaces: Spaces,
    /// The key vault this kernel's `VaultOp` syscall reaches — see [`Kernel::attach_vault`]. `None`
    /// until a vault is attached, and a `VaultOp` with no vault attached is `Invalid`, never `Ok`:
    /// "there was nowhere to send it" must not be reported as "it was done".
    #[cfg(any(test, feature = "vault-host"))]
    vault: Option<alloc::boxed::Box<dyn VaultService>>,
    /// The backing store `MapMemory` mode [`MAP_MODE_FILE`] reaches -- see [`FsBinding`]. `None`
    /// until [`Kernel::attach_file_backing`]; a file map with nothing attached is `Invalid`, never `Ok`.
    #[cfg(any(test, feature = "file-host"))]
    fs: Option<FsBinding>,
    /// The kernel's capability-minting authority — the secret behind every [`synthyrion_capauth::SealedCap`]
    /// this kernel issues, and the thing [`Kernel::syscall_sealed`] verifies against. Never exposed: no
    /// accessor returns it, and `CapAuthority`'s `Debug` is redacted.
    // STACK-RED-MAIN-1: BOXED (4.2 KB epoch table). Inline, it is part of the Kernel-sized temporary that `init_in*` holds in its frame (16,488 B against a 16,384 B budget); boxed, the frame loses those 4.2 KB and
    // every later landing has room. `Box` derefs, so no call site changes. PLANT `plant_f28d_stack_inline` puts it (and `Spaces.empty`) back inline: the stack_frames test must convict it.
    #[cfg(not(feature = "plant_f28d_stack_inline"))]
    cap_authority: alloc::boxed::Box<epochs::KernelAuthority>,
    #[cfg(feature = "plant_f28d_stack_inline")]
    cap_authority: epochs::KernelAuthority,
    /// Published-but-not-yet-attached shares, by share id — see [`Share`]. An attach consumes its
    /// entry, so this table holds only offers still open, and [`Kernel::dispose`] prunes the offers
    /// a dead box can never make good on.
    /// F6/F7: only the COUNT and the table's address live here; the entries are words in the [`SHARE_TABLE_FRAMES`] frames reserved from the arena at construction (`sharetab.rs`).
    shares: sharetab::ShareTab,
    /// Next share id. Starts at 1 — `0` is never a valid share id, so a zeroed `args[3]` cannot
    /// accidentally name a real share.
    next_share: u64,
    /// **System virtual time for the stride tier** -- the pass of the task most recently dispatched by
    /// stride. Every join (spawn, wake, IPC delivery) clamps the joiner's pass up to it through
    /// [`stride_join`]; see that function for the measured starvation it closes.
    vtime: u64,
    /// **The partition schedule (time partitioning)** -- a cyclic list of windows; EMPTY means the core
    /// is not partitioned in time and [`Kernel::schedule_partitioned`] falls back to `schedule_2tier`.
    partition_schedule: partsched::PartSched,
    /// Ticks dispatched under the partition schedule; the window is `window_at(schedule, ptick)`.
    ptick: u64,
    /// **ONE VIRTUAL TIME PER PARTITION** (KERNEL-MATH-3, KM6-D5, 2026-10-09) -- partition root -> the pass
    /// of the task that partition most recently dispatched by stride. Used for every join instead of the
    /// global `vtime` once a partition schedule is installed ([`Kernel::join_vtime`]). MEASURED before it
    /// existed: the one global `vtime` was advanced by every partition and used by every partition's joins,
    /// so a partition whose tasks advance slowly fell behind it without bound, and a task woken there joined
    /// far ahead of its own peers -- box B's woken task waited 27 quanta after 10 frames and 2,997 after
    /// 1,000 (a wait growing with uptime), and box A's activity changed box B's internal order.
    pvtime: pvtime::PartVTime,
    /// Reply slots, notification objects and IRQ bindings (lane KERNEL-IPC) -- see `ipcx.rs`.
    x: ipcx::KernelX,
    /// Untyped memory, retype, and scheduling contexts (lane SEL4-EQUIV) -- see `objects.rs`.
    o: objects::KernelO,
    /// F20: IO spaces (DMA address spaces as capability objects) and the IOMMU backend port. See `iospace.rs`.
    io: iospace::KernelI,
    /// CNodes, capability slots and the derivation tree (lane SEL4-EQUIV, CAPS-SEL4-MODEL-1) -- see `cspace.rs`.
    c: cspace::KernelC,
    /// SELF-HEAL: the scrubber cursor, the fault log and the containment record (selfheal.rs).
    /// STACK-RED-MAIN-1: boxed (2.3 KB: the key scrubber and the fault log), for the same reason as `cap_authority`. `plant_f28d_stack_inline` puts it back inline too (all three inline = main's 16,4xx B).
    #[cfg(not(feature = "plant_f28d_stack_inline"))]
    sh: alloc::boxed::Box<selfheal::KernelH>,
    #[cfg(feature = "plant_f28d_stack_inline")]
    sh: selfheal::KernelH,
    /// The boot protocol state: the boot information of the root task (lane X86-KERNEL, B16) -- see `bootinfo.rs`.
    b: bootinfo::KernelB,
    /// Per-core scheduling: the task running on each core and each core's position in the partition schedule (B15 / F23) -- see `smpcore.rs`.
    s: smpcore::KernelS,
    /// Time protection: cache colours, core pinning and SMT confinement (TIME-PROT-1) -- see `timeprot.rs`.
    tp: timeprot::KernelTp,
    /// Which fixed-capacity table refused a row, and how often -- see `limits.rs`.
    lim: limits::LimitStats,
    /// VCPU and EPT objects, VM-exit delivery (lane B14) -- see `vcpu.rs`.
    h: vcpu::KernelH,
}

/// `MapMemory` `args[2]` — map fresh private frames at `args[0]` for `args[1]` bytes. The mode every
/// pre-sharing caller used implicitly, kept at `0` so their `args: [virt, len, 0, 0]` is unchanged.
pub const MAP_MODE_ANON: u64 = 0;

/// `MapMemory` `args[2]` — **publish** the caller's existing mapping `(args[0], args[1])` as a share
/// addressed to the task id in `args[3]`. Returns `Ok(share_id)`. Creates no mapping.
pub const MAP_MODE_SHARE_PUBLISH: u64 = 1;

/// `MapMemory` `args[2]` — **attach** the share whose id is in `args[3]` at `args[0]` (with `args[1]`
/// required to equal the share's length — a stated expectation, so a peer cannot be handed more or
/// less memory than it believed it was accepting). Returns `Ok(virt)`; the new pages resolve to the
/// owner's physical frames.
pub const MAP_MODE_SHARE_ATTACH: u64 = 2;

/// `MapMemory` `args[2]` — **map a file** (the [`FileId`] in `args[3]`) at `args[0]` for
/// `args[1]` bytes. The caller must hold a file grant ([`Kernel::install_file_grant`]) whose capability the
/// volume itself verifies; a read-only grant yields pages without `WRITABLE`. Every mapper of the
/// same file attaches to the SAME physical frames — sharing through the backing object — and a dirty
/// page is written back to the volume when the last mapping releases it. Returns `Ok(virt)`.
pub const MAP_MODE_FILE: u64 = 3;

#[cfg(feature = "compat_constant_secret")]
impl Default for Kernel {
    fn default() -> Self {
        #[allow(deprecated)]
        Self::new()
    }
}

/// Why a kernel's memory could not be built from the regions it was given (F24 part 2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemError {
    /// No regions, or a region of zero frames.
    Empty,
    /// A region start that is not 4 KiB-aligned, or a region that wraps.
    Unaligned,
    /// A region below 1 MiB (firmware, real-mode and legacy-device territory).
    BelowFloor,
    /// Two regions overlap, or they are not in ascending order.
    Overlap,
    /// A region overlaps a RESERVED range (the kernel image, the loader): handing it out would give a task memory the kernel itself runs from.
    OverlapsReserved,
    /// More frames than the model arena will manage.
    TooLarge,
    /// No region holds [`SHARE_TABLE_FRAMES`] contiguous frames, so the share table cannot be reserved.
    NoRoomForShareTable,
    // (the same variant also answers "no region holds the share table AND the boot-task reserve": see `table_region`)
    /// More than [`MAX_MEM_REGIONS`] regions.
    TooManyRegions,
}

/// The tag a real-memory scene prints when its memory layout was refused and the kernel it runs is the MODEL kernel instead (HEAPROW-INBOX-1c). A real-memory proof and a roll-call row treat a line carrying it as RED.
pub const MODEL_FALLBACK_TAG: &str = "MODEL-FALLBACK";

impl MemError {
    /// Why the layout was refused, as one word for the `MODEL-FALLBACK` line.
    pub const fn reason(&self) -> &'static str {
        match self {
            MemError::Empty => "empty-region-list",
            MemError::Unaligned => "region-unaligned",
            MemError::BelowFloor => "region-below-floor",
            MemError::Overlap => "regions-overlap-or-unordered",
            MemError::OverlapsReserved => "region-overlaps-reserved",
            MemError::TooLarge => "too-many-frames",
            MemError::NoRoomForShareTable => "no-region-holds-share-table-and-boot-task-reserve",
            MemError::TooManyRegions => "too-many-regions",
        }
    }
}

/// **Which boot region holds the share table**: the first with at least [`SHARE_TABLE_FRAMES`] frames (`check_memory` refuses a layout with none). The kernel reserves the table's frames at the
/// END of that region when it is built, so a boot root that hands the region over as ONE root untyped must use [`region_untyped_frames`], not the raw frame count.
pub fn share_table_region(regions: &[(u64, u64)]) -> Option<usize> {
    table_region(regions, MODEL_MEMORY_BOOT_TASKS)
}

/// **Which boot region holds the share table AND the boot-task reserve** (HEAPROW-INBOX-1c): the first with at least [`SHARE_TABLE_FRAMES`] + [`boot_reserve_frames`]`(boot_tasks)` frames. Both are taken from the END of
/// that region when the kernel is built.
pub fn table_region(regions: &[(u64, u64)], boot_tasks: usize) -> Option<usize> {
    let need = (SHARE_TABLE_FRAMES as u64).saturating_add(boot_reserve_frames(boot_tasks) as u64);
    regions.iter().position(|r| r.1 >= need)
}

/// **The frames the boot root CNode is charged, whatever its size** (F6/F7 gap 6): a root CNode of up to [`CNODE_MAX_BITS`] bits, every slot charged full ([`cnode_frames`], 47 frames at 256
/// slots). It was ONE frame while a CNode was charged by its empty slots, so every boot region kept one frame back for it; it is now this many, kept back in ONE region.
pub const ROOT_CNODE_SLACK_FRAMES: usize = match cspace::cnode_frames(CNODE_MAX_BITS) {
    // the boot CNode's own root region also holds its header frame (HEADER-FRAMES-TOP-1): the cost function, `region_frames_for(cnode_frames, 1)`
    Some(f) => objects::region_frames_for(f, 1),
    None => 2,
};

/// **Which boot region keeps the root CNode's frames back**: the region with the most frames (the first of equals), so a small region is never asked for more than it has. `None` for no regions.
pub fn root_cnode_region(regions: &[(u64, u64)]) -> Option<usize> {
    let mut best: Option<(usize, u64)> = None;
    for (i, r) in regions.iter().enumerate() {
        match best {
            Some((_, f)) if f >= r.1 => {}
            _ => best = Some((i, r.1)),
        }
    }
    match best {
        Some((i, _)) => Some(i),
        None => None,
    }
}

/// The frames of boot region `i` that can be handed over as ONE root untyped: the region's frames, less what the root CNode needs back (the region [`root_cnode_region`] keeps
/// [`ROOT_CNODE_SLACK_FRAMES`] back, every other region one frame as before), and for the region that holds the share table also less [`SHARE_TABLE_FRAMES`]. `None` for a region that
/// has no frame left over (or an index past the list).
pub fn region_untyped_frames(regions: &[(u64, u64)], i: usize) -> Option<usize> {
    region_untyped_frames_reserve(regions, i, MODEL_MEMORY_BOOT_TASKS)
}

/// [`region_untyped_frames`] for a kernel built with NO boot-task reserve (a model/test configuration, HEAPROW-INBOX unit 6).
pub fn region_untyped_frames_no_boot_reserve(regions: &[(u64, u64)], i: usize) -> Option<usize> {
    region_untyped_frames_reserve(regions, i, 0)
}

/// [`region_untyped_frames`] for a kernel built with a boot-task reserve of `boot_tasks` (HEAPROW-INBOX-1c): the region that holds the share table also gives up the reserve's frames.
pub fn region_untyped_frames_reserve(regions: &[(u64, u64)], i: usize, boot_tasks: usize) -> Option<usize> {
    let frames = regions.get(i)?.1;
    let reserved = if table_region(regions, boot_tasks) == Some(i) { (SHARE_TABLE_FRAMES as u64).saturating_add(boot_reserve_frames(boot_tasks) as u64) } else { 0 };
    let slack = if root_cnode_region(regions) == Some(i) { ROOT_CNODE_SLACK_FRAMES as u64 } else { 1 };
    usize::try_from(frames.checked_sub(slack)?.checked_sub(reserved)?).ok()
}

/// A stack-frame PLANT's local (features `plant_stack_frame_over_budget`, `plant_frame_known_grown`, `plant_frame_unlisted`; never shipped): `N` bytes that stay alive until the end of the
/// scope that holds them (the `Drop` observes them), so they cannot share a stack slot with another local and the frame really grows by `N`.
#[cfg(any(feature = "plant_stack_frame_over_budget", feature = "plant_frame_known_grown", feature = "plant_frame_unlisted"))]
pub(crate) struct FramePad<const N: usize>([u8; N]);

#[cfg(any(feature = "plant_stack_frame_over_budget", feature = "plant_frame_known_grown", feature = "plant_frame_unlisted"))]
impl<const N: usize> FramePad<N> {
    pub(crate) fn new(seed: u8) -> Self {
        let mut p = FramePad([0u8; N]);
        for (i, b) in p.0.iter_mut().enumerate() {
            *b = (i as u8) ^ seed;
        }
        p
    }
}

#[cfg(any(feature = "plant_stack_frame_over_budget", feature = "plant_frame_known_grown", feature = "plant_frame_unlisted"))]
impl<const N: usize> Drop for FramePad<N> {
    fn drop(&mut self) {
        core::hint::black_box(&mut self.0);
    }
}

/// Lowest physical address a region may start at.
pub const MEM_FLOOR: u64 = 0x10_0000;
/// Most frames (4 KiB) the model arena built from real regions will manage (4 GiB).
pub const MEM_MAX_FRAMES: u64 = 1 << 20;
/// DESTROY-HEAP-1 kind B (cnode unit, F28D): the bound of every frame-list walk of a space teardown (`dispose_with`): each list holds at most one place per arena frame (`framelist.rs`), so a walk takes at most
/// MEM_MAX_FRAMES steps. A literal so the loop-row binder can read it; the assertion pins it to the arena bound (ARENA-BOUND-1). The side list holds one more place than the frame lists.
pub(crate) const DISPOSE_LIST_MAX: usize = 1048576;
pub(crate) const DISPOSE_SIDES_MAX: usize = 1048577;
const _: () = assert!(DISPOSE_LIST_MAX == MEM_MAX_FRAMES as usize);
const _: () = assert!(DISPOSE_SIDES_MAX == MEM_MAX_FRAMES as usize + 1);
/// Most real memory regions the kernel will be built over (F29: `Spaces::real_phys` walks the region list on every object-memory access, so the list needs an ENFORCED length). A layout with more
/// is refused by `check_memory` (`MemError::TooManyRegions`) and the kernel is not built.
///
/// **BASIS (measured, 2026-11-02):** the boot logs under `boot_uefi/hwrun/` report the firmware memory map of the test server silicon runs as 86 to 89 descriptors of ALL types per `GetMemoryMap`
/// (`entries=`), and the number of memory ranges the boot recorded as 103 to 124 (`usable-RAM=... ranges=`; 62 log lines, largest 124). The kernel does NOT coalesce regions, and the
/// boot scenes today hand it ONE region, so the real count is far below the map's; but the cap is set against the LARGEST measured map, not the regions used today: 1024 is more than
/// 8 times the largest count measured (the rule was at least 4 times). The QEMU/OVMF map sizes were not found in the logs and are not part of this basis. A larger map is refused, never
/// truncated.
pub const MAX_MEM_REGIONS: usize = 1024;
/// F29-SYSCALL: the pages one batch of `dispatch_unmap` takes, in a fixed array on the stack (64 x 16 B = 1 KiB): the unmap of a region of any length is a counted loop of batches, never a growing list.
pub(crate) const UNMAP_BATCH: usize = 64;
/// F29B (PREEMPTIBLE-LONG-OPS-1): the most frames one colour domain's pool holds. A donation past it is refused whole, so the pool`s `contains` / `retain` / `push` cost a bounded number of steps.
pub const MAX_COLOUR_POOL: usize = 4096;
/// F29B unit H: the most held frames one `tlb_shootdown_complete` releases. The rest stay held (safe: held is the conservative state) and go with the next completed shootdown, whose epoch is later.
pub const HOLD_RELEASE_STEP: usize = 1024;

impl Kernel {
    /// **F24 part 2: a kernel whose memory IS the given real physical regions** `(start, frames)`, ascending and disjoint, each at or above [`MEM_FLOOR`], none overlapping a
    /// `reserved` range `(start, length in bytes)` such as the kernel image or the loader. The root untyped regions a boot hands over are then carved out of exactly these
    /// ranges, and the boot information reports their real addresses. What this is NOT: the frames are not yet backed by real mappings, so the kernel still keeps their
    /// contents in its model; the claim is about WHICH memory the kernel treats as its own, not that a ring-3 task can already touch it.
    pub fn with_secret_and_memory(secret: [u8; 64], regions: &[(u64, u64)], reserved: &[(u64, u64)]) -> Result<Self, MemError> {
        Self::with_secret_and_memory_reserve(secret, regions, reserved, MODEL_MEMORY_BOOT_TASKS)
    }

    /// [`Kernel::with_secret_and_memory`] with the BOOT-TASK RESERVE named (HEAPROW-INBOX-1c): `boot_tasks` task objects' frames are taken from the end of the region that holds the share table.
    pub fn with_secret_and_memory_reserve(secret: [u8; 64], regions: &[(u64, u64)], reserved: &[(u64, u64)], boot_tasks: usize) -> Result<Self, MemError> {
        Self::check_memory_reserve(regions, reserved, boot_tasks)?;
        // Built ONCE: a `let mut k = with_secret(..); k.spaces = ..; Ok(k)` here kept a whole Kernel (about 60 KB) in a local in this frame AND the one inside `with_secret`.
        Ok(Self::build(secret, Spaces::with_memory(regions, reserved, boot_tasks)))
    }

    /// The region checks of [`Kernel::with_secret_and_memory`], on their own: the in-place constructor applies exactly the same rules, and a boot self-test that only wants to know whether a layout is refused
    /// can ask here WITHOUT building a `Kernel` (a `Result<Kernel, _>` temporary is about 51 KB of stack even when it is an `Err`).
    pub fn check_memory(regions: &[(u64, u64)], reserved: &[(u64, u64)]) -> Result<(), MemError> {
        Self::check_memory_reserve(regions, reserved, MODEL_MEMORY_BOOT_TASKS)
    }

    /// [`Kernel::check_memory`] for a kernel built with a boot-task reserve of `boot_tasks` (HEAPROW-INBOX-1c): the share table AND the reserve must fit contiguously in one region.
    pub fn check_memory_reserve(regions: &[(u64, u64)], reserved: &[(u64, u64)], boot_tasks: usize) -> Result<(), MemError> {
        if regions.is_empty() || regions.iter().any(|r| r.1 == 0) {
            return Err(MemError::Empty);
        }
        // the reserved list is kept (device regions are checked against it) and bounded like the region list
        if reserved.len() > MAX_MEM_REGIONS {
            return Err(MemError::TooManyRegions);
        }
        #[cfg(not(feature = "plant_f29_regions_nocap"))]
        if regions.len() > MAX_MEM_REGIONS {
            return Err(MemError::TooManyRegions);
        }
        let mut prev_end = 0u64;
        let mut total = 0u64;
        for &(start, frames) in regions {
            if start % 4096 != 0 {
                return Err(MemError::Unaligned);
            }
            let Some(end) = frames.checked_mul(4096).and_then(|b| start.checked_add(b)) else { return Err(MemError::Unaligned) };
            if start < MEM_FLOOR {
                return Err(MemError::BelowFloor);
            }
            if start < prev_end {
                return Err(MemError::Overlap);
            }
            #[cfg(not(feature = "plant_mem_overlap_ok"))]
            if reserved.iter().any(|&(rs, rl)| start < rs.saturating_add(rl) && rs < end) {
                return Err(MemError::OverlapsReserved);
            }
            #[cfg(feature = "plant_mem_overlap_ok")]
            let _ = reserved; // the plant: a region over the kernel image is accepted
            prev_end = end;
            total = total.saturating_add(frames).saturating_add(1);
        }
        if total > MEM_MAX_FRAMES {
            return Err(MemError::TooLarge);
        }
        if table_region(regions, boot_tasks).is_none() {
            return Err(MemError::NoRoomForShareTable);
        }
        Ok(())
    }

    /// **The real constructor.** `secret` is the kernel's capability-minting key and must come from
    /// platform entropy (DICE-derived at boot, a hardware RNG, or the sealed measurement) — whoever knows
    /// it can mint a capability for any endpoint or task in the system.
    ///
    /// **Stack (12z):** a `Kernel` is about 51 KB. This builds it in place in the caller's local (a 1.7 KB frame, no second copy), which is fine for the HOST-SIDE callers (the proof and test code in `synthyrion_kmath`, the std
    /// `crates/kernel` boot path: threads of 1-2 MiB, so one local is about 2.5% of the smallest). BARE-METAL boot roots must NOT hold one in a local: they use [`Kernel::init_in`] into a static, and
    /// `tests/boot_stack_depth.rs` fails the build if `efi_main` goes over its stack budget.
    pub fn with_secret(secret: [u8; 64]) -> Self {
        Self::with_secret_and_arena(secret, space::FRAME_ARENA_FRAMES)
    }

    /// **Build the kernel INTO a caller-owned slot** (a boot root's single `static`), never into a local. A `Kernel` is about 51 KB (the share table alone is 48 KB), so a boot root that
    /// held one in a local and then moved it to its static needed that much stack twice. The slot is overwritten (an old kernel in it is dropped). Returns the placed kernel.
    /// The peak stack of this call is the one build frame (budget in `tests/stack_frames.rs`); nothing is returned by value.
    #[inline(never)] // a thin delegate now: the 59 KB temporary lives in `init_in_with_arena`'s frame (gone on return), never baked into a caller's frame for the caller's whole life
    pub fn init_in(slot: &mut Option<Kernel>, secret: [u8; 64]) -> &mut Kernel {
        // a thin delegate (KERNEL-firmware-HEAP-1): the body, its stack discipline and its panic sites exist ONCE, in `init_in_with_arena`
        Self::init_in_with_arena(slot, secret, DEFAULT_MODEL_ARENA_FRAMES)
    }

    /// [`Kernel::init_in`] with the MODEL ARENA SIZE named by the caller (KERNEL-firmware-HEAP-1); `init_in` is this with [`DEFAULT_MODEL_ARENA_FRAMES`]. The model arena's per-frame columns (frame table, owners, links, the dense
    /// object-memory directory) are allocated ONCE at creation and scale with `arena_frames`; on a never-freeing 16 MiB heap (the legacy-firmware disk slot) the default 65,536 frames cost ~5 MiB and the boot ran out of heap at T41. A
    /// boot root that knows how many frames its scenes use passes that (plus a stated margin) instead. `arena_frames` is raised to [`MIN_MODEL_ARENA_FRAMES`] (`SHARE_TABLE_FRAMES + 1`, a compile-time constant) when smaller: the
    /// share table is reserved from the arena, so a smaller one could not hold it; the raise is a plain `max`, no arithmetic on the request. This is the function that builds the Kernel-sized temporary, so it carries the
    /// `#[inline(never)]` and the stack plant `init_in` used to (the temporary must live in THIS call's frame, gone on return, never baked into a caller's frame; budget in `tests/stack_frames.rs`).
    #[inline(never)]
    pub fn init_in_with_arena(slot: &mut Option<Kernel>, secret: [u8; 64], arena_frames: usize) -> &mut Kernel {
        Self::init_in_with_arena_reserve(slot, secret, arena_frames, MODEL_BOOT_TASKS)
    }

    /// [`Kernel::init_in_with_arena`] with the BOOT-TASK RESERVE named (HEAPROW-INBOX-1c): the arena is raised to the share table, one frame and the reserve's `boot_tasks` task objects. A PRODUCTION boot
    /// root passes its own measured count here (`<= MAX_BOOT_TASKS`), never the model default.
    #[inline(never)]
    pub fn init_in_with_arena_reserve(slot: &mut Option<Kernel>, secret: [u8; 64], arena_frames: usize, boot_tasks: usize) -> &mut Kernel {
        // the plant (a 12 KiB local alive for the whole call, so it cannot share the Kernel-sized temporary's stack slot): over the 16 KiB builder budget of `tests/stack_frames.rs`
        #[cfg(feature = "plant_stack_frame_over_budget")]
        let _pad = FramePad::<{ 12 * 1024 }>::new(secret[0]);
        let floor = MIN_MODEL_ARENA_FRAMES.saturating_add(boot_reserve_frames(boot_tasks));
        let k = slot.insert(Self::with_secret_model_boot_reserve(secret, arena_frames.max(floor), boot_tasks));
        // the machine build has no host emulation: the reserve gets its own small window (a scene's window may replace it); built in the slot, never as a second Kernel-sized local
        #[cfg(all(not(any(test, feature = "host-emu")), feature = "boot_reserve"))]
        let _ = k.attach_boot_reserve_model();
        k
    }

    /// [`Kernel::init_in`] over real memory regions, with exactly the checks of [`Kernel::with_secret_and_memory`]; when they refuse, the slot gets the model-arena kernel instead (what a boot root did by
    /// hand with `Err(_) => model()`). The `bool` says which one it is: `true` = the kernel owns the given regions. One function, so the caller never needs the slot again after a failed attempt.
    #[inline(never)] // as `init_in`
    pub fn init_in_with_memory_or_model<'a>(slot: &'a mut Option<Kernel>, secret: [u8; 64], regions: &[(u64, u64)], reserved: &[(u64, u64)]) -> (&'a mut Kernel, bool) {
        let (k, fell_back) = Self::init_in_with_memory_or_model_reserve(slot, secret, regions, reserved, MODEL_MEMORY_BOOT_TASKS);
        (k, fell_back.is_none())
    }

    /// **HEAPROW-INBOX-1c: the memory constructor that NEVER falls back silently.** As [`Kernel::init_in_with_memory_or_model`] with the boot-task reserve named; the second value is `None` when the kernel owns
    /// the regions and `Some(reason)` when the layout was refused and the slot holds the MODEL kernel instead. A real-memory scene prints [`MemError::fallback_line`] for it (`MODEL-FALLBACK`), and a real-memory
    /// proof treats that line as RED: a scene that quietly became a model scene proves nothing about real memory.
    #[inline(never)] // as `init_in`
    pub fn init_in_with_memory_or_model_reserve<'a>(slot: &'a mut Option<Kernel>, secret: [u8; 64], regions: &[(u64, u64)], reserved: &[(u64, u64)], boot_tasks: usize) -> (&'a mut Kernel, Option<MemError>) {
        match Self::check_memory_reserve(regions, reserved, boot_tasks) {
            Ok(()) => (slot.insert(Self::build(secret, Spaces::with_memory(regions, reserved, boot_tasks))), None),
            Err(e) => (slot.insert(Self::with_secret(secret)), Some(e)),
        }
    }

    /// **B13: the same kernel with a modelled frame arena of `arena_frames` 4 KiB frames** (the default is 65,536 = 256 MiB). This is a configuration of the MODEL, labelled as such: it exists so a
    /// test can make a 1 GiB frame actually EXIST (it needs 262,144 frames plus up to 262,143 of alignment padding, so >= 524,288). A hardware port takes the real memory map instead.
    pub fn with_secret_and_arena(secret: [u8; 64], arena_frames: usize) -> Self {
        Self::with_secret_model_boot_reserve(secret, arena_frames, MODEL_BOOT_TASKS)
    }

    /// **A MODEL/TEST configuration** (HEAPROW-INBOX-1c): the model arena with the boot-task reserve named. A production boot path never calls this (a guard test scans the boot crates); it exists so a test that
    /// spawns more tasks before the hand-off than [`MODEL_BOOT_TASKS`] says so, and so a production kernel is built through `init_in_with_arena_reserve` with its own measured count.
    pub fn with_secret_model_boot_reserve(secret: [u8; 64], arena_frames: usize, boot_tasks: usize) -> Self {
        Self::build(secret, Spaces::with_frames_reserve(arena_frames, boot_tasks))
    }

    // ---- HEAPROW-INBOX unit 6: the labelled NO-RESERVE model/test configurations. The plain constructors carry a reserve of MODEL_BOOT_TASKS (16) boot tasks (192 frames, 768 KiB of the model arena). A test whose SUBJECT is
    // frame accounting (arena equations, region layouts, record frames) and that spawns nothing before the hand-off names that: a kernel with no boot-task reserve refuses every pre-seal spawn (`Limit::Tasks`).
    /// [`Kernel::with_secret`] with NO boot-task reserve (a model/test configuration).
    pub fn with_secret_no_boot_reserve(secret: [u8; 64]) -> Self {
        Self::with_secret_model_boot_reserve(secret, DEFAULT_MODEL_ARENA_FRAMES, 0)
    }
    /// [`Kernel::with_secret_and_arena`] with NO boot-task reserve (a model/test configuration).
    pub fn with_secret_and_arena_no_boot_reserve(secret: [u8; 64], arena_frames: usize) -> Self {
        Self::with_secret_model_boot_reserve(secret, arena_frames, 0)
    }
    /// [`Kernel::with_secret_and_memory`] with NO boot-task reserve (a model/test configuration).
    pub fn with_secret_and_memory_no_boot_reserve(secret: [u8; 64], regions: &[(u64, u64)], reserved: &[(u64, u64)]) -> Result<Self, MemError> {
        Self::with_secret_and_memory_reserve(secret, regions, reserved, 0)
    }
    /// [`Kernel::check_memory`] with NO boot-task reserve (a model/test configuration).
    pub fn check_memory_no_boot_reserve(regions: &[(u64, u64)], reserved: &[(u64, u64)]) -> Result<(), MemError> {
        Self::check_memory_reserve(regions, reserved, 0)
    }
    /// [`Kernel::init_in`] with NO boot-task reserve (a model/test configuration).
    pub fn init_in_no_boot_reserve(slot: &mut Option<Kernel>, secret: [u8; 64]) -> &mut Kernel {
        Self::init_in_with_arena_reserve(slot, secret, DEFAULT_MODEL_ARENA_FRAMES, 0)
    }
    /// [`Kernel::init_in_with_arena`] with NO boot-task reserve (a model/test configuration).
    pub fn init_in_with_arena_no_boot_reserve(slot: &mut Option<Kernel>, secret: [u8; 64], arena_frames: usize) -> &mut Kernel {
        Self::init_in_with_arena_reserve(slot, secret, arena_frames, 0)
    }
    /// [`Kernel::init_in_with_memory_or_model`] with NO boot-task reserve (a model/test configuration).
    pub fn init_in_with_memory_or_model_no_boot_reserve<'a>(slot: &'a mut Option<Kernel>, secret: [u8; 64], regions: &[(u64, u64)], reserved: &[(u64, u64)]) -> (&'a mut Kernel, bool) {
        let (k, why) = Self::init_in_with_memory_or_model_reserve(slot, secret, regions, reserved, 0);
        (k, why.is_none())
    }

    /// The one place a `Kernel` is written down, so exactly one Kernel-sized temporary exists during construction (measured: the frame of this function is about 51 KB, see tests/kernel_size.rs).
    fn build(secret: [u8; 64], spaces: Spaces) -> Self {
        let share_base = spaces.share_base;
        let frames = spaces.pmm.total();
        Self {
            tasks: TaskTable::sized(frames),
            run_queue: VecDeque::with_capacity(MAX_TASKS),
            next_id: 1,
            spaces,
            #[cfg(any(test, feature = "vault-host"))]
            vault: None,
            #[cfg(any(test, feature = "file-host"))]
            fs: None,
            #[cfg(not(feature = "plant_f28d_stack_inline"))]
            cap_authority: alloc::boxed::Box::new(epochs::KernelAuthority::new(secret)),
            #[cfg(feature = "plant_f28d_stack_inline")]
            cap_authority: epochs::KernelAuthority::new(secret),
            shares: sharetab::ShareTab::new(share_base),
            next_share: 1,
            vtime: 0,
            partition_schedule: partsched::PartSched::new(),
            ptick: 0,
            pvtime: pvtime::PartVTime::EMPTY,
            lim: limits::LimitStats::default(),
            x: ipcx::KernelX::sized(frames),
            o: objects::KernelO::sized(),
            io: iospace::KernelI::default(),
            c: cspace::KernelC::new(),
            #[cfg(not(feature = "plant_f28d_stack_inline"))]
            sh: alloc::boxed::Box::new(selfheal::KernelH::default()),
            #[cfg(feature = "plant_f28d_stack_inline")]
            sh: selfheal::KernelH::default(),
            b: bootinfo::KernelB::with_reports(),
            s: smpcore::KernelS::default(),
            h: vcpu::KernelH::sized(frames),
            tp: timeprot::KernelTp::default(),
        }
    }

    /// The virtual time a task of `partition` joins at: the partition's own once a partition schedule is
    /// installed (KM6-D5), the system's otherwise.
    fn join_vtime(&self, partition: u64) -> u64 {
        if self.partition_schedule.is_empty() {
            self.vtime
        } else {
            self.pvtime.get(partition).unwrap_or(self.vtime)
        }
    }

    /// Compatibility constructor — **a fixed, compiled-in capability secret**.
    ///
    /// Kept so no existing caller breaks (move-and-supersede, never delete). Deprecated because the secret
    /// is a literal in this file. **Use [`Kernel::with_secret`] in anything that runs for real.**
    #[cfg(feature = "compat_constant_secret")]
    #[deprecated(
        since = "0.0.1",
        note = "uses a compiled-in capability secret; call `Kernel::with_secret(secret)` with platform entropy"
    )]
    pub fn new() -> Self {
        Self::with_secret(*b"synt.microkernel.compat.secret.1synt.microkernel.compat.secret.1")
    }

    /// The object a spawn-authority capability names: kind [`ObjKind::Task`], object `u64::MAX` (task ids count up from 1 and never reach it).
    pub const SPAWN_OBJECT: u64 = u64::MAX;

    /// **Mint the authority to create tasks** (kind Task, object [`Kernel::SPAWN_OBJECT`]). The boot code hands it to L1, the layer that verifies
    /// admission and creates sandboxes; holding it with WRITE is what lets a caller put a task on the run queue through [`Kernel::spawn_authorized`].
    /// Withdrawn like any capability: `revoke_object_caps(Kernel::SPAWN_OBJECT)`.
    pub fn sealed_spawn_cap(&self, rights: Rights) -> synthyrion_capauth::SealedCap {
        self.cap_authority.mint(ObjKind::Task, Self::SPAWN_OBJECT, rights)
    }

    /// The object a sandbox-controller capability names: kind [`ObjKind::Task`], object `u64::MAX - 1`.
    pub const SANDBOX_OBJECT: u64 = u64::MAX - 1;

    /// **Mint the sandbox-controller authority** (kind Task, object [`Kernel::SANDBOX_OBJECT`]): what lets L1, the layer that creates sandboxes, bind a
    /// parked confined task to a box's address space ([`Kernel::place_authorized`]) and tear a dead box down ([`Kernel::dispose_authorized`]).
    pub fn sealed_sandbox_cap(&self, rights: Rights) -> synthyrion_capauth::SealedCap {
        self.cap_authority.mint(ObjKind::Task, Self::SANDBOX_OBJECT, rights)
    }

    fn sandbox_authority(&self, cap: &synthyrion_capauth::SealedCap) -> bool {
        self.cap_verify(cap) && cap.kind() == ObjKind::Task && cap.object() == Self::SANDBOX_OBJECT && cap.allows(Rights::WRITE)
    }

    fn spawn_authority(&self, cap: &synthyrion_capauth::SealedCap) -> bool {
        self.cap_verify(cap) && cap.kind() == ObjKind::Task && cap.object() == Self::SPAWN_OBJECT && cap.allows(Rights::WRITE)
    }

    /// Whether the gate said the task behind `id` must be confined. `None` for an unknown task.
    ///
    /// `Some(false)` for a task created via the ungated [`spawn`](Self::spawn) — the field records what
    /// the gate decided, and the gate deciding nothing is not the same as it deciding "unconfined".
    pub fn requires_sandbox(&self, id: u64) -> Option<bool> {
        self.tasks.get(&id).map(|t| t.core(&self.spaces.obj_ram).requires_sandbox)
    }

    /// **THE AUTHORISED SPAWN (B0).** Put a task on the run queue under the spawn authority. `requires_sandbox` is the verdict of whoever holds the
    /// authority (L1, after verifying the artifact's admission): the kernel records it and enforces it, it does not re-derive it. `Denied` without a
    /// genuine spawn capability with WRITE; nothing is created. `weight` is the caller's: a proportional share is a Governor allocation, not an
    /// admission question.
    ///
    /// # A CONFINED verdict PARKS the task (G-C/G-I, 2026-08-05)
    ///
    /// If `requires_sandbox`, the task comes out of this call **awaiting placement**: it has no address space (`aspace_root == 0`) and the three
    /// PERSISTING syscalls are `Denied` until [`place`](Self::place) binds it to a live `SessionBox`. It remains *schedulable*: parking is about where
    /// its state may land, not about starving it.
    // synthyrion-mediation: argued -- the gate is the `&SealedCap` spawn-authority parameter, verified against this kernel's own secret before anything is created (B0: the kernel no longer links the `Admitted` admission policy; L1 verifies admission and holds this capability); `synthyrion_appreg::KernelAdmit::spawn_admitted` keeps the `&Admitted` form for a caller that holds the token
    pub fn spawn_authorized(&mut self, auth: &synthyrion_capauth::SealedCap, requires_sandbox: bool, weight: u64) -> Result<u64, SysResult> {
        if !self.spawn_authority(auth) {
            return Err(SysResult::Denied);
        }
        if weight > MAX_WEIGHT {
            return Err(SysResult::Invalid);
        }
        // SCHED-DOMAIN-1: an unconfined task lives in the kernel partition at once; a confined one is parked and joins a partition at placement.
        if !requires_sandbox && self.would_split_domains(KERNEL_ASPACE_ROOT) {
            return Err(SysResult::Denied);
        }
        if self.creation_sealed() {
            return Err(SysResult::Denied);
        }
        // TASK-HEAP-ROW-BOUND-1 (e) AMENDED: once the root task exists (the hand-off) the authorised spawn is closed as the ungated one already is (B16 in `spawn_weighted`): a task after the
        // boot is RETYPED out of the root's untyped, never a heap row. The other legacy creators stay open until the production seal (their tests retire with them, LANE_STATE 2af).
        // Planted fault (`plant_boot_authspawn_open`): the authorised spawn ignores the hand-off.
        #[cfg(not(feature = "plant_boot_authspawn_open"))]
        if self.boot_info().is_some() {
            return Err(SysResult::Denied);
        }
        if self.task_table_full() {
            return Err(SysResult::WouldBlock);
        }
        // HEAPROW-INBOX-1c: born in a slot of the boot-task reserve (a spent reserve refuses, counted as `Limit::Tasks`)
        let Some(id) = self.spawn_boot_task(weight) else { return Err(SysResult::WouldBlock) };
        if let Some(t) = self.tasks.get_mut(&id) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.requires_sandbox = requires_sandbox);
            if requires_sandbox {
                // PARK. No address space, so nothing this task maps can land anywhere, because there is nowhere for it to land.
                t.update_core(&mut self.spaces.obj_ram, |p| p.awaiting_placement = true);
                t.update_core(&mut self.spaces.obj_ram, |p| p.aspace_root = 0);
            }
        }
        Ok(id)
    }

    /// **THE ONLY EXIT FROM PARKING** (G-C/G-I). Bind a parked confined task to a live sandbox, so its
    /// persisting syscalls act inside the box's address space.
    ///
    /// The `&synthyrion_sandbox::Placement` parameter is the enforcement, in the identical shape
    /// `synthyrion_task::place` and `synthyrion_proc::place` adopted: private fields, no public constructor, minted
    /// only by `SessionBox::placement()` while the box is un-scrubbed. A caller with no live box cannot
    /// produce the argument, so "let a confined task persist state outside a sandbox" is not a branch
    /// that can be taken — it is a call that cannot be written. That is the standing ruling *"nothing is
    /// INTERPRETED outside a sandbox"* discharged by the type checker rather than by a runtime test that
    /// someone must remember to keep able to fail.
    ///
    /// The address space becomes the **box's**, never one the caller chose. Returns `false` for an
    /// unknown task or one that was not awaiting placement (placing an unconfined task is a no-op
    /// refusal, not an error path that could be leaned on).
    // synthyrion-mediation: argued -- the gate is the `&SealedCap` sandbox-controller parameter, verified against this kernel's own secret before the task is bound (B0-2: the kernel no longer links `synthyrion_sandbox`; the `Placement` token form lives in `synthyrion_sandbox::KernelPlace`)
    pub fn place_authorized(&mut self, auth: &synthyrion_capauth::SealedCap, id: u64, aspace_root: u64) -> Result<bool, SysResult> {
        if !self.sandbox_authority(auth) {
            return Err(SysResult::Denied);
        }
        // SCHED-DOMAIN-1: armed and unscheduled, a second partition is refused (the global scheduler would leak timing across it).
        if self.tasks.get(&id).is_some_and(|t| t.core(&self.spaces.obj_ram).awaiting_placement) && self.would_split_domains(if aspace_root == 0 { KERNEL_ASPACE_ROOT } else { aspace_root }) {
            return Err(SysResult::Denied);
        }
        // F7: once object creation is SEALED no tree can be legacy-born: a box root nobody charged (no tree for that number exists) cannot be placed into -- the legacy path would create the tree, from the
        // kernel heap, on the first map. PLANT (`plant_space_place_unsealed`): the check is gone.
        #[cfg(not(feature = "plant_space_place_unsealed"))]
        if self.object_creation_sealed() && aspace_root != 0 && aspace_root != KERNEL_ASPACE_ROOT && !self.spaces.has_space(aspace_root) {
            return Err(SysResult::Denied);
        }
        Ok(self.place_inner(id, aspace_root))
    }

    /// **F7 census: the roots of address-space trees that are LEGACY-BORN** -- created on first use for a number nobody charged (neither the kernel's own space nor one whose root table is a frame a task
    /// retyped out of an untyped). Empty is the goal once the boot has sealed object creation; before the seal the legacy sandbox path may still make them.
    pub fn legacy_born_spaces(&self) -> Vec<u64> {
        self.spaces.roots.births().filter(|(r, b)| *b == SpaceBirth::Legacy && self.spaces.roots.has_born(*r)).map(|(r, _)| r).collect()
    }

    /// **F7 HEAP-1 census of the address-space model**: what the kernel holds on its heap for address spaces ([`SpaceHeapCensus`]). The model state (every table page's entries, check words and parity) is
    /// still heap memory for every tree -- `table_bytes` is its size -- but for a CHARGED tree every intermediate table must shadow a donated frame (`uncharged_in_charged == 0`), and after the
    /// object-creation seal no user tree may hold a bump-sourced table (`uncharged_user_tables == 0`).
    /// **The link scan** (BYROOT-1): for every tree, every link of its table, supply and supplied chains verifies against its check word and each chain is exactly as long as its count, the tree is not poisoned,
    /// and every table frame on its chain is recorded in the frame table's owner column as THIS tree's. The kernel's tests run it after every operation.
    pub fn table_links_verified(&self) -> bool {
        // a check, not a counter: any link or record fault makes it `false`, so the observation is the answer (the readers' health is not needed)
        self.spaces.roots.born_roots().all(|root| match self.spaces.space(root) {
            Some(space) => space.record_trusted() && space.verify_links() && !space.is_poisoned() && space.table_frames().iter().all(|f| self.spaces.frame_tab.table_owner_hint(*f).is_some_and(|o| o == root)),
            None => false,
        })
    }

    /// **BYROOT-OBSERVERS-1:** returns the census and what reading the trees observed. The census reads each tree's record and its chain counts, never a table ENTRY, so a healthy kernel returns
    /// [`synthyrion_vmm::ReadHealth::NONE`] (documented, not exempted: a tree whose record cannot be read IS an observation and comes back in the health).
    pub fn space_heap_census(&self) -> (SpaceHeapCensus, synthyrion_vmm::ReadHealth) {
        let mut c = SpaceHeapCensus::default();
        let mut health = synthyrion_vmm::ReadHealth::NONE;
        for root in self.spaces.roots.born_roots() {
            let Some(sp) = self.spaces.space(root) else { continue };
            health = health.merge(sp.health());
            c.spaces = c.spaces.saturating_add(1);
            c.table_pages = c.table_pages.saturating_add(sp.heap_table_pages());
            c.window_table_pages = c.window_table_pages.saturating_add(sp.window_table_frames());
            let birth = self.spaces.roots.birth_of(root);
            let unsupplied = sp.unsupplied_table_count();
            if birth == Some(SpaceBirth::Charged) {
                c.charged_spaces = c.charged_spaces.saturating_add(1);
                c.uncharged_in_charged = c.uncharged_in_charged.saturating_add(unsupplied);
            }
            if root != KERNEL_ASPACE_ROOT {
                c.uncharged_user_tables = c.uncharged_user_tables.saturating_add(unsupplied);
            }
        }
        c.table_bytes = c.table_pages.saturating_mul(core::mem::size_of::<synthyrion_vmm::PageTable>());
        (c, health)
    }

    /// **Attach the table window** (host emulation): from now on a tree born CHARGED keeps its page tables in it, two frames of its untyped per table. Refused on a kernel built over real memory (the arch layer
    /// attaches ITS window there, step 3b-3b); trees that already exist keep the store they were born with.
    pub fn attach_table_window_emulation(&mut self) -> Result<(), crate::tablemem::TableError> {
        if !self.spaces.mem_map.is_empty() {
            return Err(crate::tablemem::TableError::EmulationOnRealMemory);
        }
        self.spaces.table_window = true;
        Ok(())
    }

    /// **Attach the arch layer's table-window factory** (ruling TABLE-WINDOW-HANDLES-1): one window per arch, one handle per tree. Refused once a tree exists. On a kernel built over REAL memory it also makes the
    /// kernel REQUIRE a window, so a real-memory boot that forgot to attach refuses instead of quietly keeping tables on the heap.
    pub fn attach_table_window_factory(&mut self, f: crate::tablemem::TableWindowFactory) -> Result<(), crate::tablemem::TableError> {
        if self.spaces.roots.born_roots().any(|r| r != KERNEL_ASPACE_ROOT) {
            return Err(crate::tablemem::TableError::Exhausted);
        }
        self.spaces.win.factory = Some(f);
        self.spaces.make_window();
        self.spaces.table_window = true;
        if !self.spaces.mem_map.is_empty() && !crate::tablemem::BUG_NO_REQUIRE {
            self.spaces.table_window_required = true;
        }
        Ok(())
    }

    /// Test hook (fault_injection): what the window probe says about the pair `(root, sidecar)`, and what staging it as a fresh root then does (the two must agree).
    #[cfg(feature = "fault_injection")]
    pub fn probe_and_stage(&mut self, root: u64, sidecar: u64) -> (bool, bool) {
        self.spaces.probe_and_stage(root, sidecar)
    }


    /// F28d step 4: legacy maps refused on a real-memory kernel because the arena or the table window had no room (each one named by the refusal it returned, never a heap table).
    pub fn legacy_window_refusals(&self) -> u64 {
        self.spaces.win.legacy_refusals
    }
    /// Accesses the table window refused (a pair it does not cover).
    pub fn table_window_refusals(&self) -> u64 {
        self.spaces.win.refusals
    }

    /// Whether this kernel requires a table window.
    pub fn table_window_required(&self) -> bool {
        self.spaces.table_window_required
    }

    /// **This kernel requires a table window**: the creation of a charged table with none attached is refused (`NoTableWindow`), never quietly put on the heap. The arch layer sets it for a kernel over real memory.
    pub fn require_table_window(&mut self) {
        self.spaces.table_window_required = true;
    }

    /// TEST HOOK (feature `fault_injection`): attach the host table-window emulation to a kernel built over REAL regions, so the translating store (real addresses != model addresses) is exercised on the host.
    /// The shipped `attach_table_window_emulation` refuses a real-memory kernel; the arch layer attaches its own window there (3b-3b-3).
    #[cfg(feature = "fault_injection")]
    pub fn attach_table_window_emulation_over_real_regions(&mut self) {
        self.spaces.table_window = true;
    }

    /// TEST HOOK (feature `fault_injection`): the word the hardware table frame `table` (a model address) of the tree `root` holds at slot `i`, as the CPU would read it.
    #[cfg(feature = "fault_injection")]
    pub fn table_window_word(&self, root: u64, table: u64, i: usize) -> Option<u64> {
        self.spaces.space(root)?.hardware_word(table, i)
    }

    /// Whether a table window is attached.
    pub fn table_window_attached(&self) -> bool {
        self.spaces.table_window
    }

    /// F28d unit A (item 10): the frame of the ROOT TABLE of the tree for `root` (a model address), if the tree exists and has one. Every tree is born from a window handle that already holds this frame: a frame the
    /// root retyped and donated (a charged path), or one the kernel drew from the arena (the legacy path and the kernel's own space); the owner column of the frame table names the tree it belongs to.
    pub fn space_root_table(&self, root: u64) -> Option<u64> {
        self.spaces.roots.born_rf(root).map(|rf| rf & synthyrion_vmm::PHYS_MASK)
    }

    /// How the tree for `root` was born, if it exists.
    pub fn space_birth(&self, root: u64) -> Option<SpaceBirth> {
        if self.spaces.roots.has_born(root) {
            self.spaces.roots.birth_of(root)
        } else {
            None
        }
    }

    fn place_inner(&mut self, id: u64, aspace_root: u64) -> bool {
        match self.tasks.get_mut(&id) {
            Some(t) if t.core(&self.spaces.obj_ram).awaiting_placement => {
                t.update_core(&mut self.spaces.obj_ram, |p| p.aspace_root = aspace_root);
                t.update_core(&mut self.spaces.obj_ram, |p| p.awaiting_placement = false);
                // Placed into a box = entering that partition's competition: under a partition schedule it
                // joins at the BOX's virtual time, like a spawn there (KM6-D5), not at the one it was parked at.
                if !self.partition_schedule.is_empty() {
                    let (root, weight) = (t.core(&self.spaces.obj_ram).aspace_root, t.core(&self.spaces.obj_ram).weight);
                    let pass = stride_spawn_pass(self.join_vtime(root), weight);
                    if let Some(t) = self.tasks.get_mut(&id) {
                        t.update_core(&mut self.spaces.obj_ram, |p| p.pass = pass);
                    }
                }
                true
            }
            _ => false,
        }
    }

    /// Whether `id` is parked awaiting a sandbox placement — readable so the parking is *observable*,
    /// writable only through [`spawn_weighted_admitted`](Self::spawn_weighted_admitted) and
    /// [`place`](Self::place). A private flag nothing can read is the shape `SessionBox::scrubbed` was
    /// caught in; it makes the claim unmeasurable.
    pub fn awaiting_placement(&self, id: u64) -> bool {
        self.tasks.get(&id).is_some_and(|t| t.core(&self.spaces.obj_ram).awaiting_placement)
    }

    /// The address space `id`'s `MapMemory`/`Unmap` act in. `0` for a parked task (deliberately: it has
    /// none) and for an unconfined task that was never given one. `None` if the task is unknown.
    pub fn aspace_root(&self, id: u64) -> Option<u64> {
        self.tasks.get(&id).map(|t| t.core(&self.spaces.obj_ram).aspace_root)
    }

    /// TEST HOOK (feature `fault_injection`): flip bit `bit` of the stored word, in the table at `level` (4 = PML4 .. 1 = PT) on the walk of `vaddr`, of the address space rooted at `root`.
    #[cfg(feature = "fault_injection")]
    pub fn inject_space_fault(&mut self, root: u64, vaddr: u64, level: u8, bit: u32) -> bool {
        self.spaces.edit(root, |sp| sp.inject_walk(vaddr, level, bit)).unwrap_or(false)
    }

    /// The `(virt, len)` regions `id` currently has mapped, in map order. **The observable persistence.**
    /// HOST / TEST ACCESSOR: it builds a `Vec` (HEAP-UC 2a F3); no kernel path calls it (the kernel walks the task's region chain directly).
    ///
    /// **BYROOT-OBSERVERS-1:** the regions are records in the mapper's frames, not page-table entries: no table is read, so the health is [`synthyrion_vmm::ReadHealth::NONE`] (documented, not exempted).
    pub fn mappings(&self, id: u64) -> (Option<Vec<(u64, u64)>>, synthyrion_vmm::ReadHealth) {
        (self.regions_in_map_order(id), synthyrion_vmm::ReadHealth::NONE)
    }

    /// How many `VaultOp` calls `id` has completed. The audit counter that makes the syscall's effect
    /// distinguishable from the `Ok(0)` stub it replaced.
    pub fn vault_ops(&self, id: u64) -> Option<u64> {
        self.tasks.get(&id).map(|t| t.core(&self.spaces.obj_ram).vault_ops)
    }

    /// **THE CROSS-BOX QUERY — translate `virt` in the address space `id` runs under.**
    ///
    /// Returns `Some((physical, flags))` when a page is actually present in *that* tree, `None`
    /// otherwise. This is the accessor that makes "box A cannot reach box B's memory" a *measurement*
    /// rather than a claim: ask box A's task to translate an address box B mapped, and the answer is
    /// `None` because the walk happens in a different page-table tree.
    ///
    /// It is deliberately public for the same reason `awaiting_placement` and `SessionBox::is_scrubbed`
    /// are: a containment property no caller can observe is a property no test can measure, and this
    /// tree has repeatedly found that shape reporting green.
    ///
    /// **BYROOT-OBSERVERS-1:** the answer comes with the [`synthyrion_vmm::ReadHealth`] the walk observed (a bad or missing entry): a `&self` observer cannot write it into the tree's record, so the caller that holds
    /// `&mut` applies it ([`Kernel::apply_read_health`]) and a caller that only looks passes it up. A walk that reads no table (an unknown task, an absent tree) observes nothing: `ReadHealth::NONE`.
    pub fn translate(&self, id: u64, virt: u64) -> (Option<(u64, u64)>, synthyrion_vmm::ReadHealth) {
        let Some(root) = self.task_aspace_root(id) else { return (None, synthyrion_vmm::ReadHealth::NONE) };
        match self.spaces.space(root) {
            Some(sp) => (sp.translate(virt), sp.health()),
            None => (None, synthyrion_vmm::ReadHealth::NONE),
        }
    }

    /// The address-space root `id` runs under (the kernel's own tree for an unconfined task), if the task exists.
    fn task_aspace_root(&self, id: u64) -> Option<u64> {
        let t = self.tasks.get(&id)?;
        Some(if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root })
    }

    /// **Apply what a `&self` observer saw to the tree it read** (BYROOT-COUNTERS-1): the health `h` is added to the record of the tree `id` runs under (a bad entry found by a reader makes the tree suspect for the
    /// scrubber, exactly as if the entry-path read had found it). A task with no tree has nothing to apply it to.
    pub fn apply_read_health(&mut self, id: u64, h: synthyrion_vmm::ReadHealth) {
        // PLANT `plant_observer_health_dropped`: the caller drops the delta
        if cfg!(feature = "plant_observer_health_dropped") {
            return;
        }
        if let Some(root) = self.task_aspace_root(id) {
            let _ = self.spaces.edit(root, |sp| sp.apply_health(h));
        }
    }

    /// Whether the page at `virt` in `id`'s address space is writable, and whether it is executable —
    /// the paired queries that let a caller assert **W^X**. `MapMemory` installs data pages
    /// `WRITABLE | NO_EXECUTE`, so `is_executable` is false for every page this kernel maps.
    pub fn is_writable(&self, id: u64, virt: u64) -> (bool, synthyrion_vmm::ReadHealth) {
        let (t, h) = self.translate(id, virt);
        (t.map(|(_, f)| f & synthyrion_vmm::WRITABLE != 0).unwrap_or(false), h)
    }

    /// See [`Kernel::is_writable`]. False for an unmapped address and for every page `MapMemory`
    /// installs — no page this kernel maps is both writable and executable.
    pub fn is_executable(&self, id: u64, virt: u64) -> (bool, synthyrion_vmm::ReadHealth) {
        let (t, h) = self.translate(id, virt);
        (t.map(|(_, f)| f & synthyrion_vmm::NO_EXECUTE == 0).unwrap_or(false), h)
    }

    /// How many distinct address-space trees this kernel has materialised. Observable so a test can
    /// state that two boxes produced **two** trees and not one — the difference between real isolation
    /// and a single space everyone shares under different names.
    ///
    /// It is also the **denominator of the teardown proof**: [`dispose`](Self::dispose) must make this
    /// number *drop*, and a live box's tree must survive the same call. A count that only ever rises is
    /// how the retention below went unnoticed.
    pub fn address_space_count(&self) -> usize {
        self.spaces.roots.born_len()
    }

    /// The most address-space roots this kernel holds records for: `min(MAX_TASKS, frames) + 1`, at most `rootidx::ROOT_MAX_RECORDS` (ROOT-RECLAIM-1: a stated limit, like an ASID pool; every root's record
    /// owns at least one arena frame, so a kernel cannot hold more roots than it has frames).
    pub fn address_space_capacity(&self) -> usize {
        self.spaces.roots.cap()
    }

    /// The places of EACH of the four frame lists a disposal uses (DESTROY-HEAP-1 kind B, U-B3): [`framelist::frame_list_capacity`] of the arena, one place per distinct arena frame, reserved once.
    pub fn disposal_list_capacity(&self) -> usize {
        self.spaces.dispose.as_ref().map_or(0, |d| d.leaves.cap())
    }

    /// The frames held in the disposal lists right now (`None` when they are lent out): 0 between kernel calls. The lists are shared scratch of a disposal and of `share_attach` (F29-SYSCALL); this lets a
    /// test prove no call leaves state in them.
    #[doc(hidden)]
    pub fn disposal_lists_in_use(&self) -> Option<usize> {
        self.spaces.dispose.as_ref().map(|d| d.used())
    }

    /// TEST HOOK (host emulation only): replace the reserved disposal lists by lists of `cap` places, to prove a disposal whose tree does not fit them REFUSES by name (a counted fault) and never truncates silently.
    #[cfg(feature = "host-emu")]
    pub fn set_disposal_list_capacity(&mut self, cap: usize) {
        self.spaces.dispose = Some(alloc::boxed::Box::new(framelist::DisposeScratch::for_frames(cap)));
    }

    /// TEST HOOK (host emulation only): take the disposal lists away (`false` when they were already gone), to drive the refusal of a disposal that finds them taken. Give them back with
    /// [`Kernel::set_disposal_list_capacity`].
    #[cfg(feature = "host-emu")]
    pub fn take_disposal_lists(&mut self) -> bool {
        let had = self.spaces.dispose.is_some();
        core::mem::forget(self.spaces.dispose.take());
        had
    }

    /// The root records in use (born trees, plus any staged or declared root waiting for its tree: none at rest).
    pub fn address_space_records(&self) -> usize {
        self.spaces.roots.len()
    }

    /// **ORPHAN ROOTS** (ROOT-RECLAIM-1): the root records that do NOT own a frame of their own. A record is an orphan when it is not a born tree (a root declared or staged and never born: it would hold a slot
    /// and no frame) or when the frame of its tree's root table is not owned by that root in the frame table. 0 at rest on every path that creates a root.
    pub fn address_space_orphans(&self) -> usize {
        let unborn = self.spaces.roots.len().saturating_sub(self.spaces.roots.born_len());
        let mut bad = 0usize;
        for root in self.spaces.roots.born_roots() {
            let owned = self.spaces.roots.born_rf(root).is_some_and(|rf| self.spaces.frame_tab.table_owner_hint(rf & synthyrion_vmm::PHYS_MASK) == Some(root));
            if !owned {
                bad = bad.saturating_add(1);
            }
        }
        unborn.saturating_add(bad)
    }

    /// Whether this kernel currently holds a page-table tree for `root`. The per-root form of
    /// [`address_space_count`](Self::address_space_count), so a proof can name *which* tree went and
    /// which stayed rather than inferring it from a total — a total alone cannot distinguish
    /// "the dead box's tree was collected" from "some tree was collected".
    pub fn has_address_space(&self, root: u64) -> bool {
        self.spaces.roots.has_born(root)
    }

    /// **THE TEARDOWN (item 3, 2026-08-06). COLLECT THE DEAD BOX'S ADDRESS SPACE.**
    ///
    /// `synthyrion_sandbox::Sandboxer::close` tore down everything *that* crate owns, but this kernel holds
    /// its own page-table tree keyed by the box's root and nothing told it the box had died. Measured
    /// at pristine HEAD `35569c86`: after `close` returned `true`, `address_space_count()` stayed at
    /// **1** and the mapped page still translated to the same physical frame. See
    /// [`synthyrion_sandbox::Disposal`] for the probe transcript.
    ///
    /// # Retention, not confinement — stated precisely so it is neither overclaimed nor dismissed
    ///
    /// Nothing could **reach** the retained tree. A scrubbed box mints no `Placement`, so no further
    /// task could be bound to that root, and [`translate`](Self::translate) is reachable only through a
    /// task id whose `aspace_root` names the tree. So this is **not** a confinement hole and is not
    /// reported as one. It is residue: R-3 says the sandbox is **DISPOSABLE**, and a tree that outlives
    /// its box is both unbounded growth across a boot's worth of sessions and a live PTE pointing at a
    /// frame the allocator believes is still in use.
    ///
    /// # What the `&Disposal` parameter buys
    ///
    /// The same construction as [`place`](Self::place) and its `&Placement`, in the opposite direction.
    /// `Disposal` is minted **only** by a `SessionBox` that is already scrubbed, and `Placement` only by
    /// one that is not, so the two are mutually exclusive: **"collect the address space of a box that is
    /// still running" is not a check this function performs and could get wrong — it is a call that
    /// cannot be written.** A runtime `if box.is_alive()` here would be one more measurement that has to
    /// be kept able to fail.
    ///
    /// # What is collected, and what deliberately is not
    ///
    /// The tree keyed by the disposal's root is dropped, with every PTE in it. Tasks are NOT touched:
    /// a task's lifecycle belongs to `synthyrion_proc`/`synthyrion_task`, and reaching across to remove task rows
    /// from here would put two owners on one piece of state. A task left holding the dead root simply
    /// translates to nothing — its space is gone — which is the correct post-teardown state and is
    /// proven rather than asserted.
    ///
    /// # THE FRAMES COME BACK TOO (item 2, 2026-08-06) — this used to be the stated limitation
    ///
    /// Until this change `Spaces` held a bare bump source (`next_frame: u64`) that only ever rose, so
    /// collecting a tree reclaimed the *mappings* and leaked every physical frame. Measured at pristine
    /// HEAD `b0ba3dc1` by a probe that was run and then deleted:
    ///
    /// ```text
    /// PROBE b1 frame : Some(0x10000000)
    /// PROBE dispose  : true          <-- the tree went (item 3 works)
    /// PROBE trees    : 0
    /// PROBE b2 frame : Some(0x10001000)
    /// PROBE REUSED?  : false         <-- but the frame did NOT come back
    /// ```
    ///
    /// Frames now come from a real [`synthyrion_pmm::FrameAllocator`] and go back here. **The frames returned
    /// are read out of the page tables themselves** (`synthyrion_vmm::AddressSpace::leaf_frames`), not out of
    /// a list this kernel keeps alongside them: a second record of the same fact can disagree with the
    /// first, and a teardown driven from the wrong one would either double-free or leak while every
    /// count still agreed with itself.
    ///
    /// Only LEAF frames are returned. A tree's intermediate table frames come from that space's own
    /// private bump source inside `synthyrion_vmm`, never from this arena, so handing them to the frame
    /// allocator would free frames it never issued.
    ///
    /// Returns `true` if a tree was actually collected, `false` if this kernel held none for that root
    /// — a box that never hosted a mapping materialised no tree, and reporting `true` for a collection
    /// that did nothing would be the `Ok(0)` stub shape all over again. Idempotent: a second `dispose`
    /// with the same token returns `false` **and frees nothing a second time**, which is the property
    /// that keeps double-disposal from corrupting the allocator rather than merely being tidy.
    // synthyrion-mediation: argued -- the gate is the `&SealedCap` sandbox-controller parameter, verified against this kernel's own secret before anything is torn down (B0-2); the `Disposal` token form lives in `synthyrion_sandbox::KernelPlace`
    pub fn dispose_authorized(&mut self, auth: &synthyrion_capauth::SealedCap, aspace_root: u64) -> Result<bool, SysResult> {
        if !self.sandbox_authority(auth) {
            return Err(SysResult::Denied);
        }
        Ok(self.dispose_inner(aspace_root))
    }

    fn dispose_inner(&mut self, root: u64) -> bool {
        #[cfg(test)]
        crate::objects::DISPOSE_CALLS.with(|c| c.set(c.get() + 1));
        // DESTROY-HEAP-1 kind B (U-B3): the four lists of a disposal are the kernel's reserved FrameLists (`framelist.rs`), TAKEN here and put back HERE, once, whatever `dispose_with` returns: the body below is a
        // separate function, so no early return of it can skip the restore (there is exactly one restore, after the one call). The lists are held in a `ManuallyDrop` and put back by `forget(replace(..))`, so no
        // destructor can run on any path (census rule R2, as `Spaces::sized`'s `forget(replace(..))`). A disposal that finds the lists TAKEN (it cannot: the sidecars it kills own no table, so no disposal runs
        // inside another) is REFUSED before any state change: it counts a fault and does nothing.
        let mut taken = core::mem::ManuallyDrop::new(self.spaces.dispose.take());
        let Some(sc) = taken.as_mut() else {
            self.obj_fault();
            return false;
        };
        let done = self.dispose_with(root, sc);
        sc.clear(); // MAPANON-SCRATCH-1: the lists are EMPTY at put-back on every exit (a map call borrows one of them)
        #[cfg(not(feature = "plant_dispose_skips_list_restore"))]
        core::mem::forget(core::mem::replace(&mut self.spaces.dispose, core::mem::ManuallyDrop::into_inner(taken)));
        // PLANT `plant_dispose_skips_list_restore`: a disposal that returned `false` (an early exit) does not put the lists back: the next disposal finds none
        #[cfg(feature = "plant_dispose_skips_list_restore")]
        if done {
            core::mem::forget(core::mem::replace(&mut self.spaces.dispose, core::mem::ManuallyDrop::into_inner(taken)));
        }
        done
    }

    /// The disposal itself, over the lists `dispose_inner` lent it (every list is empty on entry and emptied again before it returns `true`).
    fn dispose_with(&mut self, root: u64, sc: &mut crate::framelist::DisposeScratch) -> bool {
        sc.clear();
        // The reap runs FIRST and unconditionally: a box can host tasks that never mapped anything, so
        // it has no tree to collect and its subjects still have to go. Tying the reap to the presence
        // of a tree would leave exactly those tasks behind — the ones with no mapping to make them
        // visible, which is the quietest way for this to be wrong.
        self.reap_tasks_of(root);
        // F21 U1: a disposed address space leaves its ASID pool (a root number the arena later hands to a NEW space must not inherit the old one's PCID).
        self.asid_space_disposed(root);
        // **PRUNE THE DEAD BOX'S OPEN SHARES** (shared mappings). An unconsumed share whose owner
        // root is this box can never validate again — its claim check walks a tree this call is
        // about to drop — and a share whose named peer was just reaped can never be attached (the
        // dispatcher requires the caller to exist). Both are junk that would otherwise accumulate
        // for the life of the boot; R-3's "disposable" covers the offers a box made, not only the
        // memory it held. Runs before the early return: a box that mapped nothing cannot have
        // published (publish demands an existing mapping), but a guard that depends on a state being
        // unreachable stops working the day it becomes reachable.
        let tasks = &self.tasks;
        self.shares.retain_by(&mut self.spaces.obj_ram, &sharetab::ShareKeep::DeadBox { root, tasks });
        // The dead tree's imported marks (KM6-D1) were in its tasks' region records, which went with the tasks.
        // The RETURN VALUE still means "a tree was collected", unchanged from item 3. It is not widened
        // to "something happened", because `D-3` pins `false` for a box that materialised no tree and
        // that distinction is the whole reason this returns a bool rather than nothing.
        // U-C: every mapping record of the dying space leaves its frame's chain (counters down) and the space's record frames go back to the arena, BEFORE the tree is dropped
        self.map_rec_drop_root(root);
        // the root's ONE record leaves the table: its declared birth, the frame of its tree's root table when the tree existed (a staged frame goes with it)
        // PLANT `plant_dispose_keeps_rootrec`: the record STAYS (the tree is still "born"): a disposed root keeps its slot and answers has_address_space
        #[cfg(feature = "plant_dispose_keeps_rootrec")]
        let (birth, tree) = (self.spaces.roots.birth_of(root), self.spaces.roots.born_rf(root));
        #[cfg(not(feature = "plant_dispose_keeps_rootrec"))]
        let (birth, tree) = self.spaces.roots.remove(root);
        let Some(rf) = tree else {
            self.spaces.return_pool(root); // a box with no tree can still hold a donated pool
            return false;
        };
        // the tree is attached for its teardown only: the window is lent to the view for these few statements (the frame table, the pools and the release path below are other fields)
        let mut space = crate::space::Space::attach(rf, crate::spaceview::KView::new(&mut self.spaces.win.window, &mut self.spaces.frame_tab));
        self.spaces.table_emu_frames = self.spaces.table_emu_frames.saturating_sub(space.window_table_frames());
        // BYROOT-1: a table's membership lives in its own sidecar link record, and `drain_table_frames` blanks every record: the leaves are read out of the page tables FIRST, while the tables still verify as this tree's.
        let leaves_ok = space.leaf_frames_into(&mut sc.leaves.sink());
        // every frame this tree provided to the shared window (its tables, its waiting supply, its record frames): read BEFORE the chains are blanked, released from the window below
        let tables_ok = space.table_frames_into(&mut sc.tables.sink());
        // LLC-2: the dead tree's page-table frames (drawn from the domain's pool) go back to that pool first, so `return_pool` below releases them with the rest.
        let drained_pairs = space.drain_table_frames_with_pairs_into(&mut sc.drained.sink());
        let pair_count = drained_pairs.unwrap_or(0);
        // the tree's record is blanked in its root table's sidecar: the frame goes back to the arena, and a stale record must never be read as a tree by the next owner of the frame
        let _ = space.erase_record();
        drop(space);
        // a list that did not fit REFUSED by name (the walks only read, and the drain unlinks nothing when it refuses): counted as a kernel fault, never a silent truncation. UNREACHABLE BY INVARIANT I1-I3
        // (`framelist.rs`): every entry of a list is a distinct frame of this space, and every one is a RAM arena frame (a device frame cannot be a leaf of a task's tree: `map_frame_inner`), the arena has at most
        // `frames <= MEM_MAX_FRAMES` frames, and the lists hold `frames` places (sides: one more). The fault is a defence-in-depth backstop; `tests/framelist_cap.rs` builds the largest tree the arena allows and
        // shows a disposal with zero faults, and forces the backstop with a tiny list.
        if !(leaves_ok && tables_ok && drained_pairs.is_some()) {
            self.obj_fault();
        }
        // RECLAIM-SIDECAR-1: the sidecar of each table frame is read BEFORE `unprovide` clears the column. A sidecar carved for a charged table frame (`carve_sidecar`) is a capability-less frame object of the same
        // untyped: no capability deletion reaches it, so it must die with the tree it served, or the untyped's watermark stays pinned by a child nobody can name (the untyped never returns to its full size).
        // The frames the table list holds are looked up by binary search (it is ascending), so a frame that is both a table and a supplied frame, or the root table itself, lists its sidecar ONCE: the list needs one place per
        // distinct sidecar. (Killing a sidecar twice was a no-op.)
        #[cfg(not(feature = "plant_sidecar_outlives_tree"))]
        {
            let root_frame = rf & synthyrion_vmm::PHYS_MASK;
            // DESTROY-HEAP-1 kind B (cnode unit): every walk of a teardown list is a counted `for i in 0..DISPOSE_LIST_MAX` that stops at the list's own length (`get(i)` is None past it); no slice iterator
            for i in 0..DISPOSE_LIST_MAX {
                let Some(&f) = sc.tables.as_slice().get(i) else { break };
                let s = self.spaces.frame_tab.side_of(f);
                if s != 0 && !sc.sides.push(s) {
                    self.obj_fault();
                }
            }
            for i in 0..DISPOSE_LIST_MAX {
                let Some(&f) = sc.drained.as_slice().get(i) else { break };
                if crate::framelist::sorted_contains(sc.tables.as_slice(), f) {
                    continue;
                }
                let s = self.spaces.frame_tab.side_of(f);
                if s != 0 && !sc.sides.push(s) {
                    self.obj_fault();
                }
            }
            if !crate::framelist::sorted_contains(sc.tables.as_slice(), root_frame) {
                let s = self.spaces.frame_tab.side_of(root_frame);
                if s != 0 && !sc.sides.push(s) {
                    self.obj_fault();
                }
            }
        }
        for i in 0..DISPOSE_LIST_MAX {
            let Some(&f) = sc.tables.as_slice().get(i) else { break };
            synthyrion_vmm::TableMem::unprovide(&mut crate::spaceview::KView::new(&mut self.spaces.win.window, &mut self.spaces.frame_tab), f);
        }
        for i in 0..DISPOSE_LIST_MAX {
            let Some(&f) = sc.drained.as_slice().get(i) else { break };
            synthyrion_vmm::TableMem::unprovide(&mut crate::spaceview::KView::new(&mut self.spaces.win.window, &mut self.spaces.frame_tab), f);
        }
        // R13 (SIDECAR-A-SPLIT-1): each sidecar kill reclaims at most one leaf tombstone; the whole dead tail under the last sidecar parent is reclaimed ONCE after the loop (the tail of any other parent is left for its next reclaim)
        let mut last_parent: Option<u64> = None;
        #[cfg(not(feature = "plant_sidecar_outlives_tree"))]
        for i in 0..DISPOSE_SIDES_MAX {
            let Some(&s) = sc.sides.as_slice().get(i) else { break };
            // an arena-drawn sidecar (the legacy path) is no object: nothing to destroy. ONE index into the frame table (`sidecar_object`), never a scan of the object table.
            if let Some(o) = self.sidecar_object(s) {
                last_parent = self.object_parent(o);
                // R11: the sidecar kill that cannot dispose a tree (KILL-SIDECAR-SPLIT-1); a sidecar that owns a table is a counted fault and the disposal does NOT complete (its memory is not reissued)
                if !self.kill_sidecar_object(o) {
                    return false;
                }
            }
            self.spaces.frame_tab.clear_obj(s);
        }
        if let Some(p) = last_parent {
            self.reclaim_dead_tail(p);
        }
        // ONE list and a count: the tables' frames first, the creator's pair frames last (read as two slices of it: nothing is allocated here)
        let drained = sc.drained.as_slice();
        let split = drained.len().saturating_sub(pair_count);
        let table_frames = drained.get(..split).unwrap_or(&[]);
        let pair_frames = drained.get(split..).unwrap_or(&[]);
        // F28d M3: those frames, and the root table, are no longer this tree's: the owner column forgets them
        for i in 0..DISPOSE_LIST_MAX {
            let Some(&f) = table_frames.get(i) else { break };
            self.spaces.frame_tab.clear_table_owner(f);
        }
        self.spaces.frame_tab.clear_table_owner(root);
        // PLANT (`plant_colour_pt_leak`): the table frames are forgotten, so they stay reserved for the life of the boot.
        if !table_frames.is_empty() && !cfg!(feature = "plant_colour_pt_leak") {
            // HEAP-UC unit 1: pushed in order onto the domain's pool stack; a refusal needs a frame that is not an arena frame or is already on a list, and a supplied table frame is neither
            for i in 0..DISPOSE_LIST_MAX {
                let Some(&f) = table_frames.get(i) else { break };
                self.spaces.pool_push_or_return(root, f);
            }
        }
        // F28d step 4: the arena frames of a LEGACY tree on a real-memory kernel (its root table frame and every sidecar) go back to the arena with the tree, through the same pool the table frames take
        // BYROOT-1: the pair frames its creator allocated (the root table frame and every recorded sidecar) come out of the tables' own link records, not a kernel list; a CHARGED tree's sidecars are frame objects
        // of its untyped, freed with their objects, so only a tree the kernel built itself returns them here
        if birth != Some(crate::space::SpaceBirth::Charged) {
            for i in 0..DISPOSE_LIST_MAX {
                let Some(&f) = pair_frames.get(i) else { break };
                self.spaces.frame_tab.clear_table_owner(f);
                self.spaces.pool_push_or_return(root, f);
            }
        }
        // **RELEASED, NOT FREED** (shared mappings). `leaf_frames` is deduplicated within this tree,
        // and attach never aliases a frame within one tree (same-root attach is refused), so exactly
        // one release per PTE this teardown destroys. A frame an attached peer still maps survives
        // with its contents — the survivor half of the sharing proofs — and is freed only when the
        // peer lets go.
        for i in 0..DISPOSE_LIST_MAX {
            let Some(&phys) = sc.leaves.as_slice().get(i) else { break };
            // Through the FILE-AWARE release: a dead box's dirty file page is written back to the
            // volume at its final release, exactly as an `Unmap` would have — a box dying must not
            // be the one teardown path on which a file quietly loses its last writes.
            self.release_frame_kernel(phys);
        }
        // TIME-PROT-1 (u2c): the dead domain's colour pool goes back to the shared allocator AFTER its mappings were released (released pooled frames land in the pool first).
        self.spaces.return_pool(root);
        sc.clear();
        true
    }



    /// **THE AUTHORISED REAL-TIME SPAWN (B0).** [`spawn_authorized`](Self::spawn_authorized) with a real-time period and deadline. Two distinct
    /// admissions are in play, as M-3 named: `synthyrion_sched_rt::admit_for_execution` proves the RT set is *schedulable* (a timing question, still the
    /// caller's job) and the spawn authority says the artifact may *run at all* (a security question).
    // synthyrion-mediation: argued -- the gate is the `&SealedCap` spawn-authority parameter, checked by `spawn_authorized` which this calls first (B0)
    pub fn spawn_authorized_rt(&mut self, auth: &synthyrion_capauth::SealedCap, requires_sandbox: bool, period: u64, deadline: u64) -> Result<u64, SysResult> {
        let id = self.spawn_authorized(auth, requires_sandbox, 1)?;
        if let Some(t) = self.tasks.get_mut(&id) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.rt = Some(RtParams { period, deadline }));
        }
        Ok(id)
    }

    /// Spawn a task with the default weight (1); returns its id. Each task owns an endpoint with the same id.
    ///
    /// **Unadmitted.** See [`spawn_admitted`](Self::spawn_admitted) for the gated entry point.
    #[deprecated(
        since = "0.0.1",
        note = "M-3 (Phase 10 §9): the admission gate was opt-in. Use `spawn_authorized` (or `synthyrion_appreg::KernelAdmit::spawn_admitted`). \
                Retained for first-party boot tasks (idle, per-CPU workers) that have no artifact to admit; \
                those call sites carry an explicit #[allow(deprecated)] naming the reason."
    )]
    // synthyrion-mediation: argued -- superseded by spawn_admitted(&Admitted, weight), which is the sanctioned entry point and which CALLS this primitive; the primitive cannot itself take the token without making the gated form recursive, and it is #[deprecated] so every remaining caller is warned at compile time
    pub fn spawn(&mut self) -> u64 {
        #[allow(deprecated)] // `spawn` is itself the deprecated surface; delegating is not a new use.
        self.spawn_weighted(1)
    }

    /// Spawn a task with a proportional-share `weight` (clamped ≥1). Higher weight = more CPU under
    /// [`Kernel::schedule_weighted`]. This is where a Governor allocation becomes a scheduling share.
    ///
    /// **Unadmitted.** See [`spawn_weighted_admitted`](Self::spawn_weighted_admitted).
    #[deprecated(
        since = "0.0.1",
        note = "M-3 (Phase 10 §9): the admission gate was opt-in. Use `spawn_authorized`. \
                Retained for first-party boot tasks that have no artifact to admit."
    )]
    // synthyrion-mediation: argued -- superseded by spawn_weighted_admitted(&Admitted, weight), which is the sanctioned entry point and which CALLS this primitive; gating the primitive too would make the gated form recursive, and #[deprecated] warns every remaining caller at compile time
    pub fn spawn_weighted(&mut self, weight: u64) -> u64 {
        // B16: once the root task exists, the kernel admits nobody on its own: every later task comes through `spawn_authorized` under the spawn authority the root task holds.
        // 0 is never a task id (they count up from 1), so a refused spawn cannot be mistaken for a task.
        #[cfg(not(feature = "plant_boot_spawnopen"))]
        if self.boot_info().is_some() {
            return NO_TASK;
        }
        // SCHED-DOMAIN-1: the legacy path puts the task in the kernel partition.
        if self.would_split_domains(KERNEL_ASPACE_ROOT) {
            return NO_TASK;
        }
        // Once object creation is SEALED (B1) a kernel object exists only if it was retyped out of an untyped region: this ungated heap path creates
        // nothing and answers 0, which is never a task id.
        if self.creation_sealed() {
            return NO_TASK;
        }
        if self.task_table_full() {
            return NO_TASK;
        }
        match self.spawn_boot_task(weight) {
            Some(id) => id,
            None => NO_TASK,
        }
    }

    /// **The task table's capacity gate** ([`MAX_TASKS`]): true, and counted, when no row may be made. Every path that makes a task row asks this first.
    pub(crate) fn task_table_full(&mut self) -> bool {
        // the table's own capacity is `min(MAX_TASKS, arena frames / task_frames())` (TASKSIDE-INDEX-1 unit B), so it is the one bound to compare with
        if self.tasks.is_full() {
            self.lim.refused(Limit::Tasks);
            true
        } else {
            false
        }
    }

    /// How many times table `l` has refused a row for lack of capacity.
    pub fn limit_refusals(&self, l: Limit) -> u64 {
        self.lim.count(l)
    }

    /// **HEAPROW-INBOX-1c: a task made before the hand-off is born in a SLOT of the boot-task reserve** (`task_frames()` frames, taken from the arena when the kernel was built). Slot `n` is the `n`-th such task of
    /// the kernel's life (`heap_rows`, the counter TASK-HEAP-ROW-BOUND-1 made). `None` when the reserve is spent (`Limit::Tasks` counts it) or the memory refused a word of the row; nothing was made then.
    /// PLANT (`plant_boot_task_heap_born`): the task is a heap row again, which `tests/boot_task_in_frame.rs` convicts.
    ///
    /// **The frame path is the `boot_reserve` feature's** (an image that has not converted yet does not link it: the legacy firmware disk-slot image has 4,096 B of room and the frame row code is 7.5 KB;
    /// converting it is its own decision, see HEAPROW-INBOX-1c). Without the feature every boot task is the legacy heap row, as before this unit.
    pub(crate) fn spawn_boot_task(&mut self, weight: u64) -> Option<u64> {
        // PLANT (`plant_boot_task_heap_born`): the task is a heap row again (a row with no queue); the image and the guard tests convict it.
        #[cfg(feature = "plant_boot_task_heap_born")]
        {
            self.b.heap_rows = self.b.heap_rows.saturating_add(1);
            return Some(self.spawn_task_inner(weight));
        }
        #[cfg(not(feature = "plant_boot_task_heap_born"))]
        {
            let slot = self.b.heap_rows as usize;
            let Some(pa) = self.spaces.boot_task_pa(slot) else {
                // HEAPROW-INBOX unit 6: there is NO heap boot row any more: a spent (or absent) reserve refuses the spawn, counted as `Limit::Tasks`
                self.lim.refused(Limit::Tasks);
                return None;
            };
            let id = self.spawn_task_in_frame(weight, pa)?;
            self.b.heap_rows = self.b.heap_rows.saturating_add(1);
            Some(id)
        }
    }

    /// The tasks the boot-task reserve holds (how many tasks may be made before the hand-off).
    pub fn boot_task_capacity(&self) -> usize {
        self.spaces.boot_task_capacity()
    }

    /// The one place a task row is made on behalf of `spawn_weighted` (the legacy heap path, closed by `seal_object_creation`) and `retype` (a task
    /// charged to an untyped region). The gates are in its callers.
    /// PLANT / TEST ONLY (HEAPROW-INBOX unit 6: there is no heap row any more): a row with NO frame, made the way the old heap spawn made one, so that a guard can convict "a task that was not born in frames".
    /// It has no queue and no scalar (`Task::unbound`); `task_rows_by_home().0` counts it.
    #[cfg(any(feature = "plant_boot_task_heap_born", feature = "plant_task_retype_heap_row"))]
    pub(crate) fn spawn_task_inner(&mut self, _weight: u64) -> u64 {
        self.insert_task(Task::unbound()).unwrap_or(NO_TASK)
    }

    /// **CAP-REUSE-1 (A): reserve a NEW task's `Task`-kind epoch slot at birth** (ONE slot per task: the table's existing `MAX_TASKS` bound for task ids, no growth: a second kind would cost 4096 slots = 64 KiB of
    /// node budget, measured). A stale `Task` capability of an earlier life of the same id then reads `Revoked` from the first instant; a stale `Endpoint` capability over the id is caught by the (B-lite) net in
    /// `cap_verify`, which finds the live task row. `false` (counted `Limit::EpochSlots`) when the table or its floor cannot give them. PLANT (`plant_task_birth_no_reserve`): nothing is reserved at birth (the slots wait for
    /// the first mint, the window CAP-REUSE-1 closes).
    #[inline(never)]
    fn task_birth(&mut self, id: u64) -> bool {
        if cfg!(feature = "plant_task_birth_no_reserve") {
            return true;
        }
        let ok = self.cap_authority.reserve_object(ObjKind::Task, id);
        if !ok {
            self.lim.refused(Limit::EpochSlots);
        }
        ok
    }

    /// **CAP-REUSE-1 (B-lite): the one place a capability's authority is verified.** Valid verifies. `Dead` (no slot, an epoch below the floor: the object it named has died) verifies ONLY when no live object
    /// exists at that (kind, id): the dispatch then finds nothing and answers `Invalid`, as for any deleted object. If an object DOES exist there, the capability is stale (an earlier life of the id) and is
    /// refused, whatever a creation path did or did not reserve. PLANT (`plant_verify_dead_without_liveness`): `Dead` verifies whatever exists (the rule before CAP-REUSE-1).
    #[inline(never)] // one copy of the check in the image, not one per call site (firmware .bss/text headroom)
    pub(crate) fn cap_verify(&self, cap: &synthyrion_capauth::SealedCap) -> bool {
        match self.cap_authority.status(cap) {
            epochs::CapStatus::Valid => true,
            epochs::CapStatus::Dead => cfg!(feature = "plant_verify_dead_without_liveness") || !self.cap_object_live(cap.kind(), cap.object()),
            _ => false,
        }
    }

    /// Whether a live object exists NOW at a (kind, id) that has a WINDOW: a `Task` or `Endpoint` capability over a plain task id (the `Endpoint` slot is only reserved at the first mint over it, so the net is its
    /// only protection after the id is reused). Every other id answers `false`: a kernel MEMORY object and a NOTIFICATION reserve their epoch slot INSIDE the creating call, before it returns (pinned by the census
    /// `every_memory_and_notification_creation_path_reserves_its_slot_in_the_creating_call` in `capreuse.rs`), so a stale capability of theirs reads `Revoked`, never `Dead`; a tagged reply, signal or badged id, a
    /// scheduling context, a vcpu and a fixed special object are minted over in the call that makes them and named by monotone counters.
    #[inline(never)]
    fn cap_object_live(&self, kind: ObjKind, id: u64) -> bool {
        matches!(kind, ObjKind::Task | ObjKind::Endpoint) && self.tasks.contains_key(&id)
    }

    /// The raw task insert: the body every spawn path shares (the legacy heap rows and the frame rows of `retype`). Private; the gates are in its callers.
    /// `None`: the table is full (`Limit::Tasks` counted); NO id is consumed and nothing is queued. Every caller has asked `task_table_full` or checked the count first, so this is the last line of defence.
    fn insert_task(&mut self, row: Task) -> Option<u64> {
        let id = self.next_id;
        // CAP-REUSE-1 (A): the task's revocation-epoch slots are reserved AT BIRTH, before the row exists. A table that cannot give them REFUSES the task (counted `Limit::EpochSlots`, no id consumed, nothing queued):
        // a task that could not be revoked is never made.
        if !self.task_birth(id) {
            return None;
        }
        // PLANT (`plant_task_cap_unchecked`): the refusal is ignored: a row past the capacity gets an id and a queue entry but no row
        #[cfg(not(feature = "plant_task_cap_unchecked"))]
        if !self.tasks.insert(id, row) {
            self.lim.refused(Limit::Tasks);
            return None;
        }
        #[cfg(feature = "plant_task_cap_unchecked")]
        let _ = self.tasks.insert(id, row);
        self.next_id = self.next_id.saturating_add(1); // KERNEL-MATH-6: saturating -- same value for every count a machine can reach, total instead of a panic at u64::MAX
        self.run_queue_enqueue(id);
        Some(id)
    }

    /// **A task row whose core, scalar and call pieces live in its object's frame** (HEAP-1 unit 1b-2): the retype path. `pa` is the physical address of the object's first frame. `None`: the
    /// memory refused a word of the three pieces, nothing was made (no id consumed, nothing queued).
    pub(crate) fn spawn_task_in_frame(&mut self, weight: u64, pa: u64) -> Option<u64> {
        let w = weight.clamp(1, MAX_WEIGHT);
        let core = tasktable::fresh_core(w, stride_spawn_pass(self.join_vtime(KERNEL_ASPACE_ROOT), w));
        let mut row = Task::unbound();
        // TASKSIDE-INDEX-1 unit B: a full table refuses BEFORE the frame is written (counted `Limit::Tasks`, nothing made, no id consumed)
        #[cfg(not(feature = "plant_task_cap_unchecked"))]
        if self.task_table_full() {
            return None;
        }
        // HEAPROW-INBOX unit 6: the row is bound straight to its frame; there is no heap row to build first and drop afterwards
        if !row.bind_new(&mut self.spaces.obj_ram, pa, &core) {
            return None;
        }
        self.insert_task(row)
    }

    /// Spawn a hard-real-time task with a `period` and absolute `deadline`. It enters the top scheduling tier:
    /// [`Kernel::schedule_2tier`] dispatches runnable RT tasks by earliest deadline BEFORE any best-effort
    /// task runs. Admission (proving the RT set is schedulable) is the caller's job — see the connection test
    /// wiring `synthyrion_sched_rt::edf_schedulable` to this.
    ///
    /// **Unadmitted.** See [`spawn_rt_admitted`](Self::spawn_rt_admitted) — schedulability admission is
    /// not security admission; this function only ever had the former.
    #[deprecated(
        since = "0.0.1",
        note = "M-3 (Phase 10 §9): the admission gate was opt-in, and this path's 'admission' was \
                schedulability, not security. Use `spawn_authorized_rt`."
    )]
    // synthyrion-mediation: argued -- superseded by spawn_rt_admitted(&Admitted, period, deadline), which is the sanctioned entry point and which CALLS this primitive; gating the primitive too would make the gated form recursive, and #[deprecated] warns every remaining caller at compile time
    pub fn spawn_rt(&mut self, period: u64, deadline: u64) -> u64 {
        #[allow(deprecated)] // deprecated surface delegating to the deprecated primitive.
        let id = self.spawn_weighted(1);
        if let Some(t) = self.tasks.get_mut(&id) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.rt = Some(RtParams { period, deadline }));
        }
        id
    }

    /// Promote an existing best-effort task into the real-time tier (or retune its RT parameters).
    pub fn admit_rt(&mut self, id: u64, period: u64, deadline: u64) {
        // the plant: a function that is NOT a disclosed exception goes 6 KiB over the 4 KiB budget
        #[cfg(feature = "plant_frame_unlisted")]
        let _pad = FramePad::<6144>::new(id as u8);
        if let Some(t) = self.tasks.get_mut(&id) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.rt = Some(RtParams { period, deadline }));
        }
    }

    /// Advance an RT task's absolute deadline to its next job release (deadline += period). A tick loop calls
    /// this when a job completes so EDF ordering tracks the live release, not a stale deadline.
    pub fn release_next_job(&mut self, id: u64) {
        if let Some(t) = self.tasks.get_mut(&id) {
            t.update_core(&mut self.spaces.obj_ram, |p| {
                if let Some(rt) = p.rt.as_mut() {
                    rt.deadline = rt.deadline.saturating_add(rt.period);
                }
            });
        }
    }

    /// Retune a task's proportional CPU share at runtime (the Governor calls this each re-plan).
    ///
    /// The legacy form has no error channel, so it CLAMPS to `1..=`[`MAX_WEIGHT`]; [`Kernel::set_weight_checked`] REJECTS a weight above the maximum.
    pub fn set_weight(&mut self, id: u64, weight: u64) {
        if let Some(t) = self.tasks.get_mut(&id) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.weight = weight.clamp(1, MAX_WEIGHT));
        }
    }

    /// **Retune a task's share, rejecting an invalid weight.** `Err(AboveMaximum)` for a weight past [`MAX_WEIGHT`] (nothing changes), `Err(UnknownTask)`
    /// for no such task; a weight of 0 is floored at 1 exactly as for [`Kernel::set_weight`].
    pub fn set_weight_checked(&mut self, id: u64, weight: u64) -> Result<(), WeightError> {
        if weight > MAX_WEIGHT {
            return Err(WeightError::AboveMaximum);
        }
        match self.tasks.get_mut(&id) {
            Some(t) => {
                t.update_core(&mut self.spaces.obj_ram, |p| p.weight = weight.max(1));
                Ok(())
            }
            None => Err(WeightError::UnknownTask),
        }
    }

    /// Mark a task blocked (not runnable) — waiting on I/O, a lock, or a message. The scheduler skips it.
    pub fn set_blocked(&mut self, id: u64) {
        if let Some(t) = self.tasks.get_mut(&id) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.runnable = false);
        }
    }

    /// Mark a task runnable again (woken).
    pub fn set_runnable(&mut self, id: u64) {
        // A task blocked for a reply, or suspended by a fault, is woken ONLY by the reply / restart that ends that state.
        if self.tasks.get(&id).is_some_and(|t| t.is_held(&self.spaces.obj_ram)) {
            return;
        }
        let vtime = self.sched_partition_of(id).map(|p| self.join_vtime(p)).unwrap_or(self.vtime);
        if let Some(t) = self.tasks.get_mut(&id) {
            if !t.core(&self.spaces.obj_ram).runnable {
                t.update_core(&mut self.spaces.obj_ram, |p| p.pass = stride_join(p.pass, vtime));
            }
            t.update_core(&mut self.spaces.obj_ram, |p| p.runnable = true);
        }
    }

    /// Mint an **unauthenticated** endpoint capability for `target`. A public constructor over a public
    /// constructor: `Cap::new` is a `const fn`, so this grants nothing a caller could not write itself.
    ///
    /// Kept for the existing `Request`/[`Kernel::syscall`] path (nothing is deleted), but see
    /// [`Kernel::sealed_endpoint_cap`] — that one is a real grant, and [`Kernel::syscall_sealed`] is the
    /// dispatcher that will not honour anything else.
    pub fn endpoint_cap(target: u64, rights: Rights) -> Cap {
        Cap::new(ObjKind::Endpoint, target, rights)
    }

    /// **Mint** an endpoint capability under this kernel's authority. Only the kernel can produce one; a
    /// task cannot construct an equivalent, because `SealedCap` has no public constructor and the
    /// kernel's secret is private. This is the minting side of [`Kernel::syscall_sealed`].
    ///
    /// A generic mint (the object id is the caller's): for a reserved id (`reserved::is_reserved_authority`) it confers no rights, so it cannot be used to obtain an authority.
    pub fn sealed_endpoint_cap(&self, target: u64, rights: Rights) -> synthyrion_capauth::SealedCap {
        let rights = if reserved::is_reserved_authority(target) { Rights::from_bits_truncate(0) } else { rights };
        self.cap_authority.mint(ObjKind::Endpoint, target, rights)
    }

    /// **Mint** a task capability (used by `Yield` / `Exit`, which require `Rights::EMPTY`).
    ///
    /// A generic mint (the object id is the caller's): asked for the object of the schedule, spawn, sandbox-controller or map-exec authority it would have produced that
    /// authority; for a reserved id (`reserved::is_reserved_authority`) it now confers no rights.
    pub fn sealed_task_cap(&self, task: u64, rights: Rights) -> synthyrion_capauth::SealedCap {
        let rights = if reserved::is_reserved_authority(task) { Rights::from_bits_truncate(0) } else { rights };
        self.cap_authority.mint(ObjKind::Task, task, rights)
    }

    /// Withdraw every capability outstanding over one endpoint or task id. Returns the new epoch.
    ///
    /// The kernel could not do this at all before: a task handed a `Cap` kept it for the life of the
    /// system, and since `Cap` is `Copy` there was nothing to take back. Revocation works against copies
    /// because a revoked cap stops *verifying* rather than ceasing to exist.
    pub fn revoke_object_caps(&mut self, object: u64) -> u32 {
        // Every badged capability of this task goes with it (B10): a badge is a copy of the right to reach the task.
        if self.revoke_badged_object(object) {
            return self.cap_authority.object_epoch(object);
        }
        let _ = self.revoke_badged_of(object);
        self.cap_authority.revoke_object(object)
    }

    /// Revocation-epoch slots in use (one per object a capability has been minted over and that is still alive).
    pub fn epoch_slots(&self) -> usize {
        self.cap_authority.epoch_slots()
    }

    /// The epoch of every object with no slot, and the lowest a newly reserved id starts at: raised at each object death, never lowered, never wrapped (`epochs.rs`).
    pub fn epoch_floor(&self) -> u32 {
        self.cap_authority.epoch_floor()
    }

    /// Mints refused because the epoch table was full or its floor exhausted: the refused capability can never verify.
    pub fn epoch_refused_mints(&self) -> u64 {
        self.cap_authority.refused_mints()
    }

    /// Withdraw every capability this kernel has ever minted. Returns the new generation.
    pub fn revoke_all_caps(&mut self) -> u32 {
        self.cap_authority.revoke_all()
    }

    /// **THE AUTHENTICATED DISPATCHER.** Same semantics as [`Kernel::syscall`], but the presented
    /// capability must VERIFY under this kernel's authority before any of its fields are trusted.
    ///
    /// This is the entry point that makes the ABI's capability model real. [`Kernel::syscall`] gates on
    /// `synthyrion_abi::authorize`, which is a rights-containment predicate over a caller-constructible `Cap` —
    /// a task could write `Cap::new(Endpoint, victim, WRITE)` and `Send` to any endpoint in the system.
    /// Here a forged, foreign, edited or **revoked** capability is refused by
    /// [`synthyrion_abi::authorize_sealed`] before the dispatch arm is reached.
    pub fn syscall_sealed(&mut self, caller: u64, req: synthyrion_abi::SealedRequest) -> SysResult {
        // 1) AUTHORITY GATE — authenticity first, then rights containment.
        if synthyrion_abi::authorize_sealed(&LiveVerifier(self), &req) != SysResult::Ok(0) {
            return SysResult::Denied;
        }
        // 2) the same confused-deputy and dispatch logic as `syscall`, driven off the verified cap.
        self.dispatch(caller, req.call, req.cap.object(), req.args)
    }

    /// Dispatch one syscall on behalf of `caller`. Authority is checked FIRST, always.
    ///
    /// **The check here is [`synthyrion_abi::authorize`], which is rights containment over an unauthenticated
    /// `Cap`** — see that function's docs and this crate's. Retained so nothing breaks; use
    /// [`Kernel::syscall_sealed`] where the caller may be hostile.
    ///
    /// **DEPRECATED (§25.76).** This dispatcher gates on the forgeable `authorize`, so it does not bind a
    /// hostile caller — a task can mint its own `Cap` and pass this gate. `syscall_sealed` is the
    /// authenticated dispatcher and the only one that grants authority. The attribute makes every
    /// remaining call a reviewed `#[allow(deprecated)]` (the confinement/IPC demonstrations legitimately
    /// use the unsealed shape); no new caller should reach for it.
    #[deprecated(
        since = "0.0.1",
        note = "gates on the forgeable synthyrion_abi::authorize — cannot bind a hostile caller. \
                Use Kernel::syscall_sealed for any authority decision."
    )]
    pub fn syscall(&mut self, caller: u64, req: Request) -> SysResult {
        // 1) authority gate — rights containment only; superseded by `syscall_sealed`.
        #[allow(deprecated)] // this deprecated dispatcher IS the unsealed path; calling the predicate is not a new use.
        let contained = authorize(&req) == SysResult::Ok(0);
        if !contained {
            return SysResult::Denied;
        }
        self.dispatch(caller, req.call, req.cap.object(), req.args)
    }

    /// The dispatch arms, shared by [`Kernel::syscall`] and [`Kernel::syscall_sealed`].
    ///
    /// Factored out deliberately: two copies of the confused-deputy checks would be two things to keep in
    /// step, and the one that drifted would be the one nobody was reading. `object` is the id the
    /// authorising capability named — already gate-checked by whichever caller got here.
    fn dispatch(&mut self, caller: u64, call: Syscall, object: u64, args: [u64; 4]) -> SysResult {
        // SELFHEAL-STEP-PLAN-1 (2): a task of a poisoned space (its retirement pending) makes no call
        if self.task_in_poisoned_space(caller) {
            return SysResult::Denied;
        }
        // the cap must actually name the object the operation targets (no confused-deputy).
        // LEGACY-SYSCALL-DEPTH-1: every arm is its own `#[inline(never)]` function, so this frame holds only the match and the live arm's own frame sits below it. Inlined, the Unmap/Map/Retire arms made THIS frame
        // 2,872 B (a Send paid for the Unmap loop's locals); each arm below is the old arm body, unchanged (stack_chain.py measured the frame before and after).
        match call {
            Syscall::Send => self.dispatch_send(caller, object, args),
            Syscall::Recv => self.dispatch_recv(caller, object),
            Syscall::Yield => self.dispatch_yield(caller),
            Syscall::Exit => self.dispatch_exit(caller),
            Syscall::MapMemory => self.dispatch_map(caller, args),
            Syscall::Unmap => self.dispatch_unmap(caller, args),
            Syscall::VaultOp => self.dispatch_vault(caller, args),
        }
    }

    /// The `Syscall::Send` arm of [`Kernel::dispatch`], moved out unchanged (LEGACY-SYSCALL-DEPTH-1: never inlined into the dispatcher's frame).
    #[inline(never)]
    fn dispatch_send(&mut self, caller: u64, object: u64, args: [u64; 4]) -> SysResult {
        let target = object;
        if !self.tasks.contains_key(&target) {
            return SysResult::Invalid;
        }
        self.queue_word(caller, target, Delivery::Msg { from: caller, msg: args[0] })
    }

    /// The `Syscall::Recv` arm of [`Kernel::dispatch`], moved out unchanged (LEGACY-SYSCALL-DEPTH-1: never inlined into the dispatcher's frame).
    #[inline(never)]
    fn dispatch_recv(&mut self, caller: u64, object: u64) -> SysResult {
        // a task may only recv on its OWN endpoint (cap object must equal caller id)
        if object != caller {
            return SysResult::Denied;
        }
        // A message that carries capabilities or a reply right cannot be handed to a word-only receive: it stays queued,
        // untouched, for `Kernel::receive` (KERNEL-IPC).
        if self.pending_fault_of(caller).is_some() || self.tasks.get(&caller).is_some_and(|t| matches!(t.inbox_front(&self.spaces.obj_ram), Some(Delivery::Rich(_)))) {
            return SysResult::Denied;
        }
        match self.tasks.get_mut(&caller).and_then(|t| t.inbox_pop_front(&mut self.spaces.obj_ram)) {
            Some(Delivery::Msg { from, msg }) => {
                self.release_sent(from);
                SysResult::Ok(msg)
            }
            Some(Delivery::Bounce { msg }) => {
                self.release_sent(caller);
                SysResult::Bounced(msg)
            }
            Some(Delivery::Rich(_)) | None => SysResult::WouldBlock,
        }
    }

    /// **Take `id` out of the run queue** (F29-HEAL 2b-iii part B, U2): ONE counted pass that rotates the queue once (`pop_front`, then `push_back` for everything that stays), so every other task keeps its place
    /// and its order. `first_only` drops just the FIRST occurrence (the yield), otherwise every one (a retired task). Returns whether anything was dropped. At most `MAX_TASKS` iterations (the queue's capacity);
    /// no `retain` closure, no `remove`.
    pub(crate) fn run_queue_drop(&mut self, id: u64, first_only: bool) -> bool {
        let n = self.run_queue.len();
        let mut dropped = false;
        for k in 0..MAX_TASKS {
            if k >= n {
                break;
            }
            let Some(x) = self.run_queue.pop_front() else { break };
            // PLANT (`plant_run_queue_yield_drops_all`): a yield drops every occurrence, not the first only.
            if x == id && (!(first_only && dropped) || cfg!(feature = "plant_run_queue_yield_drops_all")) {
                dropped = true;
            } else {
                self.run_queue.push_back(x);
                // PLANT (`plant_run_queue_drop_pushes_twice`): a kept id is pushed back twice, so the queue GROWS.
                if cfg!(feature = "plant_run_queue_drop_pushes_twice") {
                    self.run_queue.push_back(x);
                }
            }
        }
        dropped
    }

    /// The `Syscall::Yield` arm of [`Kernel::dispatch`] (LEGACY-SYSCALL-DEPTH-1: never inlined into the dispatcher's frame). Moves the FIRST occurrence of `caller` to the back of the run queue, every other task keeping
    /// its place; a caller that is not queued changes nothing. It used `position(..).and_then(|pos| run_queue.remove(pos))`, and `VecDeque::remove` is a curated panicking callee (the census's callee-panic axis counted that
    /// closure as `dispatch::{closure#3}`, and the split renamed it, which the census refuses as growth): `retain` drops exactly the first match (the flag is set on the first one and the closure keeps everything else),
    /// then `push_back` puts it last. Same queue as before for every input, no `remove`.
    #[inline(never)]
    fn dispatch_yield(&mut self, caller: u64) -> SysResult {
        let seen = self.run_queue_drop(caller, true);
        if seen {
            self.run_queue.push_back(caller);
            // PLANT (`plant_yield_pushes_twice`): the yielding task is queued twice, so the queue GROWS.
            if cfg!(feature = "plant_yield_pushes_twice") {
                self.run_queue.push_back(caller);
            }
        }
        SysResult::Ok(0)
    }

    /// The `Syscall::Exit` arm of [`Kernel::dispatch`], moved out unchanged (LEGACY-SYSCALL-DEPTH-1: never inlined into the dispatcher's frame).
    #[inline(never)]
    fn dispatch_exit(&mut self, caller: u64) -> SysResult {
        self.retire_task(caller);
        SysResult::Ok(0)
    }

    // ── THE THREE PERSISTING SYSCALLS (G-C/G-I). Until 2026-08-05 all three were
    //    `_ => SysResult::Ok(0)`: authorized no-ops that reported success and changed nothing.
    //    That is a measurement that cannot fail — no test could tell a working mapper from a
    //    stub — and it is also where the standing ruling is enforced or lost, because these are
    //    the only syscalls that can PERSIST anything. They are written here WITH the confinement
    //    already in, rather than retrofitted onto a working stub later.
    /// The `Syscall::MapMemory` arm of [`Kernel::dispatch`], moved out unchanged (LEGACY-SYSCALL-DEPTH-1: never inlined into the dispatcher's frame).
    #[inline(never)]
    fn dispatch_map(&mut self, caller: u64, args: [u64; 4]) -> SysResult {
        let Some(t) = self.tasks.get(&caller) else { return SysResult::Invalid };
        // CONFINEMENT FIRST. A confined task that was never placed has no address space to map
        // into, and inventing one for it is exactly the laundering step R-2 names. The guard
        // sits above the mode split on purpose: a parked task can neither map, nor PUBLISH a
        // share (it has nothing to publish), nor ATTACH one (it has nowhere to attach it).
        if t.core(&self.spaces.obj_ram).awaiting_placement {
            return SysResult::Denied;
        }
        // **THE ROOT IS CONSULTED.** A task with no address space has nowhere to map, and
        // saying so is not the same as mapping into a space invented on the spot. Note an
        // unconfined first-party task keeps root 0 and therefore still maps into the kernel's
        // own space (root `KERNEL_ASPACE_ROOT`), which is a *different tree* from any box's.
        let root = if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root };
        // a CHARGED space (tables from retyped frames, hardware tables kept by the kernel's per-map image) changes only through rows 143 / 147 / 92: the legacy path would let the tree drift from the hardware
        if self.is_charged(root) && !cfg!(feature = "plant_legacy_map_charged_ok") {
            return SysResult::Denied;
        }
        // **THE MODE IS A CLOSED ENUMERATION, NOT A DEFAULT.** Measured at pristine HEAD
        // before this existed: `args[2]` was never read, so a request carrying mode 2
        // ("attach the share in args[3]") was answered `Ok` with a FRESH PRIVATE frame — the
        // caller told its memory was shared while nothing was. An unknown mode falling
        // through to the anonymous path is that same defect held open for every mode not yet
        // written, so anything outside the four named modes is refused outright.
        match args[2] {
            MAP_MODE_ANON => self.map_anonymous(caller, root, args[0], args[1]),
            MAP_MODE_SHARE_PUBLISH => self.share_publish(caller, root, args[0], args[1], args[3]),
            MAP_MODE_SHARE_ATTACH => self.share_attach(caller, root, args[0], args[1], args[3]),
            MAP_MODE_FILE => self.map_file(caller, root, args[0], args[1], args[3]),
            _ => SysResult::Invalid,
        }
    }

    /// The `Syscall::Unmap` arm of [`Kernel::dispatch`], moved out unchanged (LEGACY-SYSCALL-DEPTH-1: never inlined into the dispatcher's frame).
    #[inline(never)]
    fn dispatch_unmap(&mut self, caller: u64, args: [u64; 4]) -> SysResult {
        let Some(t) = self.tasks.get(&caller) else { return SysResult::Invalid };
        if t.core(&self.spaces.obj_ram).awaiting_placement {
            return SysResult::Denied;
        }
        let root = if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root };
        if self.is_charged(root) && !cfg!(feature = "plant_legacy_map_charged_ok") {
            return SysResult::Denied; // see MapMemory: a charged space changes only through the gate rows
        }
        let virt = args[0];
        let Some(len) = self.region_len(caller, virt) else {
            // Unmapping what was never mapped is Invalid, not a silent success — the difference
            // between the two is the whole reason this arm exists.
            return SysResult::Invalid;
        };
        // Tear the real PTEs down, not just the bookkeeping. An `Unmap` that dropped the list
        // entry while leaving the page present would leave the box reachable after the task
        // believed it had let go — the map list would say one thing and the page table another.
        //
        // **AND RETURN THE FRAMES** (item 2). Each frame is read out of the PTE *before* the
        // page is unmapped, so what is freed is what the page table actually pointed at — not
        // what a shadow list believed. `translate` returns the physical address with the page
        // offset carried through, and the offset is zero here because `virt` is page-aligned
        // (checked on the way in) and `p * PAGE_SIZE` preserves that; masking with PHYS_MASK
        // would also drop the flag bits, but `pte_addr` has already done so.
        //
        // Only a frame the page walk really produced is freed: an absent PTE yields `None` and
        // nothing is returned, so unmapping a hole cannot inflate the reclaim count.
        //
        // **RELEASED, NOT FREED** (shared mappings). This PTE may not be the only one pointing
        // at the frame: an attached share is a second tree holding the same physical page, and
        // an `Unmap` by either side must tear down its OWN mapping while leaving the other
        // side's intact. `release_frame` frees only when the last reference goes.
        // F21 U2: a LARGE leaf (2 MiB / 1 GiB, owned by a frame object but recorded in this task's `maps`) is removed whole. The leaf size is read from the page table, not guessed from
        // the length (a 4 KiB region of 512 pages is also 2 MiB long).
        // F7 step 3a (review F4): a walk that cannot be read (a bad entry that does not repair) REFUSES the unmap, so the record is never dropped while a large leaf may stay mapped
        let occ = self.spaces.edit(root, |sp| sp.range_occupancy_healing(virt, synthyrion_vmm::bigpage::PageSize::K4)).unwrap_or(synthyrion_vmm::Occupancy::Free);
        if matches!(occ, synthyrion_vmm::Occupancy::Unreadable | synthyrion_vmm::Occupancy::Invalid) {
            return SysResult::Invalid;
        }
        let large = match occ {
            synthyrion_vmm::Occupancy::Leaf { va, size, pa, .. } if va == virt && size != synthyrion_vmm::bigpage::PageSize::K4 => Some((size, pa)),
            _ => None,
        };
        if let Some((size, big_pa)) = large {
            let _ = self.spaces.edit(root, |sp| sp.unmap_large(virt, size));
            let _ = self.map_rec_remove(big_pa, root, virt); // U-C: the leaf is gone, so is its record (and the counters follow)
            #[cfg(not(feature = "plant_tlb_syscall_unmap_unrecorded"))]
            self.o.asid.note_unmap(&mut self.spaces.obj_ram, root, virt);
            let _ = self.region_remove(caller, virt);
            self.forget_region(root, virt);
            return SysResult::Ok(size.bytes());
        }
        // F29-SYSCALL (dispatch_unmap): the pages are taken in BATCHES of at most UNMAP_BATCH, in a fixed array on the stack (the old growing Vec is gone: it allocated, and its length was the region's page count). Each batch is the
        // old three steps in the old order: walk and unmap its pages, queue ITS invalidations, then free ITS frames, so no frame of a batch is freed or reused before its page's invalidation is queued. The batches follow in page order,
        // so the invalidations are queued in the walk's order exactly as before. The region is at most REGION_PAGES_MAX pages (a record's length is its low 32 bits).
        let pages = len / synthyrion_vmm::PAGE_SIZE;
        // R10: a region unmapped by 4 KiB pages holds at most MAX_MAP_PAGES of them (every legacy map is refused above that by `check_free_range`, and a 2 MiB / 1 GiB leaf took the `large` path above), NOT the 2^20 - 1 its record's
        // 32-bit length field could say: a record claiming more is DAMAGED, and the call FAILS CLOSED (a fault counted, nothing unmapped, `Invalid`). PLANT `plant_unmap_pages_unchecked`: the check is gone.
        #[cfg(not(feature = "plant_unmap_pages_unchecked"))]
        if pages > MAX_MAP_PAGES {
            self.obj_fault();
            return SysResult::Invalid;
        }
        let mut done: u64 = 0;
        while done < pages {
            let mut batch = [(0u64, 0u64); UNMAP_BATCH];
            let mut n = 0usize;
            let chunk = pages.saturating_sub(done).min(UNMAP_BATCH as u64);
            self.spaces.edit(root, |space| {
                for p in 0..chunk {
                    let v = virt.saturating_add(done.saturating_add(p).saturating_mul(synthyrion_vmm::PAGE_SIZE));
                    if let Some((phys, _)) = space.translate(v) {
                        if let Some(slot) = batch.get_mut(n) {
                            *slot = (phys, v);
                            n = n.saturating_add(1);
                        }
                    }
                    space.unmap(v);
                }
            });
            // F21 U2: each page that was present - the TLB may hold it: queue the invalidation (the arch layer drains it before returning to user mode). Queued after the walk of the tree (F28d: the queue lives in the
            // ASID control's frames, reached through the object-memory window, which the borrow of the tree held), in the walk's order, and BEFORE the frame-freeing loop below: no frame is freed or reused before its page's invalidation is queued.
            #[cfg(not(feature = "plant_tlb_syscall_unmap_unrecorded"))]
            for i in 0..n {
                let Some(&(_, v)) = batch.get(i) else { continue };
                // PLANT `plant_tlb_syscall_unmap_drops_one`: the first page's invalidation is never queued
                if cfg!(feature = "plant_tlb_syscall_unmap_drops_one") && done == 0 && i == 0 {
                    continue;
                }
                self.o.asid.note_unmap(&mut self.spaces.obj_ram, root, v);
            }
            for i in 0..n {
                let Some(&(phys, v)) = batch.get(i) else { continue };
                // U-C: a frame object's page leaving this way also leaves its chain (the counters stay exact)
                let _ = self.map_rec_remove(phys & !(synthyrion_vmm::PAGE_SIZE - 1), root, v);
                // File-aware: if this was the last mapping of a dirty file page, its word goes
                // back to the volume before the frame is scrubbed and pooled.
                self.release_frame_kernel(phys);
            }
            done = done.saturating_add(chunk);
        }
        let _ = self.region_remove(caller, virt);
        // The region is gone: so are its open offers and its imported mark (KM6-D2, space.rs).
        self.forget_region(root, virt);
        SysResult::Ok(len)
    }

    /// The `Syscall::VaultOp` arm of [`Kernel::dispatch`], moved out unchanged (LEGACY-SYSCALL-DEPTH-1: never inlined into the dispatcher's frame).
    #[inline(never)]
    fn dispatch_vault(&mut self, caller: u64, args: [u64; 4]) -> SysResult {
        let Some(t) = self.tasks.get(&caller) else { return SysResult::Invalid };
        if t.core(&self.spaces.obj_ram).awaiting_placement {
            return SysResult::Denied;
        }
        self.vault_op_inner(caller, args)
    }

    /// Cooperative round-robin: pick the next runnable task, count a quantum, and rotate it to the back.
    /// Returns the task id that "ran", or None when nothing is runnable.
    pub fn schedule(&mut self) -> Option<u64> {
        self.deliver_timeout_fault(); // F10: a budget the last dispatch exhausted is reported before the next pick
        let n = self.run_queue.len();
        for _ in 0..n {
            let id = self.run_queue.pop_front()?;
            let runnable = match self.tasks.get(&id) {
                Some(t) => {
                    let c = t.core(&self.spaces.obj_ram);
                    c.runnable && !self.in_poisoned_space(c.aspace_root) && self.o.sc_ok(&self.spaces.obj_ram, id, c.passive)
                }
                None => false,
            };
            if runnable {
                self.sc_charge_task(id);
                if let Some(t) = self.tasks.get_mut(&id) {
                    t.update_core(&mut self.spaces.obj_ram, |p| p.ran = p.ran.saturating_add(1));
                }
                self.run_queue.push_back(id);
                return Some(id);
            }
            // drop non-runnable/dead ids
            if self.tasks.contains_key(&id) {
                self.run_queue.push_back(id);
            }
        }
        None
    }

    /// Proportional-share (stride) scheduling: run the runnable task with the smallest virtual `pass`, then
    /// advance its pass by `STRIDE1 / weight`. Over many quanta each task gets CPU ∝ its weight — so the
    /// Governor's allocation directly sets who runs how often. Returns the task id that ran, or None.
    pub fn schedule_weighted(&mut self) -> Option<u64> {
        self.deliver_timeout_fault(); // F10: a budget the last dispatch exhausted is reported before the next pick
        // F29 A1: ONE pass over the task table, in id order (the BTreeMap's order, as the id Vec had it), keeping the best runnable candidate so far: the smallest `pass`, and on a tie the FIRST seen, which is the
        // lowest id. That is exactly `pure::stride_next` over the candidates in id order (`tests/sched_weighted_noheap.rs` compares the two on every call); `stride_next` stays the specification a preemptive
        // timer driver calls. Nothing is allocated or freed: no id Vec, no candidate Vec.
        // PLANT (`plant_f29_sw_heap`): a leaked allocation per call (the zero-heap assertion must convict it).
        if cfg!(feature = "plant_f29_sw_heap") {
            core::mem::forget(core::hint::black_box(alloc::vec![0u64; 64])); // black_box: at opt-level 2 an unused forgotten allocation is deleted and the plant would be disarmed (TEST-OPT2-1)
        }
        let mut best: Option<(u64, u64)> = None; // (pass, id)
        for (&tid, t) in self.tasks.iter() {
            let c = t.core(&self.spaces.obj_ram);
            if c.runnable && !self.in_poisoned_space(c.aspace_root) && self.o.sc_ok(&self.spaces.obj_ram, tid, c.passive) {
                // PLANT (`plant_f29_sw_last_tie`): `>` instead of `>=`, so a tie goes to the HIGHEST id.
                let keep = match best {
                    Some((p, _)) => if cfg!(feature = "plant_f29_sw_last_tie") { c.pass > p } else { c.pass >= p },
                    None => false,
                };
                if !keep {
                    best = Some((c.pass, tid));
                }
            }
        }
        let Some((_, id)) = best else { return None };
        self.sc_charge_task(id);
        if let Some(t) = self.tasks.get_mut(&id) {
            self.vtime = self.vtime.max(t.core(&self.spaces.obj_ram).pass);
            t.update_core(&mut self.spaces.obj_ram, |p| p.ran = p.ran.saturating_add(1));
            t.update_core(&mut self.spaces.obj_ram, |p| p.pass = stride_advance(p.pass, p.weight));
        }
        Some(id)
    }

    /// **Two-tier dispatch — the hard-real-time guarantee.** A runnable admitted real-time task ALWAYS runs
    /// before any best-effort task, and among RT tasks the earliest absolute deadline wins (EDF). This is the
    /// decision `synthyrion_sched_rt` proves schedulable; the microkernel *inherits* it by dispatching through
    /// [`synthyrion_sched_rt::pick`] rather than re-deriving EDF. Only when no RT task is runnable does the scheduler
    /// fall to the best-effort proportional-share (stride) tier — so timing guarantees are never traded away to
    /// background work, but spare cycles are never wasted either.
    pub fn schedule_2tier(&mut self) -> Dispatch {
        self.deliver_timeout_fault(); // F10: a budget the last dispatch exhausted is reported before the next pick
        // F29 S1: NO per-call Vec. The real-time tier is two counted passes over the task table in id order: the first keeps the best key `(deadline, id as u32)` among the runnable admitted tasks
        // (`synthyrion_sched_rt::pick(Edf)`: earliest deadline, then the lower id as the scheduler's u32 sees it, the FIRST entry on an exact tie), the second finds the FIRST such task whose id is that u32
        // (exactly what the old `rt.iter().find(|(_, r)| r.id == chosen)` returned, which differs from the minimum only for task ids past 2^32). `pick` stays the specification
        // (`tests/sched_tiers_noheap.rs` compares the kernel with it, case by case).
        // PLANT (`plant_f29_s1_heap`): a leaked allocation per call (the zero-heap test must convict it).
        if cfg!(feature = "plant_f29_s1_heap") {
            core::mem::forget(core::hint::black_box(alloc::vec![0u64; 64])); // black_box: see the plants above (TEST-OPT2-1), opt-2 deletes an unused allocation
        }
        let mut best_rt: Option<(u64, u32)> = None;
        for (&tid, t) in self.tasks.iter() {
            let c = t.core(&self.spaces.obj_ram);
            if let Some(p) = c.rt {
                if c.runnable && !self.in_poisoned_space(c.aspace_root) && self.o.sc_ok(&self.spaces.obj_ram, tid, c.passive) {
                    let key = (p.deadline, tid as u32);
                    // PLANT (`plant_f29_s1_last_tie`): `<=`, so an exact tie goes to the LAST entry.
                    let better = match best_rt {
                        Some(b) => if cfg!(feature = "plant_f29_s1_last_tie") { key.0 < b.0 || (key.0 == b.0 && key.1 <= b.1) } else { key.0 < b.0 || (key.0 == b.0 && key.1 < b.1) },
                        None => true,
                    };
                    if better {
                        best_rt = Some(key);
                    }
                }
            }
        }
        if let Some((_, chosen)) = best_rt {
            // `pick` answers one of the ids it was given; an id it did not get would simply fall through to the next tier (no panic in ring 0).
            let mut found: Option<u64> = None;
            for (&tid, t) in self.tasks.iter() {
                let c = t.core(&self.spaces.obj_ram);
                if c.rt.is_some() && c.runnable && !self.in_poisoned_space(c.aspace_root) && self.o.sc_ok(&self.spaces.obj_ram, tid, c.passive) && tid as u32 == chosen {
                    found = Some(tid);
                    break;
                }
            }
            if let Some(id) = found {
                self.sc_charge_task(id);
                if let Some(t) = self.tasks.get_mut(&id) {
                    t.update_core(&mut self.spaces.obj_ram, |p| p.ran = p.ran.saturating_add(1));
                }
                return Dispatch::RealTime(id);
            }
        }
        // Strict-priority tier (SCHED-PRIO-1): above best-effort stride, below real-time EDF. A kernel with no priorities set never enters it.
        if let Some(id) = self.pick_priority(None) {
            return Dispatch::BestEffort(id);
        }
        // Best-effort tier: stride over the runnable non-RT tasks only (one pass, the smallest pass, the first seen = the lowest id on a tie: `pure::stride_next` over the non-RT tasks in id order).
        let mut best_be: Option<(u64, u64)> = None; // (pass, id)
        for (&tid, t) in self.tasks.iter() {
            let c = t.core(&self.spaces.obj_ram);
            if c.rt.is_none() && c.runnable && !self.in_poisoned_space(c.aspace_root) && self.o.sc_ok(&self.spaces.obj_ram, tid, c.passive) {
                let keep = match best_be {
                    Some((p, _)) => if cfg!(feature = "plant_f29_s1_last_tie") { c.pass > p } else { c.pass >= p },
                    None => false,
                };
                if !keep {
                    best_be = Some((c.pass, tid));
                }
            }
        }
        if let Some((_, id)) = best_be {
            self.sc_charge_task(id);
            if let Some(t) = self.tasks.get_mut(&id) {
                self.vtime = self.vtime.max(t.core(&self.spaces.obj_ram).pass);
                t.update_core(&mut self.spaces.obj_ram, |p| p.ran = p.ran.saturating_add(1));
                t.update_core(&mut self.spaces.obj_ram, |p| p.pass = stride_advance(p.pass, p.weight));
            }
            return Dispatch::BestEffort(id);
        }
        Dispatch::Idle
    }

    /// **Install a time-partition schedule** (KERNEL-MATH-1 item 2, MIL-SPEC-FIRST-1). Refused -- `false`,
    /// nothing changed -- for an empty schedule, a zero-tick window, or a window naming root `0` (the
    /// parked "nowhere" root, which no task runs in). On success the tick counter restarts at the first
    /// window.
    pub fn set_partition_schedule(&mut self, schedule: Vec<Window>) -> bool {
        self.install_partition_schedule(&schedule)
    }

    /// **The install itself, on a slice** (F29 A2): nothing is allocated or freed. The caller keeps its windows; the kernel copies them into the fixed [`partsched::PartSched`] store. Same
    /// refusals as ever: an empty schedule, a window over the capacity or invalid. A refusal changes nothing.
    pub fn install_partition_schedule(&mut self, schedule: &[Window]) -> bool {
        if schedule.is_empty() {
            return false;
        }
        // F29 U1: the CAPACITY is checked FIRST, so the validity scan below is bounded by the capacity, not by what the caller sent. (Behaviour change: a schedule over the capacity that ALSO has an
        // invalid window used to answer `false` uncounted, the scan finding the window first; it is now refused and counted as an over-capacity schedule.)
        // PLANT (`plant_f29_partition_scan_before_cap`): the old order.
        if cfg!(feature = "plant_f29_partition_scan_before_cap") {
            let mut i = 0usize;
            while i < schedule.len() {
                if window_invalid(schedule.get(i)) {
                    return false;
                }
                i = i.saturating_add(1);
            }
        }
        if schedule.len() > MAX_PARTITION_WINDOWS {
            self.lim.refused(Limit::PartitionWindows);
            return false;
        }
        // PLANT (`plant_f29_partsched_write_first`): the store is written BEFORE the validity scan, so a refused install (a zero-tick window, root 0) has already replaced the old windows.
        if cfg!(feature = "plant_f29_partsched_write_first") {
            self.partition_schedule.copy(schedule);
        }
        let mut i = 0usize;
        while i < schedule.len() {
            if window_invalid(schedule.get(i)) {
                return false;
            }
            i = i.saturating_add(1);
        }
        // PLANT (`plant_f29_pvtime_heap`): an install that leaves a heap allocation behind (the zero-heap assertion must convict it).
        if cfg!(feature = "plant_f29_pvtime_heap") {
            core::mem::forget(core::hint::black_box(alloc::vec![0u64; 64])); // black_box: at opt-level 2 an unused forgotten allocation is deleted and the plant would be disarmed (TEST-OPT2-1)
        }
        // Every partition's own virtual time starts where the system's is (KM6-D5): passes so far were
        // all measured against the one global `vtime`, so this is the one point they agree.
        self.pvtime.start(schedule, self.vtime);
        if !self.partition_schedule.install(schedule) {
            return false;
        }
        self.ptick = 0;
        self.prune_sched_partitions();
        true
    }

    /// The installed partition schedule, windows in tick order (empty = not partitioned in time). Read only.
    pub fn partition_windows(&self) -> &[Window] {
        self.partition_schedule.as_slice()
    }

    /// The partition the SCHEDULER dispatches `id` in: its home partition ([`Kernel::partition_of`]) unless a schedule-authority holder
    /// moved it ([`Kernel::move_task_partition_sealed`]). Memory isolation never follows this; it follows `partition_of`.
    pub fn sched_partition_of(&self, id: u64) -> Option<u64> {
        // SCHED-FRAME-SCAN-1 A: the core piece is read ONCE (it was read twice), one piece read fewer per call on a frame row
        self.tasks.get(&id).map(|t| {
            let aspace_root = t.core(&self.spaces.obj_ram).aspace_root;
            t.x(&self.spaces.obj_ram).sched_partition.unwrap_or(if aspace_root == 0 { KERNEL_ASPACE_ROOT } else { aspace_root })
        })
    }

    /// The partition a task runs in: its box's address-space root, or [`KERNEL_ASPACE_ROOT`] for an
    /// unconfined task (whose mappings land in the kernel's own tree).
    pub fn partition_of(&self, id: u64) -> Option<u64> {
        self.tasks.get(&id).map(|t| if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root })
    }

    /// **Time-partitioned dispatch.** One tick of the installed schedule: only tasks of the partition that
    /// owns this tick's window may run (real-time first by earliest deadline, else stride); if it has
    /// nothing runnable the core IDLES -- the window is never lent to another partition. The decision is
    /// [`partition_next`], the same pure function a timer ISR would call. With no schedule installed this
    /// is exactly [`Kernel::schedule_2tier`].
    pub fn schedule_partitioned(&mut self) -> Dispatch {
        self.deliver_timeout_fault(); // F10: a budget the last dispatch exhausted is reported before the next pick
        if self.partition_schedule.is_empty() {
            return self.schedule_2tier();
        }
        let tick = self.ptick;
        self.ptick = self.ptick.wrapping_add(1);
        // F29 S1: NO per-call Vec. One pass over the task table in id order computes what `partition_next` computed over its candidate Vec, for the window owner's partition only: the best real-time
        // task (the earliest deadline, the first seen = the lowest id on a tie), the best best-effort task (the smallest pass, the lowest id on a tie), and whether a real-time task is runnable
        // here. `pure::partition_next` stays the specification (`tests/sched_tiers_noheap.rs`). The pass runs BEFORE the priority tier, as the candidate Vec was built before it.
        // PLANT (`plant_f29_s1_heap`): a leaked allocation per call.
        if cfg!(feature = "plant_f29_s1_heap") {
            core::mem::forget(core::hint::black_box(alloc::vec![0u64; 64])); // black_box: see the plants above (TEST-OPT2-1), opt-2 deletes an unused allocation
        }
        let Some(owner) = window_at(self.partition_schedule.as_slice(), tick) else {
            return Dispatch::Idle;
        };
        let mut rt_here = false;
        let mut best_rt: Option<(u64, u64)> = None; // (deadline, id)
        let mut best_be: Option<(u64, u64, u64)> = None; // (pass, id, partition)
        for (&tid, t) in self.tasks.iter() {
            let c = t.core(&self.spaces.obj_ram);
            // SCHED-FRAME-SCAN-1 A: the candidate test is an AND of pure reads, so the cheap `runnable` word goes first and the scalar piece (`x`) is read ONLY for a task that could be picked: a frame row
            // costs a sealed-piece read per piece, and in a busy scene most tasks are running on a core (not runnable). The decision is identical to the all-reads-first form (tests/sched_scan_equiv.rs).
            // PLANT (`plant_sched_scan_skips_rt`): the early exit also drops every real-time task -> the scan misses the earliest deadline.
            if !c.runnable || (cfg!(feature = "plant_sched_scan_skips_rt") && c.rt.is_some()) {
                continue;
            }
            let partition = t.x(&self.spaces.obj_ram).sched_partition.unwrap_or(if c.aspace_root == 0 { KERNEL_ASPACE_ROOT } else { c.aspace_root });
            if partition == owner && c.runnable && !self.in_poisoned_space(c.aspace_root) && self.o.sc_ok(&self.spaces.obj_ram, tid, c.passive) {
                match c.rt {
                    Some(r) => {
                        rt_here = true;
                        let keep = match best_rt {
                            Some((bd, _)) => if cfg!(feature = "plant_f29_s1_last_tie") { r.deadline > bd } else { r.deadline >= bd },
                            None => false,
                        };
                        if !keep {
                            best_rt = Some((r.deadline, tid));
                        }
                    }
                    None => {
                        let keep = match best_be {
                            Some((bp, _, _)) => if cfg!(feature = "plant_f29_s1_last_tie") { c.pass > bp } else { c.pass >= bp },
                            None => false,
                        };
                        if !keep {
                            best_be = Some((c.pass, tid, partition));
                        }
                    }
                }
            }
        }
        // Strict-priority tier inside the window's partition: after its real-time tasks, before its stride tasks. With no priority set
        // this block never returns and the pass above decides exactly as before.
        if !rt_here {
            if let Some(id) = self.pick_priority(Some(owner)) {
                return Dispatch::BestEffort(id);
            }
        }
        // real-time first, else best-effort (`best_rt.or(best_be)` of partition_next)
        let (id, realtime, partition) = match (best_rt, best_be) {
            (Some((_, id)), _) => (id, true, owner),
            (None, Some((_, id, part))) => (id, false, part),
            (None, None) => return Dispatch::Idle,
        };
        self.sc_charge_task(id);
        if let Some(t) = self.tasks.get_mut(&id) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.ran = p.ran.saturating_add(1));
            if !realtime {
                self.vtime = self.vtime.max(t.core(&self.spaces.obj_ram).pass);
                // The partition's OWN virtual time (KM6-D5); the global one above is kept for the
                // unpartitioned joins and is no longer read while a schedule is installed.
                self.pvtime.raise(partition, t.core(&self.spaces.obj_ram).pass);
                t.update_core(&mut self.spaces.obj_ram, |p| p.pass = stride_advance(p.pass, p.weight));
            }
        }
        if realtime { Dispatch::RealTime(id) } else { Dispatch::BestEffort(id) }
    }

    /// True if the task is in the real-time tier (admitted).
    pub fn is_realtime(&self, id: u64) -> bool {
        self.tasks.get(&id).map(|t| t.core(&self.spaces.obj_ram).rt.is_some()).unwrap_or(false)
    }

    pub fn task_count(&self) -> usize {
        self.tasks.len()
    }
    pub fn ran(&self, id: u64) -> u64 {
        self.tasks.get(&id).map(|t| t.core(&self.spaces.obj_ram).ran).unwrap_or(0)
    }
    pub fn weight(&self, id: u64) -> u64 {
        self.tasks.get(&id).map(|t| t.core(&self.spaces.obj_ram).weight).unwrap_or(0)
    }

    /// **READ-ONLY SCHEDULER OBSERVATION** (KERNEL-MATH-3, 2026-10-09): the RAW scheduler state -- the system
    /// virtual time, every partition's own virtual time (`(partition, vtime)`, empty while unpartitioned), and
    /// for every task in id order `(id, pass, weight, runnable, partition)`. The abstraction function of the
    /// scheduler refinement (`synthyrion_kmath::schedref`) reads the REAL state through this. It deliberately does
    /// NOT go through `join_vtime`: an abstraction that read the rule under test would agree with
    /// that rule whatever it did.
    #[allow(clippy::type_complexity)]
    pub fn stride_snapshot(&self) -> (u64, Vec<(u64, u64)>, Vec<(u64, u64, u64, bool, u64)>) {
        let tasks = self
            .tasks
            .iter()
            .map(|(&id, t)| {
                let partition = t.x(&self.spaces.obj_ram).sched_partition.unwrap_or(if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root });
                (id, t.core(&self.spaces.obj_ram).pass, t.core(&self.spaces.obj_ram).weight, t.core(&self.spaces.obj_ram).runnable, partition)
            })
            .collect();
        (self.vtime, self.pvtime.snapshot(), tasks)
    }

    /// **READ-ONLY IPC OBSERVATION** (KERNEL-MATH-3): the messages queued at `id`'s endpoint, oldest first;
    /// `None` for no such task. Reading does not consume (a `Recv` does). The IPC refinement
    /// (`synthyrion_kmath::ipcref`) reads the real endpoint state through this.
    pub fn inbox_snapshot(&self, id: u64) -> Option<Vec<u64>> {
        self.tasks.get(&id).map(|t| t.inbox_to_vec(&self.spaces.obj_ram).iter().map(|d| match d { Delivery::Msg { msg, .. } | Delivery::Bounce { msg } => *msg, Delivery::Rich(r) => r.word() }).collect())
    }

    /// The same queue with each entry's origin (lane KERNEL-NEXT): `(Some(sender), msg)` for a message sent to
    /// `id`, `(None, msg)` for one of `id`'s OWN messages bounced back to it. Read-only.
    pub fn inbox_detail(&self, id: u64) -> Option<Vec<(Option<u64>, u64)>> {
        self.tasks.get(&id).map(|t| {
            t.inbox_to_vec(&self.spaces.obj_ram).iter().map(|d| match d { Delivery::Msg { from, msg } => (Some(*from), *msg), Delivery::Bounce { msg } => (None, *msg), Delivery::Rich(r) => (Some(r.origin()), r.word()) }).collect()
        })
    }

    /// Queue `d` at `target`'s endpoint and wake it -- the one delivery path `Send` and a bounce share.
    /// The heap capacity of a task's inbox (a measurement: it is built at [`INBOX_SLOTS`] and never grows).
    pub fn inbox_capacity(&self, id: u64) -> Option<usize> {
        self.tasks.get(&id).map(|t| t.inbox_capacity(&self.spaces.obj_ram))
    }

    /// Whether `target`'s inbox can take one more incoming delivery (bounces ride in their own reserved slots and do not count).
    pub(crate) fn inbox_has_room(&self, target: u64) -> bool {
        // IPC-INFRAME2 (ruling 1a): no scan. A framed inbox keeps the count of its incoming deliveries in its sealed control record (the incoming-slot map, changed in the same commit as
        // every push and pop), so this is one control read; a heap inbox is one counted pass over its entries.
        let Some(t) = self.tasks.get(&target) else { return false };
        t.inbox_incoming(&self.spaces.obj_ram) < INBOX_CAP
    }

    /// Queue a WORD message from `sender` at `target`: refused with `WouldBlock` (nothing queued) when the receiver's inbox is full or the sender already has
    /// [`MAX_OUTSTANDING_SENDS`] messages outstanding.
    pub(crate) fn queue_word(&mut self, sender: u64, target: u64, d: Delivery) -> SysResult {
        if self.tasks.get(&sender).is_some_and(|t| t.x(&self.spaces.obj_ram).outstanding as usize >= MAX_OUTSTANDING_SENDS) {
            self.lim.refused(Limit::OutstandingSends);
            return SysResult::WouldBlock;
        }
        if !self.deliver(target, d) {
            return SysResult::WouldBlock;
        }
        if let Some(t) = self.tasks.get_mut(&sender) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.outstanding = p.outstanding.saturating_add(1));
        }
        SysResult::Ok(0)
    }

    /// A word message `sender` sent has left the queues (read, or its bounce read): the sender may send one more.
    pub(crate) fn release_sent(&mut self, sender: u64) {
        if let Some(t) = self.tasks.get_mut(&sender) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.outstanding = p.outstanding.saturating_sub(1));
        }
    }

    /// Queue `d` at `target`; `false` (nothing queued) when its inbox is full. A bounce is always accepted (its slot was reserved by the send it returns).
    fn deliver(&mut self, target: u64, d: Delivery) -> bool {
        // SELFHEAL-STEP-PLAN-1 (2): a task of a poisoned space (its retirement pending) takes no message: refused, as for a full inbox
        if self.task_in_poisoned_space(target) {
            return false;
        }
        // F29: the queue is built at INBOX_SLOTS and NEVER grows. A full inbox (incoming deliveries past INBOX_CAP) or a push that would pass INBOX_SLOTS is a COUNTED refusal.
        let slots_full = self.tasks.get(&target).is_some_and(|t| t.inbox_len(&self.spaces.obj_ram) >= INBOX_SLOTS);
        if slots_full || (!matches!(d, Delivery::Bounce { .. }) && !self.inbox_has_room(target)) {
            self.lim.refused(Limit::Inbox);
            return false;
        }
        match self.tasks.get_mut(&target) {
            Some(t) => {
                if !t.inbox_push_back(&mut self.spaces.obj_ram, d) {
                    self.lim.refused(Limit::Inbox);
                    return false;
                }
            }
            None => return true,
        }
        self.wake_receiver(target);
        true
    }

    /// F29: queue `id` to run. Every id is in the run queue at most once (callers test `contains` first), and a task row is at most [`MAX_TASKS`], so the queue never needs more
    /// than `MAX_TASKS` entries; a push past it is REFUSED and COUNTED (`Limit::RunQueue`), never silent growth.
    #[cfg(test)]
    pub(crate) fn run_queue_len(&self) -> usize {
        self.run_queue.len()
    }

    pub(crate) fn run_queue_enqueue(&mut self, id: u64) {
        if self.run_queue.len() >= MAX_TASKS {
            self.lim.refused(Limit::RunQueue);
            return;
        }
        self.run_queue.push_back(id);
    }

    /// Make `target` runnable because something is waiting for it to receive (a queued delivery, or an unread fault report). A task held in a call (or suspended by a
    /// fault) keeps it pending but is NOT woken by it.
    pub(crate) fn wake_receiver(&mut self, target: u64) {
        let vtime = self.sched_partition_of(target).map(|p| self.join_vtime(p)).unwrap_or(self.vtime);
        if let Some(t) = self.tasks.get_mut(&target) {
            if t.is_held(&self.spaces.obj_ram) {
                return;
            }
            if !t.core(&self.spaces.obj_ram).runnable {
                t.update_core(&mut self.spaces.obj_ram, |p| p.pass = stride_join(p.pass, vtime));
            }
            t.update_core(&mut self.spaces.obj_ram, |p| p.runnable = true);
            if !self.run_queue.contains(&target) {
                self.run_queue_enqueue(target);
            }
        }
    }

    /// **BOUNCE, NEVER DROP** (owner ruling RECOMMENDATIONS-ACCEPTED-1; lane KERNEL-NEXT, 2026-10-09). Called as
    /// `id` leaves (its `Exit`, or its box's disposal): every message still queued for it goes back, in queue
    /// order, to its sender as a [`Delivery::Bounce`] the sender's `Recv` reads as [`SysResult::Bounced`].
    /// MEASURED before (KERNEL-MATH-3, the V-560 disclosure): the queue went with the task and the sender held an
    /// `Ok` for a message nobody would read. Not bounced: a message whose sender is itself gone (nobody is left to
    /// tell), one `id` sent itself, and `id`'s own pending bounces (they were `id`'s to read).
    pub(crate) fn bounce_inbox_of(&mut self, id: u64) {
        // F29-HEAL 2b-iii part B (U1): ONE counted pass over the queue (at most `INBOX_SLOTS` pops, oldest first), each delivery bounced or released as it comes out: no Vec, no closure, no collect.
        for _ in 0..INBOX_SLOTS {
            let Some(t) = self.tasks.get_mut(&id) else { return };
            let (from, msg) = match t.inbox_drain_next(&mut self.spaces.obj_ram) {
                tasktable::DrainStep::End => break,
                tasktable::DrainStep::Skipped => continue,
                tasktable::DrainStep::Got(Delivery::Msg { from, msg }) => (from, msg),
                // A message that carried capabilities goes back as its word; its capabilities stay with the sender (they are values it holds).
                tasktable::DrainStep::Got(Delivery::Rich(ipcx::Rich::Msg { from, msg, .. })) => (from, msg),
                // A call or a fault report is answered through its reply slot (`forget_task_ipcx`), never bounced as a word.
                tasktable::DrainStep::Got(Delivery::Rich(_) | Delivery::Bounce { .. }) => continue,
            };
            if from != id && self.tasks.contains_key(&from) {
                // the bounce takes over the slot the send held (`outstanding` stays until the sender reads it)
                let _ = self.deliver(from, Delivery::Bounce { msg });
            } else {
                self.release_sent(from);
            }
            // PLANT (`plant_bounce_pass_stops_after_one`): the pass ends after the first delivery, so the rest are lost with the task.
            if cfg!(feature = "plant_bounce_pass_stops_after_one") {
                break;
            }
        }
    }
}

#[cfg(test)]
// These unit tests predate M-3 and exercise the RETAINED compat spawns (`spawn`/`spawn_weighted`/
// `spawn_rt`) on purpose — deleting or migrating them would remove the only coverage the deprecated
// path has, and move-and-supersede forbids the deletion. The `allow` is scoped to this test module,
// so a deprecated call in NON-test code still warns.
#[allow(deprecated)]
mod tests {
    use super::*;

    #[test]
    fn send_requires_write_cap() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let a = k.spawn();
        let b = k.spawn();
        // read-only cap on b's endpoint -> Send must be denied
        let ro = Kernel::endpoint_cap(b, Rights::READ);
        let denied = k.syscall(a, Request { call: Syscall::Send, cap: ro, args: [42, 0, 0, 0] });
        assert_eq!(denied, SysResult::Denied);

        // write cap -> delivered
        let wr = Kernel::endpoint_cap(b, Rights::WRITE);
        let ok = k.syscall(a, Request { call: Syscall::Send, cap: wr, args: [42, 0, 0, 0] });
        assert_eq!(ok, SysResult::Ok(0));
    }

    #[test]
    fn message_round_trips_ipc() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let a = k.spawn();
        let b = k.spawn();
        k.syscall(a, Request { call: Syscall::Send, cap: Kernel::endpoint_cap(b, Rights::WRITE), args: [7, 0, 0, 0] });
        let got = k.syscall(b, Request { call: Syscall::Recv, cap: Kernel::endpoint_cap(b, Rights::READ), args: [0; 4] });
        assert_eq!(got, SysResult::Ok(7));
        // empty inbox now blocks
        let again = k.syscall(b, Request { call: Syscall::Recv, cap: Kernel::endpoint_cap(b, Rights::READ), args: [0; 4] });
        assert_eq!(again, SysResult::WouldBlock);
    }

    /// BOUNCE (owner ruling RECOMMENDATIONS-ACCEPTED-1): a receiver that exits with a message queued sends it
    /// back; the sender reads it as `Bounced`, never `Ok`.
    #[test]
    fn an_exiting_receiver_bounces_its_queue_to_the_sender() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let a = k.spawn();
        let b = k.spawn();
        for m in [7u64, 8] {
            k.syscall(a, Request { call: Syscall::Send, cap: Kernel::endpoint_cap(b, Rights::WRITE), args: [m, 0, 0, 0] });
        }
        k.syscall(b, Request { call: Syscall::Exit, cap: Cap::new(ObjKind::Task, b, Rights::EMPTY), args: [0; 4] });
        let rc = Kernel::endpoint_cap(a, Rights::READ);
        assert_eq!(k.syscall(a, Request { call: Syscall::Recv, cap: rc, args: [0; 4] }), SysResult::Bounced(7));
        assert_eq!(k.syscall(a, Request { call: Syscall::Recv, cap: rc, args: [0; 4] }), SysResult::Bounced(8));
        assert_eq!(k.syscall(a, Request { call: Syscall::Recv, cap: rc, args: [0; 4] }), SysResult::WouldBlock);
    }

    #[test]
    fn cannot_recv_on_another_tasks_endpoint() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let a = k.spawn();
        let b = k.spawn();
        // a holds a READ cap for b's endpoint but is NOT b -> confused-deputy attempt is denied
        let stolen = Kernel::endpoint_cap(b, Rights::READ);
        assert_eq!(k.syscall(a, Request { call: Syscall::Recv, cap: stolen, args: [0; 4] }), SysResult::Denied);
    }

    #[test]
    fn round_robin_is_fair() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let ids: Vec<u64> = (0..3).map(|_| k.spawn()).collect();
        for _ in 0..30 {
            k.schedule();
        }
        // 30 quanta / 3 tasks => 10 each, within one of perfectly even.
        for id in &ids {
            let r = k.ran(*id);
            assert!((9..=11).contains(&r), "task {id} ran {r} times, expected ~10");
        }
    }

    #[test]
    fn weighted_scheduling_is_proportional() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let heavy = k.spawn_weighted(3); // 3× the CPU share
        let light = k.spawn_weighted(1);
        for _ in 0..400 {
            k.schedule_weighted();
        }
        let (h, l) = (k.ran(heavy), k.ran(light));
        // heavy should run ~3× light. Allow slack for integer stride rounding.
        // Integer form of 2.6 <= h/l <= 3.4 (kernel crates carry no floats, not even in tests).
        assert!(l > 0 && h * 10 >= l * 26 && h * 10 <= l * 34, "expected ~3:1, got {h}:{l}");
    }

    #[test]
    fn set_weight_retunes_share_at_runtime() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let a = k.spawn_weighted(1);
        let b = k.spawn_weighted(1);
        k.set_weight(a, 4); // the Governor bumps task a's share
        for _ in 0..500 {
            k.schedule_weighted();
        }
        assert!(k.ran(a) > k.ran(b) * 3, "after set_weight(4), a should dominate: {} vs {}", k.ran(a), k.ran(b));
    }

    #[test]
    fn stride_helper_picks_min_pass_and_advance_is_proportional() {
        // the pure decision a preemptive timer ISR shares with schedule_weighted
        assert_eq!(stride_next(&[(5, 1, true), (2, 1, true), (9, 1, true)]), Some(1)); // smallest pass wins
        assert_eq!(stride_next(&[(1, 1, false), (7, 1, true)]), Some(1)); // skip the non-runnable smaller one
        assert_eq!(stride_next(&[(3, 1, true), (3, 1, true)]), Some(0)); // tie → lowest index
        assert_eq!(stride_next(&[(1, 1, false)]), None); // nobody runnable
        // a 3× weight advances its pass 1/3 as fast → it is picked ~3× as often.
        assert_eq!(stride_advance(0, 3), STRIDE1 / 3);
        assert_eq!(stride_advance(0, 1), STRIDE1);
        assert!(stride_advance(0, 3) < stride_advance(0, 1));
    }

    #[test]
    fn exit_removes_task() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let a = k.spawn();
        let b = k.spawn();
        assert_eq!(k.task_count(), 2);
        k.syscall(a, Request { call: Syscall::Exit, cap: Cap::new(ObjKind::Task, a, Rights::EMPTY), args: [0; 4] });
        assert_eq!(k.task_count(), 1);
        // scheduler never returns the exited task again
        for _ in 0..5 {
            assert_ne!(k.schedule(), Some(a));
        }
        let _ = b;
    }

    #[test]
    fn send_to_missing_task_is_invalid() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let a = k.spawn();
        let bogus = Kernel::endpoint_cap(9999, Rights::WRITE);
        assert_eq!(k.syscall(a, Request { call: Syscall::Send, cap: bogus, args: [1, 0, 0, 0] }), SysResult::Invalid);
    }

    // ---- two-tier scheduling: hard-real-time over best-effort ----

    #[test]
    fn a_realtime_task_preempts_best_effort_until_it_blocks() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let be1 = k.spawn(); // best-effort
        let be2 = k.spawn(); // best-effort
        let rt = k.spawn_rt(10, 10); // real-time, deadline 10
        assert!(k.is_realtime(rt) && !k.is_realtime(be1));
        // With the RT task runnable, it ALWAYS runs — best-effort never gets the CPU.
        for _ in 0..5 {
            assert_eq!(k.schedule_2tier(), Dispatch::RealTime(rt));
        }
        // Block the RT task; now best-effort fills the spare cycles (stride between be1/be2).
        k.set_blocked(rt);
        let d = k.schedule_2tier();
        assert!(matches!(d, Dispatch::BestEffort(id) if id == be1 || id == be2), "best-effort runs when no RT is runnable");
    }

    /// **THE TWO WEIGHT FLOORS, WHICH NO TEST COULD FALSIFY.**
    ///
    /// A mutation sweep deleted `.max(1)` from `spawn_weighted` and from `set_weight` on 2026-09-08
    /// and the crate stayed green for both. The floor in `stride_advance` -- the third `.max(1)` on
    /// the same value -- IS bound, by two tests, which is exactly why these two could rot unnoticed:
    /// a weight of 0 reaching the scheduler is corrected downstream, so nothing downstream can tell
    /// you whether it was ever stored.
    ///
    /// It is worth being precise about the consequence rather than inflating it. A stored weight of
    /// 0 is not memory-unsafe and does not divide by zero: `stride_advance` floors it again before
    /// the division. What it does is make `weight(id)` report 0 for a task the scheduler treats as
    /// weight 1 -- the Governor's allocation and the scheduler's behaviour disagreeing, silently,
    /// with the accessor telling the caller the wrong one.
    #[test]
    fn a_zero_weight_is_floored_at_the_point_it_is_stored_not_only_where_it_is_divided() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let a = k.spawn_weighted(0);
        assert_eq!(k.weight(a), 1, "spawn_weighted stores the floor, not the argument");
        let b = k.spawn_weighted(7);
        assert_eq!(k.weight(b), 7, "and it is a FLOOR, not a clamp -- a real weight is kept");
        k.set_weight(b, 0);
        assert_eq!(k.weight(b), 1, "set_weight stores the floor too");
        k.set_weight(b, 5);
        assert_eq!(k.weight(b), 5);
    }

    #[test]
    fn among_realtime_tasks_the_earliest_deadline_wins() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let _be = k.spawn();
        let late = k.spawn_rt(30, 25); // deadline 25
        let urgent = k.spawn_rt(20, 12); // deadline 12 — more urgent
        assert_eq!(k.schedule_2tier(), Dispatch::RealTime(urgent), "EDF picks the earliest absolute deadline");
        // After its job releases, its next deadline moves out past `late`, so `late` becomes most urgent.
        k.release_next_job(urgent); // 12 -> 32
        assert_eq!(k.schedule_2tier(), Dispatch::RealTime(late));
    }

    #[test]
    fn idle_when_nothing_runnable() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let a = k.spawn();
        let r = k.spawn_rt(10, 10);
        k.set_blocked(a);
        k.set_blocked(r);
        assert_eq!(k.schedule_2tier(), Dispatch::Idle);
    }

    /// LEGACY-SYSCALL-DEPTH-1: `dispatch_yield` (the Yield arm, rewritten without the curated-panicking `VecDeque::remove`) gives exactly the queue the old
    /// `position` + `remove` + `push_back` gave: the first match goes last, everyone else keeps their place; a caller that is not queued changes nothing; an empty queue stays empty.
    #[test]
    fn yield_moves_the_first_match_to_the_back_exactly_as_remove_and_push_back_did() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        for (queue, caller) in [(vec![1u64, 2, 3, 4], 1u64), (vec![1, 2, 3, 4], 3), (vec![1, 2, 3, 4], 4), (vec![1, 2, 3, 4], 9), (vec![7], 7), (vec![], 5), (vec![1, 2, 3, 2], 2)] {
            // the reference: the old arm, written out
            let mut want: alloc::collections::VecDeque<u64> = queue.iter().copied().collect();
            if let Some(id) = want.iter().position(|&x| x == caller).and_then(|pos| want.remove(pos)) {
                want.push_back(id);
            }
            k.run_queue = queue.iter().copied().collect();
            assert_eq!(k.dispatch_yield(caller), SysResult::Ok(0));
            assert_eq!(k.run_queue, want, "yield({caller}) on {queue:?}");
        }
    }
}

/// F29 WCET-SCHED: whether a window the schedule scan reached is one the install refuses (a zero-tick window, or a window naming root `0`, the parked "nowhere" root). A plain match, no
/// closure: the analyser costs a closure by its source ordinal, and two scans in one function (one behind a plant) left the ordinals unresolvable.
#[inline]
fn window_invalid(w: Option<&Window>) -> bool {
    match w {
        Some(w) => w.ticks == 0 || w.partition == 0,
        None => false,
    }
}

/// **CAP-REUSE-1: the sealed syscall gate verifies through the same liveness net as every other check** (`Kernel::cap_verify`). `synthyrion_abi::authorize_sealed` takes any `CapVerifier`; handing it the epoch table
/// alone would have let a `Dead` capability of an earlier life through the one door a hostile caller uses.
struct LiveVerifier<'a>(&'a Kernel);

impl synthyrion_capauth::CapVerifier for LiveVerifier<'_> {
    fn verify_cap(&self, cap: &synthyrion_capauth::SealedCap) -> bool {
        self.0.cap_verify(cap)
    }
}

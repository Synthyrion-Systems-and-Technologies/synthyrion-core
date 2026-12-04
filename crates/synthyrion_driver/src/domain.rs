// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Driver DOMAINS: the policy half of the ring-3 driver host** (MICROKERNEL-REAL-1, lane KERNEL-FINISH, 2026-10-18).
//!
//! A *domain* is one driver running as its own CPU-ring-3 program in its own page tables. The mechanism (page tables, `iretq`, the
//! trap hooks) is `unsafe` and lives in the boot paths' `domain.rs`. THIS file is everything that decides, in safe Rust that the host tests
//! can drive both ways:
//!
//! * [`DSys`] -- the driver-domain syscall numbers (the stable surface a driver program is written against);
//! * [`Refusal`] -- every way the kernel says no, each with a stable name that goes on the serial line (`DOM-REFUSED <name>`);
//! * [`DomainHost`] -- who holds which grant (it wraps [`DriverRegistry`]), the config-space and DMA-window decisions, and the lifecycle
//!   (start, fault, kill, restart under a budget) of up to [`MAX_DOMAINS`] domains;
//! * [`MsgRing`] -- the bounded, drop-counting IPC ring between a domain and its client.
//!
//! The mechanism asks this module *before* it acts. A refusal is the default: no grant, no access.

use crate::{pci_cfg_check, AccessDenied, CfgDenied, DriverId, DriverRegistry, GrantError, Resource, CMD_DRIVER_MASK};

/// Domains the host can hold at once (USB, NIC, storage, net stack... with room).
pub const MAX_DOMAINS: usize = 8;

/// The driver-domain syscalls, issued with `int 0x81` (`rax` = number, `rdi`, `rsi`, `rdx` = arguments; result in `rax`). Append-only.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u64)]
pub enum DSys {
    /// Give the CPU back to the kernel; the domain is resumed on the next slice.
    Yield = 1,
    /// The domain is finished (`rdi` = status). Not restarted unless the status asks for it.
    Exit = 2,
    /// Write `rsi` bytes at `rdi` (inside the domain's own memory) to the kernel log, tagged with the domain name.
    Log = 3,
    /// Read PCI config space: `rdi` = bus<<16 | dev<<8 | func, `rsi` = offset, `rdx` = width (1/2/4). Result: the value, or [`REFUSED`].
    PciRead = 4,
    /// Write PCI config space: arguments as `PciRead` plus `r10` = value. Result 0 or [`REFUSED`].
    PciWrite = 5,
    /// Send a message to an endpoint: `rdi` = endpoint, `rsi` = pointer to 16 bytes. Result 0 or [`REFUSED`].
    IpcSend = 6,
    /// Receive a message: `rdi` = endpoint, `rsi` = pointer to a 16-byte buffer. Result 1 = a message was copied, 0 = none.
    IpcRecv = 7,
    /// Ask whether the buffer `rdi`..`rdi+rsi` lies inside this domain's DMA window. Result 0 = yes, [`REFUSED`] = no (and the refusal is logged).
    DmaCheck = 8,
    /// Pending interrupt lines granted to this domain, as a bit mask (clears what it returns).
    IrqPoll = 9,
    /// Read an I/O port: `rdi` = port, `rsi` = width (1/2/4). Result: the value, or [`REFUSED`]. Only ports inside a `Port` grant this domain holds
    /// (a domain has no `in`/`out`: ring 3, IOPL 0). Added for the RTL8168 domain (MICROKERNEL-REAL-1); numbers 1-9 are unchanged; 10 is the storage lane's `GrantQuery`.
    PortIn = 11,
    /// Write an I/O port: `rdi` = port, `rsi` = width (1/2/4), `rdx` = value. Result 0 or [`REFUSED`]. Same grant rule as `PortIn`.
    PortOut = 12,
    /// Ask the kernel what this domain was granted (DOM-STORAGE, appended): `rdi` = [`GrantKind`], `rsi` = index among that kind's grants, `rdx` = field
    /// (0 = base or id, 1 = length, 2 = flags: bit 0 = a shared window is writable). A PCI function is `bus<<16 | dev<<8 | func`, an IRQ is its line.
    /// Result: the value, or [`REFUSED`] when there is no such grant. A domain asking about itself reveals nothing it does not already hold.
    GrantQuery = 10,
    /// WAIT on this domain's notification (KERNEL-IPC; number 39 of the reserved block in `SYNTHYRION_KERNEL_INTERFACE.md` 2.3). Returns the OR-merged badge word of the interrupt
    /// lines that fired since the last wait (bit n = the n-th line this domain holds a binding for), never 0; with none pending the domain is parked and is not scheduled
    /// until one fires. Acknowledging is part of waiting: the lines that fired are unmasked again when the domain waits, so it must have cleared the device's own interrupt
    /// cause first. [`REFUSED`] when the domain holds no interrupt binding.
    NotifWait = 39,
    /// **Forward ONE call to the kernel's capability gate (F27a U8 R1)** -- for a domain that is a user-level VMM (or any service that holds capabilities). `rdi` = the address, inside
    /// the domain's own memory, of a [`KGATE_BLOCK_BYTES`]-byte call block: seven little-endian words {selector, cptr, depth, arg0, arg1, arg2, arg3} (ABI 2.0: the capability is NAMED by `cptr`
    /// in the domain's own CSpace, never passed as bytes). On return the kernel has written {status, value} over words 0 and 1 of the block and `rax` holds 0; a REFUSED here means the
    /// domain was not GRANTED the gate or the block is not wholly inside its memory. Appended number: 1-12 and 39 are unchanged.
    KernelGate = 40,
}

impl DSys {
    pub fn from_u64(n: u64) -> Option<DSys> {
        Some(match n {
            1 => DSys::Yield,
            2 => DSys::Exit,
            3 => DSys::Log,
            4 => DSys::PciRead,
            5 => DSys::PciWrite,
            6 => DSys::IpcSend,
            7 => DSys::IpcRecv,
            8 => DSys::DmaCheck,
            9 => DSys::IrqPoll,
            11 => DSys::PortIn,
            12 => DSys::PortOut,
            10 => DSys::GrantQuery,
            39 => DSys::NotifWait,
            40 => DSys::KernelGate,
            _ => return None,
        })
    }
}

/// Ports no domain may ever reach, whatever it holds: PCI configuration mechanism #1 (0xCF8..=0xCFF; 0xCF9 is the reset control register), the two 8259s
/// (0x20/0x21, 0xA0/0xA1), the PIT (0x40..=0x43), PS/2 (0x60, 0x64), the speaker/NMI port 0x61, CMOS (0x70/0x71) and COM1/COM2 (0x3F8..=0x3FF, 0x2F8..=0x2FF).
pub const fn port_is_reserved(p: u16) -> bool {
    matches!(p, 0xCF8..=0xCFF | 0x20 | 0x21 | 0xA0 | 0xA1 | 0x40..=0x43 | 0x60 | 0x61 | 0x64 | 0x70 | 0x71 | 0x3F8..=0x3FF | 0x2F8..=0x2FF)
}

/// **Is `[addr, addr + n)` wholly inside the window `[base, base + len)`?** The one rule every access the kernel gate makes on a domain's behalf is judged by (F27a U8 R2): `n` must be
/// non-zero, the range must start at or after `base` and end at or before `base + len`, and none of the sums may overflow.
pub const fn window_contains(base: u64, len: u64, addr: u64, n: u64) -> bool {
    let Some(end) = addr.checked_add(n) else { return false };
    let Some(top) = base.checked_add(len) else { return false };
    // PLANT (`plant_window_noend`): the end of the range is not compared with the end of the window.
    n != 0 && addr >= base && (end <= top || cfg!(feature = "plant_window_noend"))
}

/// The value every refused call returns in `rax`. A real result can never equal it: read results are at most 32 bits.
pub const REFUSED: u64 = u64::MAX;
/// The message length of every IPC ring.
pub const MSG_LEN: usize = 16;
/// Endpoints the hub holds (a domain's send/receive rights are 32-bit masks over them).
pub const MAX_ENDPOINTS: usize = 32;
/// Messages one endpoint's ring holds before it drops and counts.
pub const RING_DEPTH: usize = 64;
/// Shared-memory windows the host can hold.
pub const MAX_SHARED: usize = 8;
/// Device-private configuration registers one domain may be granted write access to (DOM-BCM5720, see [`DomainHost::allow_cfg_write`]).
pub const MAX_CFG_REGS: usize = 4;
/// Bytes of a [`DSys::KernelGate`] call block: selector, cptr, depth and four arguments, seven words.
pub const KGATE_BLOCK_BYTES: u64 = 56;

/// The kinds of grant [`DSys::GrantQuery`] can ask about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u64)]
pub enum GrantKind {
    PciFn = 1,
    Mmio = 2,
    Dma = 3,
    Irq = 4,
    Shared = 5,
}

impl GrantKind {
    pub fn from_u64(n: u64) -> Option<GrantKind> {
        Some(match n {
            1 => GrantKind::PciFn,
            2 => GrantKind::Mmio,
            3 => GrantKind::Dma,
            4 => GrantKind::Irq,
            5 => GrantKind::Shared,
            _ => return None,
        })
    }
}

/// A window of ordinary RAM that SEVERAL domains may map at once (a mailbox or a sector buffer between a driver and its client). Unlike a DMA
/// grant it is held by name by every holder, each READ-ONLY or READ-WRITE; it never overlaps an MMIO or DMA grant, and a domain that does not hold
/// it has no user page there (a touch is a CPU `#PF`). The kernel (ring 0) can always reach it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharedWin {
    pub base: u64,
    pub len: u64,
    /// Bit `d` = domain slot `d` holds the window.
    pub holders: u32,
    /// Bit `d` = domain slot `d` may also WRITE it.
    pub writers: u32,
}

fn overlap(a: u64, alen: u64, b: u64, blen: u64) -> bool {
    if alen == 0 || blen == 0 {
        return false;
    }
    let (a, alen, b, blen) = (a as u128, alen as u128, b as u128, blen as u128);
    a < b + blen && b < a + alen
}

/// Every way the kernel refuses a domain. The label is the word on the serial line; the proofs grep for it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal {
    /// The domain id names no domain.
    UnknownDomain,
    /// The syscall number is not one of [`DSys`].
    BadSyscall,
    /// The PCI function is not granted to this domain.
    PciFnNotGranted,
    /// The PCI function is granted to a DIFFERENT domain.
    PciFnOwnedByAnother,
    /// The function is granted but the register policy refuses this access (a BAR write, a command bit that is not the driver's, ...).
    PciRegister(CfgDenied),
    /// The buffer is not inside any DMA window this domain holds.
    DmaOutsideWindow,
    /// The buffer is inside a window another domain holds.
    DmaOwnedByAnother,
    /// The endpoint is not one this domain may use (or does not exist).
    EndpointNotGranted,
    /// The ring is full: the message was counted as dropped.
    IpcFull,
    /// A pointer argument does not lie wholly inside the domain's own user memory.
    PointerOutsideDomain,
    /// The I/O port access is not inside any `Port` grant (the kernel never touches the port).
    PortNotGranted,
    /// The port lies in a range another domain holds.
    PortOwnedByAnother,
    /// The port width is not 1, 2 or 4, or the access runs past port 0xFFFF.
    PortBadAccess,
    /// The port is one a domain may NEVER reach whatever it was granted: the PCI configuration mechanism (0xCF8..0xCFF, which would bypass the
    /// per-function check and holds the reset register 0xCF9), the interrupt controllers, the timer, the keyboard controller, the CMOS/RTC and the
    /// kernel's own serial port. A grant that covers one of these is a host bug and is refused anyway.
    PortReserved,
    /// The range is not inside any shared window this domain holds (DOM-STORAGE).
    SharedNotHeld,
    /// The range is inside a shared window this domain holds READ-ONLY, and the access writes.
    SharedReadOnly,
    /// The domain was not granted the kernel's capability gate ([`DSys::KernelGate`]).
    KernelGateNotGranted,
}

impl Refusal {
    pub fn label(self) -> &'static str {
        match self {
            Refusal::UnknownDomain => "unknown-domain",
            Refusal::BadSyscall => "bad-syscall",
            Refusal::PciFnNotGranted => "pci-fn-not-granted",
            Refusal::PciFnOwnedByAnother => "pci-fn-owned-by-another-domain",
            Refusal::PciRegister(c) => c.label(),
            Refusal::DmaOutsideWindow => "dma-outside-window",
            Refusal::DmaOwnedByAnother => "dma-owned-by-another-domain",
            Refusal::EndpointNotGranted => "endpoint-not-granted",
            Refusal::IpcFull => "ipc-ring-full",
            Refusal::PointerOutsideDomain => "pointer-outside-domain",
            Refusal::PortNotGranted => "port-not-granted",
            Refusal::PortOwnedByAnother => "port-owned-by-another-domain",
            Refusal::PortBadAccess => "port-bad-access",
            Refusal::PortReserved => "port-reserved",
            Refusal::SharedNotHeld => "shared-window-not-granted",
            Refusal::SharedReadOnly => "shared-window-read-only",
            Refusal::KernelGateNotGranted => "kernel-gate-not-granted",
        }
    }
}

/// The life of one domain.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DomState {
    /// No domain in this slot.
    Empty,
    /// Created, memory laid out, not yet entered.
    Ready,
    /// Entered at least once and not stopped.
    Running,
    /// Stopped by a CPU fault at CPL 3 (a page fault outside its pages, a privileged instruction, ...).
    Faulted,
    /// Stopped by the kernel on request (an operator, a watchdog).
    Killed,
    /// Finished by itself (`Exit`).
    Exited,
    /// Stopped for good: the restart budget is spent.
    Dead,
}

/// How a stop happened, as recorded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StopKind {
    Fault { vector: u64, cr2: u64, rip: u64 },
    Kill,
    Exit(u64),
    /// The domain used its whole slice without yielding too many times in a row (a hang).
    Hung,
}

/// One slot of the host: name, registry id, lifecycle counters, endpoint rights.
#[derive(Clone, Copy, Debug)]
pub struct DomainInfo {
    pub name: &'static str,
    pub id: DriverId,
    pub state: DomState,
    /// Times the domain has been entered from a fresh image (1 on the first start).
    pub starts: u32,
    pub faults: u32,
    pub kills: u32,
    pub refusals: u32,
    pub last_stop: Option<StopKind>,
    /// Endpoint mask this domain may send to / receive from (bit n = endpoint n).
    pub send_eps: u32,
    pub recv_eps: u32,
    /// Restarts still allowed.
    pub restart_budget: u32,
    /// The domain may forward calls to the kernel's capability gate ([`DSys::KernelGate`]). Off by default; taken away by [`DomainHost::retire`].
    pub kernel_gate: bool,
}

/// The host policy: one registry, [`MAX_DOMAINS`] slots.
pub struct DomainHost {
    reg: DriverRegistry,
    slots: [Option<DomainInfo>; MAX_DOMAINS],
    shared: [Option<SharedWin>; MAX_SHARED],
    /// One ring per endpoint: a domain sends where it holds the send right and receives where it holds the receive right; the kernel reads and
    /// writes any of them (it is ring 0).
    ipc: [MsgRing<RING_DEPTH>; MAX_ENDPOINTS],
    /// Device-private config registers each domain may WRITE on its granted function, as `(offset, width)` (DOM-BCM5720). Empty by default: the only writes
    /// [`pci_cfg_check`] permits are then the command register and the interrupt-line byte.
    cfg_regs: [[Option<(u16, u8)>; MAX_CFG_REGS]; MAX_DOMAINS],
    /// A test-only switch: when set, every `authorize` question is answered "yes". It exists so the proofs can show the REFUSALS are what stop
    /// the planted accesses (the proofs build with it set and must go RED). Never set in a shipped build.
    plant_permit_all: bool,
    /// A test-only switch: the kernel-gate grant is not consulted ([`DomainHost::check_kernel_gate`]).
    plant_kgate_nogrant: bool,
}

impl Default for DomainHost {
    fn default() -> Self {
        Self::new()
    }
}

impl DomainHost {
    /// `const` so a host can be a `static` initial value (a UEFI boot path copies it into place from read-only data; building it with a call puts about 50 KB of rings on the CALLER'S stack
    /// frame when the call is inlined -- measured: `efi_main` 22,776 B -> 73,624 B).
    pub const fn new() -> Self {
        DomainHost { reg: DriverRegistry::new(), slots: [const { None }; MAX_DOMAINS], shared: [const { None }; MAX_SHARED], ipc: [const { MsgRing::new() }; MAX_ENDPOINTS], cfg_regs: [[const { None }; MAX_CFG_REGS]; MAX_DOMAINS], plant_permit_all: false, plant_kgate_nogrant: false }
    }

    /// PLANT: the kernel-gate grant is not consulted (see the field).
    pub fn plant_kgate_nogrant(&mut self) {
        self.plant_kgate_nogrant = true;
    }

    /// PLANT: permit everything (see the field). The host tests and the QEMU proof call this and require the planted access to succeed.
    pub fn plant_permit_all(&mut self) {
        self.plant_permit_all = true;
    }

    /// Create a domain slot. `restart_budget` = restarts allowed after a fault or kill. Returns the slot index.
    pub fn create(&mut self, name: &'static str, restart_budget: u32) -> Option<usize> {
        let i = self.slots.iter().position(|s| s.is_none())?;
        let id = self.reg.register(name);
        self.slots[i] = Some(DomainInfo {
            name,
            id,
            state: DomState::Ready,
            starts: 0,
            faults: 0,
            kills: 0,
            refusals: 0,
            last_stop: None,
            send_eps: 0,
            recv_eps: 0,
            restart_budget,
            kernel_gate: false,
        });
        Some(i)
    }

    pub fn info(&self, d: usize) -> Option<&DomainInfo> {
        self.slots.get(d).and_then(|s| s.as_ref())
    }

    fn info_mut(&mut self, d: usize) -> Result<&mut DomainInfo, Refusal> {
        self.slots.get_mut(d).and_then(|s| s.as_mut()).ok_or(Refusal::UnknownDomain)
    }

    pub fn registry(&self) -> &DriverRegistry {
        &self.reg
    }

    /// Grant a hardware resource to a domain (conflicts with another domain's grant are refused by the registry).
    pub fn grant(&mut self, d: usize, r: Resource) -> Result<(), GrantError> {
        let id = self.info(d).ok_or(GrantError::UnknownDriver)?.id;
        // An MMIO or DMA grant never overlaps a shared window (the RAM would be both a device's and a mailbox).
        if let Resource::Mmio { base, len } | Resource::Dma { base, len } = r {
            if self.shared.iter().flatten().any(|w| overlap(w.base, w.len, base, len)) {
                return Err(GrantError::Conflict);
            }
        }
        self.reg.grant(id, r)
    }

    /// Create a shared window. Refused (`Conflict`) when it overlaps another shared window or any MMIO/DMA grant of any domain, or is empty.
    pub fn create_shared(&mut self, base: u64, len: u64) -> Result<usize, GrantError> {
        if len == 0 || self.shared.iter().flatten().any(|w| overlap(w.base, w.len, base, len)) {
            return Err(GrantError::Conflict);
        }
        let probe = Resource::Dma { base, len };
        if self.reg.all_grants().iter().any(|g| g.resource.conflicts_with(&probe)) {
            return Err(GrantError::Conflict);
        }
        let i = self.shared.iter().position(|w| w.is_none()).ok_or(GrantError::Conflict)?;
        self.shared[i] = Some(SharedWin { base, len, holders: 0, writers: 0 });
        Ok(i)
    }

    /// Let domain `d` hold shared window `win` (read-only unless `writable`).
    pub fn grant_shared(&mut self, d: usize, win: usize, writable: bool) -> Result<(), GrantError> {
        self.info(d).ok_or(GrantError::UnknownDriver)?;
        let w = self.shared.get_mut(win).and_then(|w| w.as_mut()).ok_or(GrantError::UnknownDriver)?;
        w.holders |= 1 << d;
        if writable {
            w.writers |= 1 << d;
        }
        Ok(())
    }

    pub fn shared_window(&self, win: usize) -> Option<SharedWin> {
        self.shared.get(win).copied().flatten()
    }

    /// The windows domain `d` holds, with whether it may write each (for building its page tables).
    pub fn shared_of(&self, d: usize) -> impl Iterator<Item = (SharedWin, bool)> + '_ {
        self.shared.iter().flatten().filter(move |w| (w.holders >> d) & 1 == 1).map(move |w| (*w, (w.writers >> d) & 1 == 1))
    }

    /// Is `[addr, addr+len)` wholly inside a shared window domain `d` holds (and, for a write, may write)?
    pub fn check_shared(&mut self, d: usize, addr: u64, len: u64, write: bool) -> Result<(), Refusal> {
        self.info(d).ok_or(Refusal::UnknownDomain)?;
        let end = addr as u128 + len as u128;
        let mut readonly = false;
        for (w, can_write) in self.shared_of(d) {
            if len != 0 && addr >= w.base && end <= w.base as u128 + w.len as u128 {
                if write && !can_write {
                    readonly = true;
                    continue;
                }
                return Ok(());
            }
        }
        if self.plant_permit_all {
            return Ok(());
        }
        Err(self.refuse(d, if readonly { Refusal::SharedReadOnly } else { Refusal::SharedNotHeld }))
    }

    /// What `d` was granted, for [`DSys::GrantQuery`]: the `index`th grant of `kind`, field 0 = base/id, 1 = length, 2 = flags.
    pub fn grant_query(&self, d: usize, kind: GrantKind, index: usize, field: u64) -> Option<u64> {
        let id = self.info(d)?.id;
        if kind == GrantKind::Shared {
            let (w, can_write) = self.shared_of(d).nth(index)?;
            return Some(match field {
                0 => w.base,
                1 => w.len,
                _ => can_write as u64,
            });
        }
        let grants = self.reg.grants_of(id);
        let g = grants
            .into_iter()
            .filter(|g| matches!((kind, g), (GrantKind::PciFn, Resource::PciFn { .. }) | (GrantKind::Mmio, Resource::Mmio { .. }) | (GrantKind::Dma, Resource::Dma { .. }) | (GrantKind::Irq, Resource::Irq(_))))
            .nth(index)?;
        Some(match (g, field) {
            (Resource::PciFn { bus, dev, func }, _) => (u64::from(*bus) << 16) | (u64::from(*dev) << 8) | u64::from(*func),
            (Resource::Mmio { base, .. } | Resource::Dma { base, .. }, 0) => *base,
            (Resource::Mmio { len, .. } | Resource::Dma { len, .. }, 1) => *len,
            (Resource::Irq(l), _) => u64::from(*l),
            _ => 0,
        })
    }

    // ---- IPC (one ring per endpoint) -----------------------------------------------------------------------------------------------------

    /// Domain `d` sends a 16-byte message to `endpoint` (it must hold the send right). A full ring drops the message and counts it.
    pub fn ipc_send(&mut self, d: usize, endpoint: u32, msg: &[u8; MSG_LEN]) -> Result<(), Refusal> {
        self.check_endpoint(d, endpoint, true)?;
        let ep = endpoint as usize;
        if ep >= MAX_ENDPOINTS {
            return Err(self.refuse(d, Refusal::EndpointNotGranted));
        }
        self.ipc[ep].send(msg).map_err(|e| self.refuse(d, e))
    }

    /// Domain `d` takes the next message from `endpoint` (it must hold the receive right). `Ok(None)` = nothing waiting.
    pub fn ipc_recv(&mut self, d: usize, endpoint: u32) -> Result<Option<[u8; MSG_LEN]>, Refusal> {
        self.check_endpoint(d, endpoint, false)?;
        let ep = endpoint as usize;
        if ep >= MAX_ENDPOINTS {
            return Err(self.refuse(d, Refusal::EndpointNotGranted));
        }
        Ok(self.ipc[ep].recv())
    }

    /// The kernel (ring 0) sends to any endpoint.
    pub fn kernel_send(&mut self, endpoint: u32, msg: &[u8; MSG_LEN]) -> Result<(), Refusal> {
        self.ipc.get_mut(endpoint as usize).ok_or(Refusal::EndpointNotGranted)?.send(msg)
    }

    /// The kernel takes the next message from any endpoint.
    pub fn kernel_recv(&mut self, endpoint: u32) -> Option<[u8; MSG_LEN]> {
        self.ipc.get_mut(endpoint as usize)?.recv()
    }

    /// `(sent, dropped, queued)` for an endpoint.
    pub fn ipc_stats(&self, endpoint: u32) -> (u64, u64, usize) {
        self.ipc.get(endpoint as usize).map(|r| (r.sent, r.dropped, r.len())).unwrap_or((0, 0, 0))
    }

    /// A (re)started domain begins with empty request queues: every ring it may RECEIVE from is cleared (the requests it had not answered are
    /// lost, and their clients retry; the counters survive).
    pub fn ipc_reset_recv(&mut self, d: usize) {
        let Some(i) = self.info(d) else { return };
        let mask = i.recv_eps;
        for (n, r) in self.ipc.iter_mut().enumerate() {
            if (mask >> n) & 1 == 1 {
                r.clear();
            }
        }
    }

    /// Let a domain use endpoints (`send`/`recv` are masks).
    pub fn grant_endpoints(&mut self, d: usize, send: u32, recv: u32) -> Result<(), Refusal> {
        let i = self.info_mut(d)?;
        i.send_eps |= send;
        i.recv_eps |= recv;
        Ok(())
    }

    /// Let domain `d` WRITE one device-private configuration register of its granted function (DOM-BCM5720: the BCM5720's Misc Host Control dword at `0x68`, which the
    /// controller's own reset procedure programs through configuration cycles because BAR0 does not decode during the reset). Refused (`Conflict`) for anything in the
    /// 64-byte standard header (BARs, ROM, command, status, capability pointer, interrupt line: those have their own rules in [`pci_cfg_check`] and are never granted
    /// here), for an offset past the 256-byte legacy space, a bad width or an unaligned offset, and when the domain's table is full. The grant does not widen
    /// [`Resource::PciFn`]: the write is still judged against the function the domain holds.
    pub fn allow_cfg_write(&mut self, d: usize, offset: u16, width: u8) -> Result<(), GrantError> {
        self.info(d).ok_or(GrantError::UnknownDriver)?;
        if !matches!(width, 1 | 2 | 4) || !offset.is_multiple_of(u16::from(width)) || offset < 0x40 || u32::from(offset) + u32::from(width) > 0x100 {
            return Err(GrantError::Conflict);
        }
        let row = &mut self.cfg_regs[d];
        if row.iter().flatten().any(|&(o, w)| o == offset && w == width) {
            return Ok(());
        }
        let slot = row.iter_mut().find(|s| s.is_none()).ok_or(GrantError::Conflict)?;
        *slot = Some((offset, width));
        Ok(())
    }

    fn cfg_write_granted(&self, d: usize, offset: u16, width: u8) -> bool {
        self.cfg_regs.get(d).is_some_and(|row| row.iter().flatten().any(|&(o, w)| o == offset && w == width))
    }

    fn refuse(&mut self, d: usize, r: Refusal) -> Refusal {
        if let Ok(i) = self.info_mut(d) {
            i.refusals += 1;
        }
        r
    }

    /// May domain `d` touch config space of `bus:dev.func` at `offset`/`width` (a write of `value` when `is_write`)?
    #[allow(clippy::too_many_arguments)] // arguments mirror the seL4 operation's own parameter list; a parameter struct would only rename them
    pub fn check_pci(&mut self, d: usize, bus: u8, dev: u8, func: u8, offset: u16, width: u8, is_write: bool, value: u32) -> Result<(), Refusal> {
        let id = self.info(d).ok_or(Refusal::UnknownDomain)?.id;
        if !self.plant_permit_all {
            match self.reg.authorize(id, Resource::PciFn { bus, dev, func }) {
                Ok(()) => {}
                Err(AccessDenied::WrongDriver) => return Err(self.refuse(d, Refusal::PciFnOwnedByAnother)),
                Err(_) => return Err(self.refuse(d, Refusal::PciFnNotGranted)),
            }
            if let Err(c) = pci_cfg_check(offset, width, is_write, value) {
                // a device-private register granted to this domain BY NAME is the one thing that turns "write outside the command register" into a yes
                if !(c == CfgDenied::WriteOutsideCommand && is_write && self.cfg_write_granted(d, offset, width)) {
                    return Err(self.refuse(d, Refusal::PciRegister(c)));
                }
            }
        }
        Ok(())
    }

    /// Is `[addr, addr+len)` (physical) wholly inside a DMA window held by domain `d`? This is the CPU-side and mediated-side answer; the DEVICE side
    /// is bounded only where an IOMMU is programmed from the same grants (the boot path says which).
    pub fn check_dma(&mut self, d: usize, addr: u64, len: u64) -> Result<(), Refusal> {
        let id = self.info(d).ok_or(Refusal::UnknownDomain)?.id;
        if !self.plant_permit_all {
            match self.reg.authorize(id, Resource::Dma { base: addr, len }) {
                Ok(()) => {}
                Err(AccessDenied::WrongDriver) => return Err(self.refuse(d, Refusal::DmaOwnedByAnother)),
                Err(_) => return Err(self.refuse(d, Refusal::DmaOutsideWindow)),
            }
        }
        Ok(())
    }

    /// May domain `d` read (`write` false) or write the I/O port range `[port, port+width)`? A domain has no `in`/`out` instruction: the kernel performs the
    /// access on its behalf ONLY when this says yes. Refused, in this order: a bad width or an access past port 0xFFFF; a port in [`port_is_reserved`];
    /// a range no domain holds; a range another domain holds.
    pub fn check_port(&mut self, d: usize, port: u64, width: u8, write: bool) -> Result<(), Refusal> {
        let _ = write; // reads and writes are one grant; the direction is kept for the log and for a later read-only grant kind
        let id = self.info(d).ok_or(Refusal::UnknownDomain)?.id;
        if !matches!(width, 1 | 2 | 4) || port.checked_add(u64::from(width)).is_none_or(|e| e > 0x1_0000) {
            return Err(self.refuse(d, Refusal::PortBadAccess));
        }
        // The reserved list is judged FIRST and also under the permissive plant: a reserved port is never a domain's, so the plant must not open it.
        if (0..u64::from(width)).any(|k| port_is_reserved((port + k) as u16)) {
            return Err(self.refuse(d, Refusal::PortReserved));
        }
        if !self.plant_permit_all {
            match self.reg.authorize(id, Resource::Port { base: port as u16, len: u16::from(width) }) {
                Ok(()) => {}
                Err(AccessDenied::WrongDriver) => return Err(self.refuse(d, Refusal::PortOwnedByAnother)),
                Err(_) => return Err(self.refuse(d, Refusal::PortNotGranted)),
            }
        }
        Ok(())
    }

    /// May domain `d` send to / receive from `endpoint`?
    pub fn check_endpoint(&mut self, d: usize, endpoint: u32, send: bool) -> Result<(), Refusal> {
        let i = *self.info(d).ok_or(Refusal::UnknownDomain)?;
        let mask = if send { i.send_eps } else { i.recv_eps };
        if endpoint >= 32 || (mask >> endpoint) & 1 == 0 {
            if self.plant_permit_all {
                return Ok(());
            }
            return Err(self.refuse(d, Refusal::EndpointNotGranted));
        }
        Ok(())
    }

    /// Grant domain `d` the kernel's capability gate: it may forward calls through [`DSys::KernelGate`]. What the calls can DO is decided by the capabilities in the CSpace
    /// of the kernel task the host attaches to the domain, not here.
    pub fn grant_kernel_gate(&mut self, d: usize) -> Result<(), GrantError> {
        match self.slots.get_mut(d) {
            Some(Some(i)) if i.state != DomState::Dead => {
                i.kernel_gate = true;
                Ok(())
            }
            _ => Err(GrantError::UnknownDriver),
        }
    }

    /// May domain `d` forward the call block at `ptr` (inside its memory `[base, base + size)`)? It must hold the grant, and the whole [`KGATE_BLOCK_BYTES`] block must be its own memory
    /// (the kernel reads the call from it and writes the answer into it).
    pub fn check_kernel_gate(&mut self, d: usize, ptr: u64, base: u64, size: u64) -> Result<(), Refusal> {
        let held = self.info(d).ok_or(Refusal::UnknownDomain)?.kernel_gate;
        if !held && !self.plant_kgate_nogrant && !self.plant_permit_all {
            return Err(self.refuse(d, Refusal::KernelGateNotGranted));
        }
        self.check_user_range(d, ptr, KGATE_BLOCK_BYTES, base, size)
    }

    /// Is the user pointer range `[ptr, ptr+len)` wholly inside `[base, base+size)` (the domain's own memory)?
    pub fn check_user_range(&mut self, d: usize, ptr: u64, len: u64, base: u64, size: u64) -> Result<(), Refusal> {
        let end = (ptr as u128) + (len as u128);
        if len == 0 || ptr < base || end > (base as u128) + (size as u128) {
            if self.plant_permit_all {
                return Ok(());
            }
            return Err(self.refuse(d, Refusal::PointerOutsideDomain));
        }
        Ok(())
    }

    /// The command-register value the kernel actually writes for a domain's command write: the platform's bits are kept, the driver's three
    /// (I/O, memory, bus-master) and INTx-disable are the driver's.
    pub fn merge_command(old: u16, driver_value: u16) -> u16 {
        (old & !(CMD_DRIVER_MASK as u16)) | (driver_value & (CMD_DRIVER_MASK as u16))
    }

    // ---- lifecycle ------------------------------------------------------------------------------------------------------------------------

    /// The domain is being entered from a fresh image.
    pub fn mark_started(&mut self, d: usize) -> Result<(), Refusal> {
        let i = self.info_mut(d)?;
        i.starts += 1;
        i.state = DomState::Running;
        Ok(())
    }

    /// Record a stop. Faults and kills consume restart budget decisions in [`Self::may_restart`]; the registry grants are KEPT (they are the
    /// domain's configuration, re-applied to the fresh address space) -- except when the budget is spent, which revokes them.
    pub fn mark_stopped(&mut self, d: usize, how: StopKind) -> Result<DomState, Refusal> {
        let i = self.info_mut(d)?;
        i.last_stop = Some(how);
        i.state = match how {
            StopKind::Fault { .. } => {
                i.faults += 1;
                DomState::Faulted
            }
            StopKind::Kill | StopKind::Hung => {
                i.kills += 1;
                DomState::Killed
            }
            StopKind::Exit(_) => DomState::Exited,
        };
        Ok(i.state)
    }

    /// May a stopped domain be started again? Spends one unit of budget when it answers yes. An `Exited` domain is not restarted (it asked to
    /// stop); a `Dead` one never is.
    pub fn may_restart(&mut self, d: usize) -> bool {
        let Ok(i) = self.info_mut(d) else { return false };
        match i.state {
            DomState::Faulted | DomState::Killed => {
                if i.restart_budget == 0 {
                    i.state = DomState::Dead;
                    false
                } else {
                    i.restart_budget -= 1;
                    i.state = DomState::Ready;
                    true
                }
            }
            _ => false,
        }
    }

    /// Take every grant away from a domain (the budget is spent, or the operator retired it).
    pub fn retire(&mut self, d: usize) {
        if let Some(Some(i)) = self.slots.get_mut(d) {
            let id = i.id;
            i.state = DomState::Dead;
            i.kernel_gate = false;
            self.reg.revoke_all(id);
        }
    }
}

/// A bounded ring of fixed-size messages, the IPC channel between one producer and one consumer. A full ring DROPS the new message and counts it:
/// a driver that outruns its client must not block, and the loss must be visible.
pub struct MsgRing<const N: usize> {
    buf: [[u8; MSG_LEN]; N],
    head: usize,
    tail: usize,
    len: usize,
    pub sent: u64,
    pub dropped: u64,
}

impl<const N: usize> Default for MsgRing<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> MsgRing<N> {
    pub const fn new() -> Self {
        MsgRing { buf: [[0; MSG_LEN]; N], head: 0, tail: 0, len: 0, sent: 0, dropped: 0 }
    }

    pub fn send(&mut self, msg: &[u8; MSG_LEN]) -> Result<(), Refusal> {
        if self.len == N {
            self.dropped += 1;
            return Err(Refusal::IpcFull);
        }
        self.buf[self.tail] = *msg;
        self.tail = (self.tail + 1) % N;
        self.len += 1;
        self.sent += 1;
        Ok(())
    }

    pub fn recv(&mut self) -> Option<[u8; MSG_LEN]> {
        if self.len == 0 {
            return None;
        }
        let m = self.buf[self.head];
        self.head = (self.head + 1) % N;
        self.len -= 1;
        Some(m)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Forget everything queued (a restarted domain starts from an empty ring; the counters survive).
    pub fn clear(&mut self) {
        self.head = 0;
        self.tail = 0;
        self.len = 0;
    }
}

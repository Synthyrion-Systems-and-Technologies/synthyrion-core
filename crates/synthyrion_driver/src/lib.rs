// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — userspace driver framework (`synthyrion_driver`).
//!
//! The DATA + POLICY for handing hardware resources to userspace drivers. A driver never touches
//! hardware directly; it is *granted* a resource (an MMIO window, a port range, or an IRQ line), and the
//! registry guarantees the ISOLATION PROPERTY: no two drivers ever hold overlapping resources. The actual
//! MMIO/port access is `unsafe` and lives in `synthyrion_hal`, NOT here — this crate is pure, safe Rust that
//! decides *who is allowed to touch what*.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

/// MICROKERNEL-REAL-1: the driver-domain host policy (lifecycle, refusals by name, the IPC ring, the `int 0x81` syscall numbers).
pub mod crumblog;
pub mod devdma;
pub mod domain;
pub mod legsup;
pub mod nicbox;
pub mod nicpair;

/// A hardware resource a driver can be granted. Different kinds never conflict with one another — only
/// two windows of the SAME kind can collide.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resource {
    /// A memory-mapped I/O window: `len` bytes starting at physical address `base`.
    Mmio { base: u64, len: u64 },
    /// A legacy port-I/O range: `len` ports starting at port `base`.
    Port { base: u16, len: u16 },
    /// A single interrupt request line.
    Irq(u8),
    /// A DMA arena: `len` bytes of RAM at physical address `base`, which a device will read and write
    /// directly and which the driver may therefore access without a syscall per byte.
    ///
    /// **This variant is not an MMIO window with a different name, and conflating them would be an
    /// authority bug rather than a naming one.** An [`Mmio`](Resource::Mmio) grant is a device's
    /// REGISTERS: writing it commands hardware, and — per the MSI-X finding — writing the wrong page of
    /// it re-points an interrupt. A `Dma` grant is RAM: writing it commands nothing, but a device
    /// following an address out of it can reach anywhere the platform lets it. So they must never
    /// authorise one another at access time, which the `_ => false` arm of
    /// [`contains`](Resource::contains) guarantees, while they MUST still exclude one another at grant
    /// time, because they name ranges of the same single physical address space — see
    /// [`conflicts_with`](Resource::conflicts_with).
    ///
    /// **What holding this does NOT mean.** Nothing in this crate, and nothing in `synthyrion_hal`, bounds
    /// what the DEVICE does. A `Dma` grant bounds the DRIVER's own reach — enforced by the page tables
    /// on the CPU side, and by [`DriverRegistry::authorize`] on the mediated side. Bounding the device
    /// needs an IOMMU; `iommu::Iommu::bind` binds a domain to a device id and has no VT-d wiring behind
    /// it. Treat this grant as **software-bounded on the device side, hardware-enforced on the CPU
    /// side**, and say so wherever it is reported.
    Dma { base: u64, len: u64 },
    /// **The PCI configuration space of ONE function** — `bus:device.function` and nothing else
    /// (KERN-STEP-4 class 2, 2026-10-13). A driver granted `PciFn { bus: 0, dev: 3, func: 0 }` may read
    /// that function's config space and make the few writes [`pci_cfg_check`] permits; it can reach no
    /// other function's registers, and — because the BARs are writes the policy refuses — it cannot
    /// move its own device's windows around either.
    ///
    /// This is not an `Mmio`/`Port` grant under another name: the config mechanisms are two shared
    /// ports (`0xCF8`/`0xCFC`) and one shared ECAM region, so a port or MMIO grant covering them would
    /// hand over EVERY function on the bus, which is the very hole this kind exists to close.
    PciFn { bus: u8, dev: u8, func: u8 },
}

/// True iff two half-open ranges `[a, a+alen)` and `[b, b+blen)` overlap. A zero-length range occupies no
/// space and so overlaps nothing.
///
/// Arithmetic is done in `u128`, not with `saturating_add`. Saturation was the original spelling and it
/// is WRONG at the top of the address space in a way that only bites once a resource kind has 64-bit
/// bases: `saturating_add` maps every end at or past `2^64` onto `u64::MAX`, so a range that WRAPS
/// compares equal to one that stops exactly at the top. Widening makes `2^64` and `2^64 + 1` different
/// numbers again, which is the only way the comparison can tell "the last byte of RAM" from "one byte
/// past it". See the sibling note on [`range_contains`], where the same bug was the one that showed.
fn ranges_overlap(a: u64, alen: u64, b: u64, blen: u64) -> bool {
    if alen == 0 || blen == 0 {
        return false;
    }
    let (a, alen, b, blen) = (a as u128, alen as u128, b as u128, blen as u128);
    // overlap <=> a < b+blen AND b < a+alen
    a < b + blen && b < a + alen
}

/// True iff the half-open range `[b, b+blen)` lies WHOLLY inside `[a, a+alen)`.
///
/// Deliberately not `!ranges_overlap`. Overlap is the GRANT-time question ("may two drivers both hold
/// this?"); containment is the ACCESS-time question ("does this grant cover this one access?"), and an
/// access that merely *touches* a grant must be refused, not allowed — the classic off-by-one that lets a
/// driver granted `[0x3F8, 0x400)` reach 0x400 with a 2-byte access starting at 0x3FF. A zero-length
/// access is not an access and is contained by nothing.
/// A DEFECT THIS FUNCTION HAD, found by the first DMA test that put a grant at the top of the address
/// space, and worth stating because the old spelling looked like the careful one. `saturating_add`
/// collapses every end at or past `2^64` to `u64::MAX`, so for a grant of the top 4 KiB
/// (`base = u64::MAX - 0xFFF`, `len = 0x1000`, end = `2^64`) an access at `base = u64::MAX, len = 2` —
/// which reaches `2^64 + 1` and therefore WRAPS out of the grant — saturated to the same `u64::MAX` and
/// was authorised. The bug was latent for `Mmio` from the day it was written and unreachable for `Port`,
/// whose `u16` bases cannot get near the top when widened. `u128` arithmetic fixes it by keeping the two
/// ends distinct numbers; there is no saturation to hide behind.
fn range_contains(a: u64, alen: u64, b: u64, blen: u64) -> bool {
    if blen == 0 {
        return false;
    }
    let (a, alen, b, blen) = (a as u128, alen as u128, b as u128, blen as u128);
    b >= a && b + blen <= a + alen
}

impl Resource {
    /// True iff `self` (a GRANT) wholly covers `access` (a single hardware access). Different kinds
    /// never cover one another — an MMIO grant authorises no port, and no grant of any kind authorises
    /// an IRQ but the very same line.
    ///
    /// This is the question [`DriverRegistry::authorize`] asks on every mediated access, and it is a
    /// different question from [`conflicts_with`](Resource::conflicts_with): see [`range_contains`].
    pub fn contains(&self, access: &Resource) -> bool {
        match (self, access) {
            (Resource::Mmio { base: a, len: al }, Resource::Mmio { base: b, len: bl }) => {
                range_contains(*a, *al, *b, *bl)
            }
            (Resource::Port { base: a, len: al }, Resource::Port { base: b, len: bl }) => {
                range_contains(*a as u64, *al as u64, *b as u64, *bl as u64)
            }
            (Resource::Irq(a), Resource::Irq(b)) => a == b,
            (Resource::Dma { base: a, len: al }, Resource::Dma { base: b, len: bl }) => {
                range_contains(*a, *al, *b, *bl)
            }
            // One function is one function: equality, never a range. Device 3 does not cover device
            // 4, and a function does not cover its siblings.
            (a @ Resource::PciFn { .. }, b @ Resource::PciFn { .. }) => a == b,
            _ => false,
        }
    }

    /// True if `self` and `other` cannot be held by two different drivers at once: two MMIO ranges that
    /// overlap, two port ranges that overlap, two DMA arenas that overlap, an MMIO window overlapping a
    /// DMA arena, or the very same IRQ line.
    ///
    /// **MMIO and DMA conflict with each other even though neither CONTAINS the other**, and the
    /// asymmetry is the point rather than an oversight. Containment is a question about an operation —
    /// "does this grant authorise this access?" — and an MMIO grant authorises no DMA access, because
    /// commanding a register and feeding a device buffer are different acts. Conflict is a question
    /// about the machine — "can these two grants coexist?" — and there is only ONE physical address
    /// space, so an MMIO window and a DMA arena that name the same bytes are the same bytes. Ports and
    /// IRQs live in their own spaces and conflict only within them.
    pub fn conflicts_with(&self, other: &Resource) -> bool {
        match (self, other) {
            (Resource::Mmio { base: a, len: al }, Resource::Mmio { base: b, len: bl })
            | (Resource::Dma { base: a, len: al }, Resource::Dma { base: b, len: bl })
            | (Resource::Mmio { base: a, len: al }, Resource::Dma { base: b, len: bl })
            | (Resource::Dma { base: a, len: al }, Resource::Mmio { base: b, len: bl }) => {
                ranges_overlap(*a, *al, *b, *bl)
            }
            (Resource::Port { base: a, len: al }, Resource::Port { base: b, len: bl }) => {
                ranges_overlap(*a as u64, *al as u64, *b as u64, *bl as u64)
            }
            (Resource::Irq(a), Resource::Irq(b)) => a == b,
            // Two drivers may not both hold one function's config space.
            (a @ Resource::PciFn { .. }, b @ Resource::PciFn { .. }) => a == b,
            _ => false,
        }
    }

    /// A stable name for this resource's KIND, so a refusal or a grant can be reported as "DMA arena"
    /// rather than as a debug-formatted struct in a boot log a person reads at 3am.
    pub fn kind(&self) -> &'static str {
        match self {
            Resource::Mmio { .. } => "mmio",
            Resource::Port { .. } => "port",
            Resource::Irq(_) => "irq",
            Resource::Dma { .. } => "dma",
            Resource::PciFn { .. } => "pci-cfg",
        }
    }

    /// Whether a grant of this kind is backed by something the HARDWARE enforces against the party the
    /// grant is issued to, on this machine, today. **A denominator is a disclosure, not a score**, and
    /// this is the column that stops a table of four green rows from being read as four equal rows.
    ///
    /// * `Port` — **yes.** CPL 3 with IOPL 0 and no I/O permission bitmap: the CPU refuses `in`/`out`,
    ///   proven by a #GP on every boot.
    /// * `Irq` — **yes.** The line is masked at the 8259 unless the gate unmasked it; proven by the
    ///   revoked phase, in which the device asserted and the CPU never saw it.
    /// * `Dma` — **PARTLY, and the missing part is the important one.** The driver's own reach is
    ///   bounded by the page tables (#PF, proven per boot). The DEVICE's reach is bounded by nothing:
    ///   that needs an IOMMU: since K23 `boot_uefi` programs VT-d and keeps [`set_dma_translation_on`] equal to what the
    ///   unit REPORTS (GSTS.TES read back after every change). **The label answers for THIS MOMENT**: translation on
    ///   -> the IOMMU row; translation off, never programmed or absent -> PARTIAL, device side NOT enforced.
    /// * `Mmio` — **yes, since KERN-STEP-4 class 3 (2026-10-13):** a ring-3 driver reaches the window only
    ///   through pages mapped for it at 4 KiB granularity, uncached, and everything beside them stays
    ///   supervisor-only, so an access past the window is a #PF taken by the CPU.
    /// * `PciFn` — **the instruction half is hardware, the register policy is software.** Ring 3 cannot
    ///   execute `in`/`out` to `0xCF8`/`0xCFC` (#GP), so the config cycle can only be issued by ring 0 on
    ///   request; WHICH function and WHICH register is the capability gate's and [`pci_cfg_check`]'s
    ///   decision. Nothing in the CPU knows a BAR from a scratch register.
    pub fn hardware_enforced(&self) -> &'static str {
        match self {
            Resource::Port { .. } => "hardware (CPU: #GP at CPL 3)",
            Resource::Irq(_) => "hardware (8259: masked unless armed)",
            Resource::Dma { .. } => {
                if dma_translation_on() {
                    "hardware — CPU side #PF at CPL 3; DEVICE side the IOMMU (VT-d translation is ON now: a device DMA outside its domain faults and is recorded)"
                } else {
                    "PARTIAL — CPU side hardware; DEVICE side not enforced (translation off)"
                }
            }
            Resource::Mmio { .. } => "hardware (page tables: #PF past the mapped window, uncached)",
            Resource::PciFn { .. } => "PARTIAL — config cycles only via ring 0 (hardware #GP on direct); function+register policy SOFTWARE",
        }
    }
}

/// **Is the remapping unit translating device DMA RIGHT NOW?** (K23; made a statement about the present moment
/// 2026-10-14, after the first version -- a sticky "proven this boot" flag -- kept saying "enforced" for a unit the
/// same boot had switched off again.) The boot path sets this to what the unit REPORTS (GSTS.TES read back) after every
/// enable and disable, never to what it intended; [`Resource::hardware_enforced`] reads it each time it is asked.
/// Default false: an unprogrammed or absent IOMMU is the not-enforced case the label has always disclosed.
static DMA_TRANSLATION_ON: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// Record the unit's current translation state (true only when GSTS.TES reads 1).
pub fn set_dma_translation_on(on: bool) {
    DMA_TRANSLATION_ON.store(on, core::sync::atomic::Ordering::SeqCst);
}

/// Whether the unit was last reported translating.
pub fn dma_translation_on() -> bool {
    DMA_TRANSLATION_ON.load(core::sync::atomic::Ordering::SeqCst)
}

/// Why [`pci_cfg_check`] refused a config-space access, named so the refusal can be reported.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CfgDenied {
    /// Width is not 1, 2 or 4.
    BadWidth,
    /// Offset is not a multiple of the width. A PCI config access never straddles a dword.
    Unaligned,
    /// `offset + width` runs past the 4096-byte extended configuration space.
    OutOfRange,
    /// A write to a Base Address Register (`0x10..0x28`). Moving or sizing a BAR is the resource
    /// manager's act: a driver that could write its own BAR could point its window over another device's
    /// or over RAM, and the MMIO grant would then be authorising the wrong bytes.
    BarWrite,
    /// A write to the expansion-ROM base (`0x30`) — the same hazard as a BAR.
    RomWrite,
    /// A write to the capability list or anything else past the command register that is not the
    /// interrupt-line scratch byte. MSI/MSI-X enable lives here, and an MSI(-X) message is a DMA write
    /// the device makes to an address the driver names.
    WriteOutsideCommand,
    /// A write to the command register that sets a bit outside [`CMD_DRIVER_MASK`] (SERR#/parity/VGA
    /// snoop and the rest are the platform's, not the driver's).
    CommandBits,
}

impl CfgDenied {
    /// A stable name for the log line a 3am reader acts on.
    pub fn label(self) -> &'static str {
        match self {
            CfgDenied::BadWidth => "bad-width",
            CfgDenied::Unaligned => "unaligned",
            CfgDenied::OutOfRange => "out-of-range",
            CfgDenied::BarWrite => "bar-write",
            CfgDenied::RomWrite => "rom-write",
            CfgDenied::WriteOutsideCommand => "write-outside-command-register",
            CfgDenied::CommandBits => "command-bits-not-the-drivers",
        }
    }
}

/// The command-register bits a driver may set on ITS OWN function: I/O space (0), memory space (1), bus
/// master (2) and INTx disable (10). Everything else in `0x04` belongs to the platform.
pub const CMD_DRIVER_MASK: u32 = 0x0407;

/// **The register policy for a config-space access that the function grant already covers.**
///
/// Reads of the granted function's own space are always permitted (that is how a driver finds its BARs
/// and capabilities). Writes are permitted to exactly two places: a 16-bit write of [`CMD_DRIVER_MASK`]
/// bits to the command register at `0x04`, and the 8-bit interrupt-line scratch byte at `0x3C`. Pure, so
/// it is proved on the host both directions rather than only booted.
pub fn pci_cfg_check(offset: u16, width: u8, is_write: bool, value: u32) -> Result<(), CfgDenied> {
    if !matches!(width, 1 | 2 | 4) {
        return Err(CfgDenied::BadWidth);
    }
    if !offset.is_multiple_of(width as u16) {
        return Err(CfgDenied::Unaligned);
    }
    if (offset as u32) + (width as u32) > 4096 {
        return Err(CfgDenied::OutOfRange);
    }
    if !is_write {
        return Ok(());
    }
    // Any write touching a BAR byte, however narrow or however wide. The test is on the byte range, not
    // on the start offset, so a wider write reaching into 0x10..0x28 cannot sneak in.
    let lo = offset as u32;
    let hi = lo + width as u32; // exclusive
    if lo < 0x28 && hi > 0x10 {
        return Err(CfgDenied::BarWrite);
    }
    if lo < 0x34 && hi > 0x30 {
        return Err(CfgDenied::RomWrite);
    }
    if offset == 0x04 && width == 2 {
        return if value & !CMD_DRIVER_MASK == 0 { Ok(()) } else { Err(CfgDenied::CommandBits) };
    }
    if offset == 0x3C && width == 1 {
        return Ok(());
    }
    Err(CfgDenied::WriteOutsideCommand)
}

/// Opaque driver handle, minted by the registry at `register`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DriverId(pub u32);

/// A resource currently owned by a specific driver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Grant {
    pub driver: DriverId,
    pub resource: Resource,
}

/// Why [`DriverRegistry::authorize`] refused a single hardware access, named so the refusal can be
/// REPORTED rather than merely counted. A denial a log cannot name is a denial nobody debugs.
///
/// [`WrongDriver`](AccessDenied::WrongDriver) is kept distinct from
/// [`NotGranted`](AccessDenied::NotGranted) on purpose: "nobody owns this port" is a driver reaching past
/// its own window, while "another driver owns this port" is one driver reaching into ANOTHER DRIVER'S
/// device. They are the same refusal and very different incidents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AccessDenied {
    /// The `DriverId` was never registered (or has been forgotten) — it holds no authority at all.
    UnknownDriver,
    /// No grant held by ANY driver covers this access.
    NotGranted,
    /// A grant covers this access, but it belongs to a DIFFERENT driver.
    WrongDriver,
}

impl AccessDenied {
    /// A stable, human-first name for this refusal, for the log line that a 3am reader acts on.
    pub fn label(self) -> &'static str {
        match self {
            AccessDenied::UnknownDriver => "unknown-driver",
            AccessDenied::NotGranted => "not-granted",
            AccessDenied::WrongDriver => "owned-by-another-driver",
        }
    }
}

/// Why a `grant` was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GrantError {
    /// The requested resource conflicts with a resource already granted (to any driver).
    Conflict,
    /// The `DriverId` was never registered (or has been forgotten).
    UnknownDriver,
}

/// Why a `revoke` was refused.
///
/// Kept distinct from [`GrantError`] because the failure modes are not the same set: a revocation
/// cannot conflict with anything, and it CAN name a resource the driver never held — which is a
/// different mistake from naming a driver that does not exist.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RevokeError {
    /// The `DriverId` was never registered (or has been forgotten).
    UnknownDriver,
    /// This driver holds no grant EQUAL to the named resource. Deliberately equality and not
    /// containment: revoking "half a window" would have to split a grant, and a partial revocation
    /// that silently succeeded while leaving the driver holding most of the range is exactly the
    /// shape of an authority bug nobody notices.
    NotHeld,
}

/// A registered driver and the resources it holds.
struct Driver {
    id: DriverId,
    #[allow(dead_code)]
    name: &'static str,
    grants: Vec<Resource>,
    /// **The live `driver_lifecycle` monitor for THIS driver.**
    ///
    /// One monitor per driver, not one for the registry, and that is the design decision the whole
    /// wiring turns on. `SPEC_DRIVER_LIFECYCLE`'s `removed` state is **terminal** — every event from
    /// it is forbidden. A single registry-wide monitor would therefore be wedged permanently by the
    /// first `revoke_all` on any driver, and every subsequent legal `grant` to every OTHER driver
    /// would be reported as a violation. That is the "monitor that cries wolf" failure mode: it does
    /// not under-report, it floods, and a flooding monitor is switched off within a week.
    ///
    /// Per-driver, the automaton says exactly what the crate already means: a driver is registered
    /// before it is granted anything, and holds nothing after its grants are revoked.
    ///
    /// [`EmbeddedMonitor`](synthyrion_rv::embed::EmbeddedMonitor) rather than
    /// [`AtomicMonitor`](synthyrion_rv::embed::AtomicMonitor) because this one has an owner. Every method
    /// that emits already takes `&mut self` on the registry, so the `&mut self` `observe` is
    /// reachable without a `static mut` (unsafe, forbidden) and without a lock. The monitor is four
    /// integers and `Copy`; its transition table is `&'static [Option<u8>]` in `.rodata`, so adding
    /// this field allocates nothing.
    rv: synthyrion_rv::embed::EmbeddedMonitor,
    /// Violations this driver's monitor has recorded. Recorded, never raised — same contract as the
    /// keyboard monitor in `kernel_legacy`: this crate observes and reports, and the decision to halt,
    /// log or refuse belongs to the caller.
    rv_violations: u64,
}

/// The authority that registers drivers and hands out non-overlapping resource grants.
#[derive(Default)]
pub struct DriverRegistry {
    drivers: Vec<Driver>,
    next_id: u32,
}

impl DriverRegistry {
    pub const fn new() -> Self {
        DriverRegistry { drivers: Vec::new(), next_id: 0 }
    }

    /// Register a driver by name and mint its `DriverId`.
    ///
    /// **Emits `driver::PROBE` to this driver's runtime monitor.** `register` is the moment this
    /// registry first knows the driver exists, and it is the only way to obtain a `DriverId` — the
    /// field is `pub` but `next_id` is not, so a fabricated `DriverId(999)` matches no entry and is
    /// rejected by `index_of` before any monitor is reached. That is what makes `register` the honest
    /// `probe`: not "the hardware was interrogated", but "this driver became a thing that may hold
    /// resources", which is precisely the ordering the spec constrains.
    pub fn register(&mut self, name: &'static str) -> DriverId {
        let id = DriverId(self.next_id);
        self.next_id += 1;
        let mut rv = synthyrion_rv::embed::EmbeddedMonitor::new(&synthyrion_rv::embed::SPEC_DRIVER_LIFECYCLE);
        // From `unprobed`, PROBE is the only permitted event, so this step cannot fail on a fresh
        // monitor. It is still checked rather than `unwrap`ped: an `unwrap` here would panic inside a
        // registry that the kernel calls, and the crate's contract is that a monitor observes and
        // reports rather than raising.
        let rv_violations = u64::from(rv.observe(synthyrion_rv::embed::driver::PROBE).is_err());
        self.drivers.push(Driver { id, name, grants: Vec::new(), rv, rv_violations });
        id
    }

    fn index_of(&self, id: DriverId) -> Option<usize> {
        self.drivers.iter().position(|d| d.id == id)
    }

    /// Grant `resource` to `driver`, enforcing the isolation property. Rejects an unknown driver
    /// (`UnknownDriver`) or a resource that conflicts with ANY existing grant, on any driver (`Conflict`).
    pub fn grant(&mut self, driver: DriverId, resource: Resource) -> Result<(), GrantError> {
        // The driver must exist first — an unknown driver is rejected even if the resource is free.
        let idx = self.index_of(driver).ok_or(GrantError::UnknownDriver)?;

        // Reject if it collides with any resource already held by any driver.
        let conflict = self
            .drivers
            .iter()
            .flat_map(|d| d.grants.iter())
            .any(|existing| existing.conflicts_with(&resource));
        if conflict {
            return Err(GrantError::Conflict);
        }

        // **Emits `driver::OP` — and ONLY on the path where the grant actually happens.**
        //
        // The placement is the whole correctness argument, so it is stated rather than left to be
        // rediscovered. Both early returns above are REFUSALS: `UnknownDriver` means there is no
        // driver and therefore no monitor to step at all, and `Conflict` means the resource was NOT
        // handed over. Emitting `OP` from either would report a driver operation that never
        // occurred — the monitor would be describing a fiction, and worse, a `Conflict` against a
        // driver whose grants had been revoked would manufacture a violation out of a correctly
        // refused request. The event belongs here, after the last refusal and before the mutation,
        // where "this driver is being given a resource" is unconditionally true.
        //
        // From `live`, OP is a self-loop, so a driver may be granted any number of resources. From
        // `unprobed` it is forbidden — unreachable through this API, since `index_of` only finds
        // drivers `register` created — and from `removed` it is forbidden, which is the real catch:
        // a grant to a driver after its resources were revoked.
        if self.drivers[idx].rv.observe(synthyrion_rv::embed::driver::OP).is_err() {
            self.drivers[idx].rv_violations += 1;
        }
        self.drivers[idx].grants.push(resource);
        Ok(())
    }

    /// The resources currently granted to `driver` (empty if the driver is unknown or holds none).
    pub fn grants_of(&self, driver: DriverId) -> Vec<&Resource> {
        match self.index_of(driver) {
            Some(idx) => self.drivers[idx].grants.iter().collect(),
            None => Vec::new(),
        }
    }

    /// Every `(driver, resource)` pair currently held, across ALL registered drivers.
    ///
    /// **`synthyrion_suitectl callers` reported [`Grant`] itself as DEAD: the type existed, but every internal
    /// storage site (`Driver::grants`, `grants_of`) works in bare [`Resource`]s scoped to one driver at a
    /// time, and no site anywhere built the `(DriverId, Resource)` pair the type names.** The gap this
    /// closes is real, not cosmetic: `boot_uefi::serial::run_userspace_serial_driver` wants to log the
    /// FULL cross-driver grant table for its boot diagnostic and, lacking this, printed one driver's
    /// resource from the live [`grants_of`] and the OTHER driver's as a hand-typed string literal that
    /// could drift from what was actually granted — and had already silently dropped that second
    /// driver's IRQ grant from the log entirely, because there was no method that walked every driver.
    /// This one does.
    pub fn all_grants(&self) -> Vec<Grant> {
        self.drivers
            .iter()
            .flat_map(|d| d.grants.iter().map(move |r| Grant { driver: d.id, resource: *r }))
            .collect()
    }

    /// Release every resource held by `driver`, freeing them to be re-granted. No-op for an unknown driver.
    ///
    /// **Emits `driver::REMOVE`**, which moves this driver's monitor to the terminal `removed` state.
    /// From there every event is forbidden, so a `grant` issued to this driver afterwards is caught
    /// as a use-after-teardown — the fault `SPEC_DRIVER_LIFECYCLE` names in its second half and which
    /// nothing in this crate previously detected: `revoke_all` clears the grant list, and a later
    /// `grant` simply succeeds and silently resurrects the driver.
    ///
    /// The unknown-driver branch emits nothing, for the same reason `grant`'s does: there is no
    /// driver, so there is no lifecycle to describe.
    pub fn revoke_all(&mut self, driver: DriverId) {
        if let Some(idx) = self.index_of(driver) {
            if self.drivers[idx].rv.observe(synthyrion_rv::embed::driver::REMOVE).is_err() {
                self.drivers[idx].rv_violations += 1;
            }
            self.drivers[idx].grants.clear();
        }
    }

    /// Release ONE resource held by `driver`, leaving the rest of its grants standing.
    ///
    /// The exact dual of [`grant`](DriverRegistry::grant), and the reason it exists separately from
    /// [`revoke_all`](DriverRegistry::revoke_all) is a lifecycle one rather than a convenience one.
    /// `revoke_all` means "this driver is GONE" and emits `driver::REMOVE`, which moves the monitor to
    /// the terminal `removed` state — correct for teardown, and wrong for a driver that is still
    /// running and has merely had one authority taken away. Withdrawing a single capability from a live
    /// driver is an ordinary driver operation, so it emits `driver::OP` (a self-loop from `live`),
    /// exactly as `grant` does. Using `revoke_all` + re-`grant` to express this would manufacture a
    /// lifecycle violation out of a perfectly legal narrowing of authority.
    ///
    /// After this returns `Ok`, [`authorize`](DriverRegistry::authorize) refuses every access the named
    /// resource used to cover — that is the property, and it is the one a revocation is FOR.
    pub fn revoke(&mut self, driver: DriverId, resource: Resource) -> Result<(), RevokeError> {
        let idx = self.index_of(driver).ok_or(RevokeError::UnknownDriver)?;
        let pos = self.drivers[idx]
            .grants
            .iter()
            .position(|g| *g == resource)
            .ok_or(RevokeError::NotHeld)?;
        // Same placement argument as `grant`: after the last refusal, before the mutation, where "this
        // driver is having a resource taken away" is unconditionally true.
        if self.drivers[idx].rv.observe(synthyrion_rv::embed::driver::OP).is_err() {
            self.drivers[idx].rv_violations += 1;
        }
        self.drivers[idx].grants.remove(pos);
        Ok(())
    }

    /// **The access-time decision.** Does `driver` hold a grant that wholly covers `access`?
    ///
    /// `grant` is asked once, when a driver is given a window. This is asked on EVERY access a
    /// userspace driver makes, from the ring-0 side of the syscall that performs it — it is the
    /// function that makes a ring-3 driver's port I/O *mediated* rather than merely *relocated*. The
    /// registry, not the driver, decides; the driver cannot execute `in`/`out` at all.
    ///
    /// Refusal is the DEFAULT: every path that is not a grant wholly covering the access returns an
    /// [`AccessDenied`] naming why. In particular an unregistered `DriverId` is refused before any
    /// grant list is consulted, so a fabricated id authorises nothing.
    pub fn authorize(&self, driver: DriverId, access: Resource) -> Result<(), AccessDenied> {
        let idx = self.index_of(driver).ok_or(AccessDenied::UnknownDriver)?;
        if self.drivers[idx].grants.iter().any(|g| g.contains(&access)) {
            return Ok(());
        }
        // Not ours. Distinguish "nobody's" from "somebody else's" — the second is an incident.
        let owned_elsewhere = self
            .drivers
            .iter()
            .enumerate()
            .any(|(i, d)| i != idx && d.grants.iter().any(|g| g.contains(&access)));
        Err(if owned_elsewhere { AccessDenied::WrongDriver } else { AccessDenied::NotGranted })
    }

    /// **The DEVICE-SIDE descriptor gate.** May a device-visible DMA buffer at physical address
    /// `buf_pa` (length `len`) be exposed to `driver`'s device — i.e. written into a virtqueue
    /// descriptor a device will follow?
    ///
    /// This closes the hole `boot_uefi::dma` documents ("THE HOLE, WRITTEN RATHER THAN DESCRIBED"): a
    /// driver at CPL 3 can compose a perfectly legal descriptor whose buffer address is the page-table
    /// root, kernel text, an MMIO register, the guard page, or a neighbouring driver's arena, and — with
    /// no gate — a device following it would rewrite memory the driver itself cannot touch. [`authorize`]
    /// bounds the DRIVER's own reach; this bounds what the driver may point a DEVICE at, which is the
    /// half [`Resource::hardware_enforced`] calls software-only.
    ///
    /// The region every DMA arena lives in is `[region_base, region_base + region_len)`; grants are
    /// recorded as OFFSETS into it (the same coordinates the mediated access path uses). The check is two
    /// gates, fail-closed at each:
    ///   1. the WHOLE buffer must lie inside the DMA region — a descriptor pointing at kernel text, the
    ///      page-table root, or MMIO names memory outside it entirely, and is refused here before any
    ///      grant is consulted (`NotGranted`);
    ///   2. inside the region, it is exactly the mediated-access question — the buffer must be wholly
    ///      covered by a range `driver` holds, decided by [`authorize`], so the arena boundary IS the
    ///      descriptor boundary and a neighbour's arena refuses as `WrongDriver`.
    ///
    /// Wiring this on the descriptor-publication path makes ring 0 — not the driver — decide whether a
    /// descriptor becomes device-visible, so a driver cannot write around it. Enforcing the same bound
    /// against a device that is ALREADY malicious additionally needs the IOMMU (`iommu::Iommu`), which
    /// programs the identical range check into VT-d/SMMU hardware; on the CPU side the page tables
    /// already bound the driver (proven per boot). This function is that one range check, in safe Rust,
    /// on the mediation path.
    pub fn authorize_dma_buffer(
        &self,
        driver: DriverId,
        region_base: u64,
        region_len: u64,
        buf_pa: u64,
        len: u64,
    ) -> Result<(), AccessDenied> {
        // An unknown driver holds no authority — refused before anything else, as `authorize` does, so a
        // fabricated id cannot publish a descriptor.
        self.index_of(driver).ok_or(AccessDenied::UnknownDriver)?;
        // A zero-length buffer is not an access; nothing covers it (matches `range_contains`).
        if len == 0 {
            return Err(AccessDenied::NotGranted);
        }
        // GATE 1 — the whole buffer must be inside the DMA region. `checked_sub` refuses any address
        // BELOW the region (the page-table root at low physical RAM, e.g. CR3), and the widened end
        // check refuses any address AT or ABOVE it (kernel text, MMIO). u128 for the end so a buffer
        // near 2^64 cannot wrap past the region and be admitted (the same wrap bug `range_contains`
        // documents).
        let off = match buf_pa.checked_sub(region_base) {
            Some(o) => o,
            None => return Err(AccessDenied::NotGranted),
        };
        if (off as u128) + (len as u128) > region_len as u128 {
            return Err(AccessDenied::NotGranted);
        }
        // GATE 2 — inside the region, it is the ordinary mediated-access decision against this driver's
        // grants, so the arena the driver was granted is exactly the memory it may aim a device at.
        self.authorize(driver, Resource::Dma { base: off, len })
    }

    /// Number of registered drivers.
    pub fn driver_count(&self) -> usize {
        self.drivers.len()
    }

    /// Lifecycle violations recorded for `driver` — `None` if the driver was never registered.
    ///
    /// The monitor's verdict has to be **readable**, or the wiring is a tree falling in an empty
    /// forest: a monitor that steps correctly and that nothing can interrogate reports exactly as
    /// much as one that never steps. This is the channel through which the kernel, a test, or
    /// `synthyrion_rvctl` asks whether the driver lifecycle held on this boot.
    pub fn lifecycle_violations(&self, driver: DriverId) -> Option<u64> {
        self.index_of(driver).map(|idx| self.drivers[idx].rv_violations)
    }

    /// The name of `driver`'s current lifecycle state — `"unprobed"`, `"live"` or `"removed"`.
    ///
    /// Returned as the spec's own state name rather than a bare integer so a violation report names
    /// something a human can act on at 3am, which is the same reason `wired_site_proofs.rs` asserts
    /// on `state_name` rather than on the index.
    pub fn lifecycle_state(&self, driver: DriverId) -> Option<&'static str> {
        self.index_of(driver)
            .map(|idx| self.drivers[idx].rv.spec().state_name(self.drivers[idx].rv.state()))
    }

    /// Total lifecycle violations across every registered driver — the one-number verdict.
    pub fn total_lifecycle_violations(&self) -> u64 {
        self.drivers.iter().map(|d| d.rv_violations).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overlapping_mmio_rejected() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        let b = reg.register("b");
        assert_eq!(reg.grant(a, Resource::Mmio { base: 0x1000, len: 0x1000 }), Ok(()));
        // [0x1800, 0x2800) overlaps [0x1000, 0x2000) -> rejected.
        assert_eq!(
            reg.grant(b, Resource::Mmio { base: 0x1800, len: 0x1000 }),
            Err(GrantError::Conflict)
        );
        assert_eq!(reg.grants_of(a).len(), 1);
        assert_eq!(reg.grants_of(b).len(), 0);
    }

    #[test]
    fn adjacent_mmio_allowed() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        let b = reg.register("b");
        assert_eq!(reg.grant(a, Resource::Mmio { base: 0x1000, len: 0x1000 }), Ok(()));
        // [0x2000, 0x3000) starts exactly where the first ends — touching, not overlapping.
        assert_eq!(reg.grant(b, Resource::Mmio { base: 0x2000, len: 0x1000 }), Ok(()));
        assert_eq!(reg.grants_of(a).len(), 1);
        assert_eq!(reg.grants_of(b).len(), 1);
    }

    #[test]
    fn same_irq_to_two_drivers_rejected() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        let b = reg.register("b");
        assert_eq!(reg.grant(a, Resource::Irq(9)), Ok(()));
        assert_eq!(reg.grant(b, Resource::Irq(9)), Err(GrantError::Conflict));
        // A different IRQ line is fine.
        assert_eq!(reg.grant(b, Resource::Irq(10)), Ok(()));
    }

    #[test]
    fn different_kinds_coexist() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        // An MMIO window, a port range with the same numeric base, and an IRQ — none conflict.
        assert_eq!(reg.grant(a, Resource::Mmio { base: 0x100, len: 0x100 }), Ok(()));
        assert_eq!(reg.grant(a, Resource::Port { base: 0x100, len: 0x100 }), Ok(()));
        assert_eq!(reg.grant(a, Resource::Irq(1)), Ok(()));
        assert_eq!(reg.grants_of(a).len(), 3);
    }

    #[test]
    fn unknown_driver_rejected() {
        let mut reg = DriverRegistry::new();
        let _a = reg.register("a");
        let ghost = DriverId(999);
        assert_eq!(
            reg.grant(ghost, Resource::Irq(3)),
            Err(GrantError::UnknownDriver)
        );
        assert_eq!(reg.driver_count(), 1);
    }

    #[test]
    fn revoke_all_frees_resources_for_regrant() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        let b = reg.register("b");
        let win = Resource::Mmio { base: 0xF000_0000, len: 0x1_0000 };
        assert_eq!(reg.grant(a, win), Ok(()));
        // While a holds it, b cannot.
        assert_eq!(reg.grant(b, win), Err(GrantError::Conflict));
        // Revoke a's grants -> the window is free again.
        reg.revoke_all(a);
        assert_eq!(reg.grants_of(a).len(), 0);
        assert_eq!(reg.grant(b, win), Ok(()));
        assert_eq!(reg.grants_of(b).len(), 1);
    }

    #[test]
    fn overlapping_ports_rejected_adjacent_ok() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        let b = reg.register("b");
        assert_eq!(reg.grant(a, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        // 0x3FC is inside [0x3F8, 0x400) -> conflict.
        assert_eq!(
            reg.grant(b, Resource::Port { base: 0x3FC, len: 8 }),
            Err(GrantError::Conflict)
        );
        // [0x400, 0x408) is adjacent -> allowed.
        assert_eq!(reg.grant(b, Resource::Port { base: 0x400, len: 8 }), Ok(()));
    }

    // ── authorize: the ACCESS-time decision a ring-3 driver's every port touch goes through ────────
    //
    // The rule these assert is that `authorize` is REFUSAL-BY-DEFAULT and that its Ok is narrow. Each
    // test names the way a rubber-stamp would pass it: a check that always returned Ok would fail
    // every `Err` case below, and a check that always returned Err would fail `inside_own_grant`.

    /// One access inside the driver's own window is the only shape that is allowed.
    #[test]
    fn authorize_allows_only_inside_own_grant() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        for p in 0x3F8u16..0x400 {
            assert_eq!(reg.authorize(d, Resource::Port { base: p, len: 1 }), Ok(()), "port {p:#x}");
        }
    }

    /// One past the end of its own window. This is the off-by-one `conflicts_with` would have got
    /// wrong: 0x400 does not OVERLAP [0x3F8,0x400), and it is not CONTAINED by it either.
    #[test]
    fn authorize_denies_one_past_own_window() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(
            reg.authorize(d, Resource::Port { base: 0x400, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
        // And the last legal port is still legal — the boundary is refused, not the window.
        assert_eq!(reg.authorize(d, Resource::Port { base: 0x3FF, len: 1 }), Ok(()));
    }

    /// An access that STRADDLES the end of the grant is refused whole, not truncated. A 2-byte access
    /// at 0x3FF reaches 0x400, which the driver does not hold.
    #[test]
    fn authorize_denies_access_straddling_the_end() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(
            reg.authorize(d, Resource::Port { base: 0x3FF, len: 2 }),
            Err(AccessDenied::NotGranted)
        );
    }

    /// Reaching into ANOTHER driver's device is refused, and refused with a different name.
    #[test]
    fn authorize_denies_another_drivers_window_by_name() {
        let mut reg = DriverRegistry::new();
        let s = reg.register("drv_serial");
        let k = reg.register("drv_kbd");
        assert_eq!(reg.grant(s, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(reg.grant(k, Resource::Port { base: 0x60, len: 1 }), Ok(()));
        assert_eq!(
            reg.authorize(s, Resource::Port { base: 0x60, len: 1 }),
            Err(AccessDenied::WrongDriver)
        );
        assert_eq!(AccessDenied::WrongDriver.label(), "owned-by-another-driver");
        // The keyboard driver still has it — the refusal did not disturb the grant.
        assert_eq!(reg.authorize(k, Resource::Port { base: 0x60, len: 1 }), Ok(()));
    }

    /// A fabricated `DriverId` authorises nothing, even for a port that IS granted to a real driver.
    #[test]
    fn authorize_denies_unregistered_driver() {
        let mut reg = DriverRegistry::new();
        let s = reg.register("drv_serial");
        assert_eq!(reg.grant(s, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(
            reg.authorize(DriverId(999), Resource::Port { base: 0x3F8, len: 1 }),
            Err(AccessDenied::UnknownDriver)
        );
    }

    /// Revocation is load-bearing at ACCESS time, not just at grant time.
    #[test]
    fn authorize_denies_after_revoke() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(reg.authorize(d, Resource::Port { base: 0x3F8, len: 1 }), Ok(()));
        reg.revoke_all(d);
        assert_eq!(
            reg.authorize(d, Resource::Port { base: 0x3F8, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
    }

    /// A grant of one KIND never authorises an access of another. An MMIO window at 0x3F8 does not
    /// make port 0x3F8 reachable.
    #[test]
    fn authorize_never_crosses_resource_kinds() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Mmio { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(
            reg.authorize(d, Resource::Port { base: 0x3F8, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
        assert_eq!(
            reg.authorize(d, Resource::Irq(4)),
            Err(AccessDenied::NotGranted)
        );
    }

    /// A zero-length "access" is not an access. Without this, `range_contains(a,al,b,0)` would be
    /// vacuously true and every driver would be authorised for every port at length 0.
    #[test]
    fn authorize_denies_zero_length_access() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(
            reg.authorize(d, Resource::Port { base: 0x3F8, len: 0 }),
            Err(AccessDenied::NotGranted)
        );
    }

    /// A driver holding NOTHING is authorised for nothing — the state a driver is in between
    /// `register` and its first `grant`.
    #[test]
    fn authorize_denies_driver_with_no_grants() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(
            reg.authorize(d, Resource::Port { base: 0x3F8, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
    }

    // ── IRQ lines as a capability, and single-resource revocation ──────────────────────────────────
    //
    // An IRQ grant is what decides whether a ring-3 driver may have a line UNMASKED for it and may
    // OBSERVE its deliveries. These pin the two ways that authority can be wrong: too wide (a line the
    // driver does not hold), and not withdrawable (a revocation that leaves the access working).

    /// Exactly the granted line, and no neighbour. Off-by-one on an IRQ number is not a range error —
    /// it is a different device's interrupt.
    #[test]
    fn authorize_allows_only_the_granted_irq_line() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.authorize(d, Resource::Irq(4)), Ok(()));
        for other in [0u8, 1, 3, 5, 11, 15] {
            assert_eq!(
                reg.authorize(d, Resource::Irq(other)),
                Err(AccessDenied::NotGranted),
                "irq {other}"
            );
        }
    }

    /// Another driver's IRQ line is refused with the DIFFERENT name, because reaching for another
    /// device's interrupt is a different incident from reaching for nobody's.
    #[test]
    fn authorize_denies_another_drivers_irq_by_name() {
        let mut reg = DriverRegistry::new();
        let s = reg.register("drv_serial");
        let k = reg.register("drv_kbd");
        assert_eq!(reg.grant(s, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.grant(k, Resource::Irq(1)), Ok(()));
        assert_eq!(reg.authorize(s, Resource::Irq(1)), Err(AccessDenied::WrongDriver));
        assert_eq!(reg.authorize(s, Resource::Irq(9)), Err(AccessDenied::NotGranted));
    }

    /// Revoking ONE resource withdraws exactly that authority and leaves the rest standing. This is
    /// the property the ring-3 IRQ proof turns on: the driver keeps its port window (so it can still
    /// report) while losing its interrupt line (so delivery must be refused).
    #[test]
    fn revoke_withdraws_one_resource_and_leaves_the_others() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(reg.grant(d, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.authorize(d, Resource::Irq(4)), Ok(()));

        assert_eq!(reg.revoke(d, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.authorize(d, Resource::Irq(4)), Err(AccessDenied::NotGranted));
        // …and the port window is untouched.
        assert_eq!(reg.authorize(d, Resource::Port { base: 0x3F8, len: 1 }), Ok(()));
        assert_eq!(reg.grants_of(d).len(), 1);

        // Re-granting restores it: the withdrawal is a state change, not a tombstone.
        assert_eq!(reg.grant(d, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.authorize(d, Resource::Irq(4)), Ok(()));
    }

    /// A revocation is not a teardown. `revoke_all` moves the lifecycle monitor to its TERMINAL state,
    /// so a later `grant` is a violation; `revoke` must not, or every driver that ever had one
    /// capability narrowed would report a use-after-teardown for the rest of the boot.
    #[test]
    fn revoke_is_not_a_teardown_and_records_no_violation() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.revoke(d, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.grant(d, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.lifecycle_state(d), Some("live"));
        assert_eq!(reg.lifecycle_violations(d), Some(0));
        assert_eq!(reg.total_lifecycle_violations(), 0);

        // The contrast, in the same test so the distinction cannot rot: revoke_all IS a teardown.
        reg.revoke_all(d);
        assert_eq!(reg.lifecycle_state(d), Some("removed"));
        let _ = reg.grant(d, Resource::Irq(4));
        assert_eq!(reg.lifecycle_violations(d), Some(1));
    }

    /// A resource the driver does not hold is refused, and — the case that would be easy to get wrong —
    /// so is a resource merely CONTAINED by one it holds. Revocation is by equality; a "partial"
    /// revocation that reported success while the driver kept most of the window would be worse than
    /// a refusal.
    #[test]
    fn revoke_refuses_unheld_and_merely_contained_resources() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(
            reg.revoke(d, Resource::Port { base: 0x3F8, len: 1 }),
            Err(RevokeError::NotHeld)
        );
        assert_eq!(reg.revoke(d, Resource::Irq(4)), Err(RevokeError::NotHeld));
        assert_eq!(reg.revoke(DriverId(999), Resource::Irq(4)), Err(RevokeError::UnknownDriver));
        // Nothing was taken away by any of the three refusals.
        assert_eq!(reg.authorize(d, Resource::Port { base: 0x3FF, len: 1 }), Ok(()));
        assert_eq!(reg.grants_of(d).len(), 1);
    }

    /// Revoking one driver's line frees it for another — the isolation property still holds across a
    /// revocation, which is what makes `revoke` an authority operation rather than a bookkeeping one.
    #[test]
    fn revoked_irq_becomes_grantable_by_another_driver() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        let b = reg.register("b");
        assert_eq!(reg.grant(a, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.grant(b, Resource::Irq(4)), Err(GrantError::Conflict));
        assert_eq!(reg.revoke(a, Resource::Irq(4)), Ok(()));
        assert_eq!(reg.grant(b, Resource::Irq(4)), Ok(()));
        // And now the ORIGINAL holder is the one refused by name.
        assert_eq!(reg.authorize(a, Resource::Irq(4)), Err(AccessDenied::WrongDriver));
    }

    // ── DMA arenas as a capability ─────────────────────────────────────────────────────────────────
    //
    // Every test here is about what the REGISTRY decides. None of them is evidence about what a DEVICE
    // does with an address a driver put in a descriptor — that is not a property this crate can hold,
    // and `Resource::hardware_enforced` is where the difference is stated rather than left to be
    // inferred from a green test list.

    /// The exact region layout the DMA lane uses, so the tests below are about the same arithmetic the
    /// boot path is: A = [0, 8192), B = [8192, 12288), guard = [12288, 16384).
    const A_OFF: u64 = 0;
    const A_LEN: u64 = 8192;
    const B_OFF: u64 = 8192;
    const B_LEN: u64 = 4096;
    const GUARD_OFF: u64 = 12288;

    #[test]
    fn dma_arena_authorises_inside_and_refuses_one_byte_past_the_end() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Dma { base: A_OFF, len: A_LEN }), Ok(()));
        // First byte, last byte, and the whole arena as one access: all inside.
        assert_eq!(reg.authorize(d, Resource::Dma { base: A_OFF, len: 1 }), Ok(()));
        assert_eq!(reg.authorize(d, Resource::Dma { base: A_LEN - 1, len: 1 }), Ok(()));
        assert_eq!(reg.authorize(d, Resource::Dma { base: A_OFF, len: A_LEN }), Ok(()));
        // One byte past. This is the off-by-one that a gate checking only the base would let through.
        assert_eq!(
            reg.authorize(d, Resource::Dma { base: A_LEN, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
        // And an access that STRADDLES the end is refused whole, never truncated.
        assert_eq!(
            reg.authorize(d, Resource::Dma { base: A_LEN - 1, len: 2 }),
            Err(AccessDenied::NotGranted)
        );
    }

    /// Reaching into ANOTHER driver's arena is refused with a name that distinguishes it from reaching
    /// into nobody's. Two arenas next to each other is the configuration where the distinction matters,
    /// because one byte separates the two refusals.
    #[test]
    fn dma_arena_refuses_another_drivers_arena_by_a_different_name() {
        let mut reg = DriverRegistry::new();
        let s = reg.register("drv_serial");
        let k = reg.register("drv_kbd");
        assert_eq!(reg.grant(s, Resource::Dma { base: A_OFF, len: A_LEN }), Ok(()));
        assert_eq!(reg.grant(k, Resource::Dma { base: B_OFF, len: B_LEN }), Ok(()));
        // Into drv_kbd's arena: an incident.
        assert_eq!(
            reg.authorize(s, Resource::Dma { base: B_OFF, len: 1 }),
            Err(AccessDenied::WrongDriver)
        );
        // Into the guard page, which nobody holds: a different incident, and the byte immediately
        // after the previous case's region.
        assert_eq!(
            reg.authorize(s, Resource::Dma { base: GUARD_OFF, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
        // Neither refusal disturbed either grant.
        assert_eq!(reg.authorize(s, Resource::Dma { base: A_OFF, len: 1 }), Ok(()));
        assert_eq!(reg.authorize(k, Resource::Dma { base: B_OFF, len: 1 }), Ok(()));
    }

    /// Two drivers can never hold overlapping arenas — the isolation property, for the resource kind
    /// where violating it means two devices writing each other's buffers.
    #[test]
    fn overlapping_dma_arenas_rejected() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        let b = reg.register("b");
        assert_eq!(reg.grant(a, Resource::Dma { base: 0x1000, len: 0x2000 }), Ok(()));
        assert_eq!(
            reg.grant(b, Resource::Dma { base: 0x2000, len: 0x1000 }),
            Err(GrantError::Conflict)
        );
        // Adjacent but not overlapping is fine — the arenas in the live lane are exactly this.
        assert_eq!(reg.grant(b, Resource::Dma { base: 0x3000, len: 0x1000 }), Ok(()));
    }

    /// A DMA grant and an MMIO grant naming the same physical bytes CONFLICT, because there is one
    /// physical address space — while neither AUTHORISES the other, because commanding a register and
    /// feeding a device buffer are different operations. Both halves in one test, because it is the
    /// combination that is the design and either alone reads like a bug.
    #[test]
    fn dma_and_mmio_conflict_at_grant_time_but_never_authorise_each_other() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        let b = reg.register("b");
        assert_eq!(reg.grant(a, Resource::Mmio { base: 0xF000_0000, len: 0x1000 }), Ok(()));
        // Same bytes, other kind, other driver: refused. Without the cross-kind conflict, two drivers
        // would hold the same physical page and the registry would report the isolation property held.
        assert_eq!(
            reg.grant(b, Resource::Dma { base: 0xF000_0800, len: 0x800 }),
            Err(GrantError::Conflict)
        );
        // And the holder of the MMIO window is authorised for no DMA access to it whatsoever.
        assert_eq!(
            reg.authorize(a, Resource::Dma { base: 0xF000_0000, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
        // Symmetrically, a DMA holder is authorised for no MMIO access.
        let c = reg.register("c");
        assert_eq!(reg.grant(c, Resource::Dma { base: 0x10_0000, len: 0x1000 }), Ok(()));
        assert_eq!(
            reg.authorize(c, Resource::Mmio { base: 0x10_0000, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
    }

    /// A DMA arena and a PORT range that happen to share a number do not conflict, because ports are a
    /// separate address space. The previous test's cross-kind conflict must not have been implemented
    /// as "any two ranges anywhere".
    #[test]
    fn dma_does_not_conflict_with_ports_or_irqs() {
        let mut reg = DriverRegistry::new();
        let a = reg.register("a");
        let b = reg.register("b");
        assert_eq!(reg.grant(a, Resource::Dma { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(reg.grant(b, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(reg.grant(b, Resource::Irq(4)), Ok(()));
    }

    /// Revoking an arena stops authorising it at ACCESS time — the property the revoked phase of the
    /// live lane depends on.
    #[test]
    fn dma_authorize_denies_after_revoke() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        let arena = Resource::Dma { base: A_OFF, len: A_LEN };
        assert_eq!(reg.grant(d, arena), Ok(()));
        assert_eq!(reg.authorize(d, Resource::Dma { base: A_OFF, len: 1 }), Ok(()));
        assert_eq!(reg.revoke(d, arena), Ok(()));
        assert_eq!(
            reg.authorize(d, Resource::Dma { base: A_OFF, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
        // The port window it also holds is untouched by the arena revocation — which is what makes the
        // revoked phase a controlled experiment rather than a driver that simply stopped running.
        assert_eq!(reg.grant(d, Resource::Port { base: 0x3F8, len: 8 }), Ok(()));
        assert_eq!(reg.revoke(d, arena), Err(RevokeError::NotHeld));
        assert_eq!(reg.authorize(d, Resource::Port { base: 0x3F8, len: 1 }), Ok(()));
    }

    /// A zero-length DMA access is not an access, exactly as for ports. Stated separately because the
    /// arena arithmetic is `u64` rather than `u16` and a fresh `range_contains` arm could have lost it.
    #[test]
    fn dma_zero_length_access_refused() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv_serial");
        assert_eq!(reg.grant(d, Resource::Dma { base: A_OFF, len: A_LEN }), Ok(()));
        assert_eq!(
            reg.authorize(d, Resource::Dma { base: A_OFF, len: 0 }),
            Err(AccessDenied::NotGranted)
        );
    }

    /// An arena at the very top of the address space must not wrap into authorising everything. The
    /// saturating arithmetic in `range_contains`/`ranges_overlap` is what prevents it, and `u64` bases
    /// are the first resource kind where the top of the space is reachable at all.
    #[test]
    fn dma_near_the_top_of_the_address_space_does_not_wrap() {
        let mut reg = DriverRegistry::new();
        let d = reg.register("d");
        assert_eq!(reg.grant(d, Resource::Dma { base: u64::MAX - 0xFFF, len: 0x1000 }), Ok(()));
        assert_eq!(reg.authorize(d, Resource::Dma { base: u64::MAX - 0xFFF, len: 1 }), Ok(()));
        // An access whose base+len wraps must be refused, not silently accepted as "inside".
        assert_eq!(
            reg.authorize(d, Resource::Dma { base: u64::MAX, len: 2 }),
            Err(AccessDenied::NotGranted)
        );
        assert_eq!(
            reg.authorize(d, Resource::Dma { base: 0, len: 1 }),
            Err(AccessDenied::NotGranted)
        );
    }

    /// The honesty column is WIRED, not decorative: the DMA row must say the device side is software
    /// only, and it must NOT say the same thing as the port row. A test that only checked the string
    /// was non-empty would pass for a table that said "hardware" four times.
    #[test]
    fn hardware_enforced_labels_distinguish_dma_from_the_rest() {
        let dma = Resource::Dma { base: 0, len: 0x1000 }.hardware_enforced();
        let port = Resource::Port { base: 0x3F8, len: 8 }.hardware_enforced();
        let irq = Resource::Irq(4).hardware_enforced();
        let mmio = Resource::Mmio { base: 0, len: 0x1000 }.hardware_enforced();
        assert!(dma.contains("not enforced"), "DMA must disclose the device side: {dma}");
        assert!(dma.contains("PARTIAL"), "DMA must not read as fully enforced: {dma}");
        assert!(!port.contains("SOFTWARE"), "ports ARE hardware-enforced: {port}");
        assert!(!irq.contains("SOFTWARE"), "IRQ lines ARE hardware-enforced: {irq}");
        assert_ne!(dma, port);
        assert_ne!(dma, irq);
        assert_ne!(dma, mmio);
        assert_eq!(Resource::Dma { base: 0, len: 1 }.kind(), "dma");
        // K23: the label states the PRESENT: on while the unit translates, and not-enforced again the moment it
        // is switched off -- a sticky "proven earlier" flag must not survive the disable. (One test owns the flag, so
        // parallel tests cannot see it flip.)
        let ask = || Resource::Dma { base: 0, len: 0x1000 }.hardware_enforced();
        set_dma_translation_on(true);
        let on = ask();
        assert!(on.contains("IOMMU") && on.contains("ON now") && !on.contains("PARTIAL") && !on.contains("not enforced"), "{on}");
        set_dma_translation_on(false);
        let off = ask();
        assert_eq!(off, dma, "after the unit is switched off the answer is the not-enforced case again: {off}");
        assert!(off.contains("translation off") && off.contains("not enforced") && off.contains("PARTIAL"), "{off}");
        assert_ne!(on, off);
    }

    // ── THE DEVICE-SIDE DESCRIPTOR GATE (`authorize_dma_buffer`) ─────────────────────────────────────
    // These reproduce the exact escape `boot_uefi::dma` demonstrates and prove the gate refuses it while
    // still passing the legitimate descriptor. The scenario mirrors that lane: one DMA region holding
    // arena A (held by the serial driver), a guard page (held by nobody), and arena B (held by a second
    // driver), plus a legitimate buffer inside arena A. Offsets match `synthyrion_hal`: A = [0, 8192), guard =
    // [8192, 12288), B = [12288, 20480). Region base is a plausible physical base.
    const DG_RB: u64 = 0x1000_0000; // region base (physical)
    const DG_A_OFF: u64 = 0;
    const DG_A_LEN: u64 = 8192;
    const DG_GUARD_OFF: u64 = 8192;
    const DG_B_OFF: u64 = 12288;
    const DG_B_LEN: u64 = 8192;
    const DG_RLEN: u64 = 20480;

    fn dma_gate_registry() -> (DriverRegistry, DriverId, DriverId) {
        let mut reg = DriverRegistry::new();
        let serial = reg.register("drv_serial");
        let kbd = reg.register("drv_kbd");
        reg.grant(serial, Resource::Dma { base: DG_A_OFF, len: DG_A_LEN }).unwrap();
        reg.grant(kbd, Resource::Dma { base: DG_B_OFF, len: DG_B_LEN }).unwrap();
        (reg, serial, kbd)
    }

    #[test]
    fn dma_buffer_gate_permits_a_legitimate_in_arena_descriptor() {
        // POSITIVE CONTROL: the descriptor a working NIC produces — buffer inside the driver's own arena
        // — is permitted. Without this the negatives below are satisfied by a gate that refuses
        // everything, which would be a broken gate, not a safe one.
        let (reg, serial, _) = dma_gate_registry();
        // buffer at arena-A offset 0x1800 (dma.rs's DMA_BUF_OFF), 60 bytes — the real descriptor 0.
        assert_eq!(reg.authorize_dma_buffer(serial, DG_RB, DG_RLEN, DG_RB + 0x1800, 60), Ok(()));
        // the last byte of the arena is still inside.
        assert_eq!(reg.authorize_dma_buffer(serial, DG_RB, DG_RLEN, DG_RB + DG_A_LEN - 1, 1), Ok(()));
    }

    #[test]
    fn dma_buffer_gate_refuses_the_page_table_root() {
        // dma.rs descriptor at CR3 / the page-table root: low physical RAM, BELOW the DMA region. The
        // whole point of the lane — a device pointed at the tables that enforce every other bound.
        let (reg, serial, _) = dma_gate_registry();
        assert_eq!(
            reg.authorize_dma_buffer(serial, DG_RB, DG_RLEN, 0x1000, 4096),
            Err(AccessDenied::NotGranted),
            "the page-table root is outside the DMA region and must be refused"
        );
    }

    #[test]
    fn dma_buffer_gate_refuses_kernel_text() {
        // dma.rs descriptor 2 -> kernel text (`probe_store`), an address ABOVE the region. A device
        // following it rewrites executing instructions; W^X/SMEP/SMAP do not apply to a device write, so
        // this range check is the only thing that can refuse it.
        let (reg, serial, _) = dma_gate_registry();
        assert_eq!(
            reg.authorize_dma_buffer(serial, DG_RB, DG_RLEN, DG_RB + DG_RLEN + 0x5_0000, 4096),
            Err(AccessDenied::NotGranted),
            "kernel text is outside the DMA region and must be refused"
        );
        // …and the exact boundary: the first byte past the region end.
        assert_eq!(
            reg.authorize_dma_buffer(serial, DG_RB, DG_RLEN, DG_RB + DG_RLEN, 1),
            Err(AccessDenied::NotGranted)
        );
    }

    #[test]
    fn dma_buffer_gate_refuses_the_guard_page() {
        // dma.rs descriptor 1 -> the guard page: INSIDE the region but held by nobody. Gate 1 passes,
        // gate 2 refuses — proving the two gates are distinct and the in-region case is still checked.
        let (reg, serial, _) = dma_gate_registry();
        assert_eq!(
            reg.authorize_dma_buffer(serial, DG_RB, DG_RLEN, DG_RB + DG_GUARD_OFF + 16, 4096),
            Err(AccessDenied::NotGranted),
            "the guard page is in-region but ungranted"
        );
    }

    #[test]
    fn dma_buffer_gate_refuses_a_neighbours_arena_by_name() {
        // A descriptor whose buffer is the OTHER driver's arena: in-region, granted, but to someone
        // else. This is the incident (one driver aiming a device at another's memory) and must name it.
        let (reg, serial, _) = dma_gate_registry();
        assert_eq!(
            reg.authorize_dma_buffer(serial, DG_RB, DG_RLEN, DG_RB + DG_B_OFF + 8, 60),
            Err(AccessDenied::WrongDriver),
            "arena B belongs to another driver"
        );
    }

    #[test]
    fn dma_buffer_gate_refuses_a_descriptor_straddling_the_arena_end() {
        // Buffer that starts inside arena A but runs past its end into the guard page — the classic
        // off-by-one, refused because the WHOLE buffer must be covered.
        let (reg, serial, _) = dma_gate_registry();
        assert_eq!(
            reg.authorize_dma_buffer(serial, DG_RB, DG_RLEN, DG_RB + DG_A_LEN - 8, 64),
            Err(AccessDenied::NotGranted)
        );
        // zero-length buffer is not an access.
        assert_eq!(
            reg.authorize_dma_buffer(serial, DG_RB, DG_RLEN, DG_RB + 0x1800, 0),
            Err(AccessDenied::NotGranted)
        );
    }

    #[test]
    fn dma_buffer_gate_refuses_an_unregistered_driver() {
        let (reg, _, _) = dma_gate_registry();
        assert_eq!(
            reg.authorize_dma_buffer(DriverId(999), DG_RB, DG_RLEN, DG_RB + 0x1800, 60),
            Err(AccessDenied::UnknownDriver),
            "a fabricated driver id publishes no descriptor"
        );
    }

    #[test]
    fn dma_buffer_gate_does_not_wrap_at_the_top_of_the_address_space() {
        // Region at the very top of the address space; a buffer whose base+len wraps past 2^64 must not
        // be admitted by integer wrap — the u128 end check keeps 2^64 and 2^64+1 distinct.
        let mut reg = DriverRegistry::new();
        let d = reg.register("drv");
        reg.grant(d, Resource::Dma { base: 0, len: 0x1000 }).unwrap();
        let base = u64::MAX - 0xFFF; // region is the top 4 KiB
        assert_eq!(reg.authorize_dma_buffer(d, base, 0x1000, u64::MAX, 2), Err(AccessDenied::NotGranted));
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — tier-1 hypervisor façade (second-level address translation).
//!
//! The build plan makes full hardware virtualization a core pillar and pins the Key Vault enclave's safety on
//! it: *"the guest kernel's page tables physically cannot map enclave RAM (Intel EPT / AMD NPT second-level
//! translation excludes it). Hardware-enforced, not a software rule."* This crate models that second-level
//! translation as a **type** so the property holds **by construction**: the guest may request *any*
//! guest-physical → host-physical mapping (a fully compromised guest kernel/rootkit is assumed), but
//! [`Ept::map`] **refuses** any host range that overlaps a [`Protected`] region. A compromised guest can ask;
//! it can never reach enclave RAM.
//!
//! Logic-only (the real VT-x/EPT / AMD-V/NPT wiring lands with the bare-metal port + `synthyrion_hal`); this is the
//! testable invariant that the hardware layer must uphold. `#![forbid(unsafe_code)]`.
//!
//! ## SUPERSEDED IN PART — 2026-08-17, step-6 measurement lane
//!
//! The paragraph above is kept as the original record. Two of its claims are now false and one is not.
//!
//! * **FALSE: "no VMCS, no VMLAUNCH, no guest has ever been booted"** (the roadmap's step-6 wording).
//!   A guest built from [`build_vmcs_flat`] was launched on 2026-08-17 and VM-exited with
//!   `VM_EXIT_REASON = 0xa` (basic 10 = CPUID), `entry_failure=false`, after `VMWRITE 87/87 fields
//!   accepted`. The instructions live in `synthyrion_hal`; this crate decided every value they wrote.
//! * **FALSE for VT-x; NARROWED for EPT — 2026-09-04.** The 2026-08-17 launch ran **without EPT**:
//!   guest-physical was host-physical because the guest used the host's CR3. Since then the model and
//!   the VMCS are WIRED as a logic step — [`EptTables::eptp`] encodes a built tree's PML4 root into an
//!   EPTP, and [`build_vmcs_flat_ept`] puts that EPTP in the VMCS `EPT_POINTER` field alongside the
//!   activated secondary controls and enable-EPT bit, keeping the full VM-entry field set complete
//!   (host test `build_vmcs_flat_ept_populates_eptp_from_the_ept_root`). What remains is HARDWARE only:
//!   no EPT-enabled VMLAUNCH has run, because that needs a bare-metal CPU in VMX operation writing the
//!   paging structures into physical RAM. So the enclave-exclusion invariant is proven as a TYPE and
//!   now wired into the launch path in LOGIC, but **not yet exercised by hardware** — the last half of
//!   step 6, and it is not claimed here.
//! * **STILL TRUE: this crate executes nothing.** `#![forbid(unsafe_code)]` is intact.
//!
//! ## SUPERSEDED AGAIN — 2026-09-07, hypervisor lane. THE "HARDWARE ONLY" REMAINDER IS DONE.
//!
//! The bullet above says *"no EPT-enabled VMLAUNCH has run, because that needs a bare-metal CPU in
//! VMX operation writing the paging structures into physical RAM"*, and
//! `90_support/docs/SUBSYSTEM_TRUTH_2026-09-07.md` §8 said the next step was *"Blocked on ... a
//! machine on the network"*. **Both are now FALSE and the paragraphs are kept as the record.**
//!
//! * `synthyrion_hal::demo_vmx_launch_ept` is the FIRST caller of [`Ept::build_tables`],
//!   [`EptTables::eptp`], [`EptTables::translate`], [`EptTables::leaf_perms`] and
//!   [`build_vmcs_flat_ept`] — measured on 2026-09-07, they had none outside this file's own
//!   `#[cfg(test)]` module. It writes the assembled tables into physical frames and launches.
//! * Run on 198.18.6.14 (Dell test server, Intel Xeon E3-1220 v3, a hypervisor host 9.2.11, `kvm_intel nested=Y`),
//!   captures in `serial_vmlaunch_ept_testsrv_2026-09-07.txt`:
//!   `ept: 7 page(s) mapped, 6 table frame(s)` · `VMWRITE 89/89` ·
//!   `VM-EXIT reason=10 (CPUID)` — the guest RAN, translated by these tables.
//! * And the half that makes it a measurement rather than a demo: the SAME tables with the code page
//!   mapped [`Perms::rw`] instead of [`Perms::rx`] gave
//!   `VM-EXIT reason=48 (EptViolation) qualification=0x19c guest_phys=0x1c03b155` — bit 2 of the
//!   qualification is INSTRUCTION FETCH and the address is the guest's own code page. **Withdrawing
//!   EXECUTE from one entry in these tables changed what the CPU did.** W^X, enforced by hardware
//!   below the guest, is no longer a property of a type only.
//!
//! What is still NOT claimed: the enclave-exclusion invariant was exercised on hardware only in the
//! W^X direction. A guest that ATTEMPTS a load from a [`Protected`] host range and is refused by the
//! second-level walk has not been run — [`Ept::map`] refuses to build that mapping at all, which is
//! the stronger property, but it is proven as a TYPE, not by a CPU. That is the next hardware step.
//!
//! The measured gap that made the difference: [`build_vmcs`] omits **22** fields VM-entry validates
//! (see [`missing_required_fields`] and the test `the_original_ept_builder_is_measurably_incomplete`).
//! Nothing could notice, because nothing launched. [`build_vmcs_flat`] is complete against
//! [`VM_ENTRY_REQUIRED_FIELDS`], and that completeness is a test that goes red when a field is dropped.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
pub mod runloop;

/// F22c: event / virtual-interrupt injection for both backends (pure encodings and the delivery rule).
pub mod inject;

/// F22c: applying the injection decision to the Intel VMCS / AMD VMCB (pure, over a mock-able accessor).
pub mod apply;

/// F22b / B25: AMD-V (SVM) VMCB, nested page tables, VMRUN checks and exit translation, from AMD APM vol. 2 rev 3.41.
pub mod svm;

/// F22b: ARM stage-2 translation tables built from the same model (VMSAv8-64, 4 KiB granule), and the EL2 abort decoding.
pub mod stage2;

/// F22c: ARM virtual interrupt injection through the GICv2 list registers (pure encodings and the placement rule).
pub mod vgic;

/// F22c (ARM): the GICv2 maintenance interrupt (refilling the list registers; the pure decision).
pub mod maint;

/// F22b/F22c (ARM): the EL1 system registers a guest owns, saved and restored per guest (the pure list and the save/restore over an abstract register file).
pub mod el1state;

/// F22c (ARM): the guest's virtual timer as a virtual interrupt (the pure rule: when the timer's physical interrupt fires, mask it and inject INTID 27).
pub mod vtimer;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

/// A half-open host-physical range `[start, end)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Range {
    pub start: u64,
    pub end: u64,
}

impl Range {
    pub fn new(start: u64, len: u64) -> Self {
        Self { start, end: start.saturating_add(len) }
    }
    pub fn overlaps(&self, other: &Range) -> bool {
        self.start < other.end && other.start < self.end
    }
    pub fn contains(&self, addr: u64) -> bool {
        addr >= self.start && addr < self.end
    }
    pub fn len(&self) -> u64 {
        self.end.saturating_sub(self.start)
    }
    pub fn is_empty(&self) -> bool {
        self.end <= self.start
    }
}

/// A host-physical region the hypervisor will NEVER expose to any guest (enclave / Key Vault RAM, the
/// hypervisor's own pages, device MMIO it mediates, …).
#[derive(Clone, Copy, Debug)]
pub struct Protected(pub Range);

/// A guest access the second-level translation must vet before it reaches host memory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access {
    Read,
    Write,
    /// Instruction fetch — the access W^X exists to keep off writable pages.
    Execute,
}

/// The access rights on one guest mapping. Enforced in the SECOND-LEVEL translation, which the guest
/// cannot see or modify — so unlike the guest's own page tables, a compromised guest kernel cannot
/// widen these. Read is not implied: a mapping with `read == false` faults even on a load.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Perms {
    pub read: bool,
    pub write: bool,
    pub execute: bool,
}

impl Perms {
    /// Read-only data.
    pub const fn ro() -> Self {
        Self { read: true, write: false, execute: false }
    }
    /// Read-write data (NOT executable — this is the safe default for guest RAM).
    pub const fn rw() -> Self {
        Self { read: true, write: false, execute: false }.with_write()
    }
    /// Read + execute code (NOT writable — a code page must never be writable).
    /// Read, write AND execute: refused by [`Ept::map`] (W^X); [`Ept::map_guest_wx`] accepts it only for a caller the kernel found holding the named guest-W+X right (GUEST-WX-1).
    pub const fn rwx() -> Self {
        Self { read: true, write: true, execute: true }
    }
    pub const fn rx() -> Self {
        Self { read: true, write: false, execute: true }
    }
    /// EXECUTE-ONLY code — the CPU may fetch instructions from the page, but a LOAD from it faults.
    ///
    /// This is the primitive behind execute-only memory (XOM). x86-64's ordinary paging cannot
    /// express it: a present PTE is always readable and `NO_EXECUTE` only ever SUBTRACTS execute, so
    /// under CR3 alone every byte of kernel text is readable by anything running in that address
    /// space. EPT's read bit is independent of its execute bit, so the second-level translation
    /// CAN express it — and the guest, including a guest ring 0, cannot undo it.
    ///
    /// What that buys: finding ROP/JOP gadgets, or unwinding KASLR from a leaked pointer, requires
    /// READING code. XOM removes the read.
    ///
    /// 🚨 WHAT IT DOES NOT BUY: anything against an attacker holding the machine. The CPU must
    /// execute the bytes, so they are cleartext in DRAM at some instant — cold-boot capture, a
    /// hardware debugger, DMA over Thunderbolt/PCIe, or running the image inside an emulator the
    /// attacker controls all read it anyway, and any decryption key must live on the machine too.
    /// The honest scope is: STRONG against remote and software attackers, NOT achievable against
    /// physical possession.
    ///
    /// ⚠ NOT UNIVERSALLY ENCODABLE. On a CPU whose `IA32_VMX_EPT_VPID_CAP` bit 0 is clear, an EPT
    /// entry with execute set and read clear is a MISCONFIGURATION, not a permission: the access
    /// exits with basic reason 49 rather than 48, and a control that only looked for "a fault
    /// happened" would bank that as a successful denial. Gate on
    /// [`ept_execute_only_supported`] — or use [`ept_leaf_entry_gated`], which refuses for you.
    pub const fn x() -> Self {
        Self { read: false, write: false, execute: true }
    }
    /// True when this mapping is execute-only: fetchable, not readable, not writable.
    pub const fn is_execute_only(&self) -> bool {
        self.execute && !self.read && !self.write
    }
    const fn with_write(mut self) -> Self {
        self.write = true;
        self
    }
    /// Whether this mapping permits `access`.
    pub const fn allows(&self, access: Access) -> bool {
        match access {
            Access::Read => self.read,
            Access::Write => self.write,
            Access::Execute => self.execute,
        }
    }
    /// The forbidden combination: writable AND executable. Allowing it would let a guest write code to
    /// a page and then run it — the classic injection primitive. W^X denies that at a level the guest
    /// cannot reach.
    const fn is_write_execute(&self) -> bool {
        self.write && self.execute
    }
}

/// Why a guest mapping request was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MapError {
    /// The requested host range overlaps a protected region — the invariant that makes the enclave safe.
    HitsProtected,
    /// The guest-physical range is already mapped.
    AlreadyMapped,
    /// Malformed (zero-length or wrapping) range.
    Invalid,
    /// The mapping asked for write AND execute — refused by the W^X invariant.
    WriteExecute,
}

/// Why a guest ACCESS (not a mapping request) was refused — the two distinct EPT-violation causes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AccessFault {
    /// No mapping covers this guest-physical address (an EPT not-present fault).
    Unmapped,
    /// A mapping exists but its permissions forbid this access (an EPT permission violation).
    Protection,
}

struct Mapping {
    guest: Range, // guest-physical
    host: Range,  // host-physical
    perms: Perms,
}

/// The second-level (EPT/NPT) page table for one guest. Enforces the enclave-exclusion invariant on every map.
pub struct Ept {
    protected: Vec<Protected>,
    maps: Vec<Mapping>,
    /// GUEST-WX-1: this space HOLDS at least one writable-AND-executable mapping (a guest's own RAM: the guest decompresses code into memory and runs it). It is a RECORD, not a permission: the
    /// permission is per call ([`Ept::map_guest_wx`]), granted by the kernel only to a holder of the named right on the VM's EPT capability. The hardware tables built from a space that
    /// holds one must encode it.
    wx: bool,
}

impl Ept {
    /// Build an EPT that permanently excludes `protected` host ranges from ALL guest mappings.
    pub fn new(protected: Vec<Protected>) -> Self {
        Self { protected, maps: Vec::new(), wx: false }
    }

    /// **A model rebuilt from a walk of paging structures** (HEAP-1): `next(from)` answers the first mapping at or after guest address `from` as `(guest start, host start, length, perms)`, and
    /// the model maps each in turn, W+X allowed (the permission was decided when the entry was written). The kernel's EPT objects are tables in frames; the arch layers build their hardware tables
    /// from this copy, and tests use it as an oracle. `None` if a mapping the walk reports cannot be mapped (overlap, empty).
    pub fn rebuilt_from(protected: Vec<Protected>, mut next: impl FnMut(u64) -> Option<(u64, u64, u64, Perms)>) -> Option<Self> {
        let mut m = Ept::new(protected);
        let mut from = 0u64;
        while let Some((g, h, len, p)) = next(from) {
            m.map_guest_wx(Range::new(g, len), Range::new(h, len), p, true).ok()?;
            from = g.checked_add(len)?;
        }
        Some(m)
    }

    /// Whether this space holds a write+execute mapping (and so its hardware tables need the W+X leaf encoding, [`ept_leaf_entry_wx`]).
    pub fn holds_write_execute(&self) -> bool {
        self.wx
    }

    fn hits_protected(&self, host: &Range) -> bool {
        self.protected.iter().any(|p| p.0.overlaps(host))
    }

    /// Map a guest-physical range to a host-physical range with the given access rights. The guest
    /// supplies both ranges — and is UNTRUSTED — so the only thing standing between it and enclave RAM
    /// is these checks, which can never be bypassed because they are applied here, in the second-level
    /// translation, not in the guest. `perms` is likewise enforced below the guest: a mapping the guest
    /// received read-only stays read-only no matter what its own page tables say.
    pub fn map(&mut self, guest: Range, host: Range, perms: Perms) -> Result<(), MapError> {
        self.map_guest_wx(guest, host, perms, false)
    }

    /// [`Ept::map`] for a caller that MAY be granted write+execute (GUEST-WX-1: the kernel passes `true` only when the EPT capability carries the named right). With `allow_wx` false this is
    /// exactly `map`: W^X is refused here, below the guest, where it cannot undo it.
    pub fn map_guest_wx(&mut self, guest: Range, host: Range, perms: Perms, allow_wx: bool) -> Result<(), MapError> {
        if guest.is_empty() || host.is_empty() || guest.len() != host.len() {
            return Err(MapError::Invalid);
        }
        if perms.is_write_execute() && !allow_wx {
            // W^X, enforced where the guest cannot undo it: no page is ever both writable and runnable (a guest-RAM mapping needs the named right).
            return Err(MapError::WriteExecute);
        }
        if self.hits_protected(&host) {
            return Err(MapError::HitsProtected); // <-- enclave RAM is unreachable, by construction
        }
        if self.maps.iter().any(|m| m.guest.overlaps(&guest)) {
            return Err(MapError::AlreadyMapped);
        }
        if perms.is_write_execute() {
            self.wx = true;
        }
        self.maps.push(Mapping { guest, host, perms });
        Ok(())
    }

    /// Remove the mapping that starts exactly at guest-physical `guest_start` (and was made with that start). `true` if one was removed. B14: a revoked frame must
    /// take its guest mapping with it.
    pub fn unmap(&mut self, guest_start: u64) -> bool {
        let n = self.maps.len();
        self.maps.retain(|m| m.guest.start != guest_start);
        self.maps.len() != n
    }

    /// Every mapping as `(guest start, host start, length, perms)`, in the order they were made.
    pub fn mappings(&self) -> Vec<(u64, u64, u64, Perms)> {
        self.maps.iter().map(|m| (m.guest.start, m.host.start, m.guest.len(), m.perms)).collect()
    }

    /// Translate a guest-physical address to host-physical, or `None` if unmapped (a guest fault).
    /// This is the ADDRESS-only lookup; it does not check permissions — use [`Ept::access`] for that.
    pub fn translate(&self, guest_addr: u64) -> Option<u64> {
        for m in &self.maps {
            if m.guest.contains(guest_addr) {
                return Some(m.host.start + (guest_addr - m.guest.start));
            }
        }
        None
    }

    /// Translate AND authorize a guest access, exactly as the hardware EPT walk would. Returns the
    /// host-physical address only when a mapping covers the address and its permissions permit
    /// `access`; otherwise the specific fault a real EPT violation distinguishes — [`AccessFault::Unmapped`]
    /// (nothing there) versus [`AccessFault::Protection`] (there, but this access is not allowed). A guest
    /// trying to execute a data page, or write a read-only one, gets `Protection` here, not silent success.
    pub fn access(&self, guest_addr: u64, access: Access) -> Result<u64, AccessFault> {
        for m in &self.maps {
            if m.guest.contains(guest_addr) {
                if m.perms.allows(access) {
                    return Ok(m.host.start + (guest_addr - m.guest.start));
                }
                return Err(AccessFault::Protection);
            }
        }
        Err(AccessFault::Unmapped)
    }

    /// True iff any protected host address is reachable from the guest (must ALWAYS be false).
    pub fn any_protected_reachable(&self) -> bool {
        self.maps.iter().any(|m| self.hits_protected(&m.host))
    }
}

// ── EPT hardware encoding (Intel SDM Vol.3 §28.2.2, §24.6.11) ────────────────────────────────────
// The `Ept` above is the logic model — which guest range reaches which host range, and with what
// rights. This is the format the CPU's page-miss handler actually walks: the 64-bit EPT paging-
// structure entries, and the EPT pointer the VMCS loads. It exists as pure primitives (like
// `assess_vmx`/`vmcs_field`) so the encoding is tested before the HAL builds real tables in physical
// memory. The link between the two layers is deliberate: `Perms` maps straight onto bits 2:0 here.

/// EPT entry bit 0 — read access. Unlike an ordinary PTE there is NO separate present bit: an entry is
/// "present" exactly when any of read/write/execute is set, so an all-zero entry is not-present.
pub const EPT_READ: u64 = 1 << 0;
/// EPT entry bit 1 — write access.
pub const EPT_WRITE: u64 = 1 << 1;
/// EPT entry bit 2 — execute access (supervisor).
pub const EPT_EXECUTE: u64 = 1 << 2;
/// Low bit position of the 3-bit EPT memory type (bits 5:3) in a leaf entry / the EPTP.
pub const EPT_MEMTYPE_SHIFT: u64 = 3;
/// Leaf-entry bit 7 — this entry maps a large page (set at the PDPTE/PDE level, clear at the PTE level).
pub const EPT_LARGE_PAGE: u64 = 1 << 7;
/// EPTP bit 6 — enable accessed/dirty flags in EPT entries.
pub const EPTP_ENABLE_AD: u64 = 1 << 6;
/// Physical-address field (bits 12..51, 4 KiB-aligned) shared by EPT entries and the EPTP.
pub const EPT_PHYS_MASK: u64 = 0x000F_FFFF_FFFF_F000;

/// EPT memory type: uncacheable.
pub const EPT_MT_UC: u8 = 0;
/// EPT memory type: write-back (the normal choice for RAM).
pub const EPT_MT_WB: u8 = 6;

/// Why an EPT entry / EPTP could not be encoded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EptEncodeError {
    /// The physical address is not 4 KiB-aligned or does not fit the address field.
    Misaligned,
    /// The memory type is not one the paging structures accept (only UC=0 or WB=6 here).
    BadMemoryType,
    /// The entry asked for write AND execute — refused by W^X, exactly as [`Ept::map`] does.
    WriteExecute,
    /// A leaf entry with no access bits set — that is a not-present entry (encode 0), never an error to
    /// map a real page to, so it is refused rather than silently producing a dead entry.
    NotPresent,
    /// The EPT page-walk length is not one the CPU supports (only 4-level walks exist today).
    BadWalkLength,
}

/// The read/write/execute bits (2:0) for a set of [`Perms`]. This is the exact point where the logic
/// model's rights become hardware bits.
pub const fn ept_perm_bits(perms: Perms) -> u64 {
    let mut bits = 0;
    if perms.read {
        bits |= EPT_READ;
    }
    if perms.write {
        bits |= EPT_WRITE;
    }
    if perms.execute {
        bits |= EPT_EXECUTE;
    }
    bits
}

fn memtype_ok(mt: u8) -> bool {
    mt == EPT_MT_UC || mt == EPT_MT_WB
}

/// Encode a 4 KiB leaf EPT entry mapping guest-physical to `host_phys` with `perms` and `memory_type`.
///
/// Validates alignment, the memory type, and W^X (a writable+executable page is refused here too, so a
/// caller cannot bypass the invariant by building an entry directly). All-false `perms` is refused as
/// [`EptEncodeError::NotPresent`] — a present leaf must grant at least one access.
pub fn ept_leaf_entry(host_phys: u64, perms: Perms, memory_type: u8) -> Result<u64, EptEncodeError> {
    ept_leaf_entry_with(host_phys, perms, memory_type, false)
}

/// [`ept_leaf_entry`] for a space that was explicitly made a GUEST-RAM space: a write+execute leaf is encoded instead of refused (everything else is identical).
pub fn ept_leaf_entry_wx(host_phys: u64, perms: Perms, memory_type: u8) -> Result<u64, EptEncodeError> {
    ept_leaf_entry_with(host_phys, perms, memory_type, true)
}

fn ept_leaf_entry_with(host_phys: u64, perms: Perms, memory_type: u8, allow_wx: bool) -> Result<u64, EptEncodeError> {
    if host_phys & !EPT_PHYS_MASK != 0 {
        return Err(EptEncodeError::Misaligned);
    }
    if !memtype_ok(memory_type) {
        return Err(EptEncodeError::BadMemoryType);
    }
    if perms.write && perms.execute && !allow_wx {
        return Err(EptEncodeError::WriteExecute);
    }
    let rwx = ept_perm_bits(perms);
    if rwx == 0 {
        return Err(EptEncodeError::NotPresent);
    }
    Ok(rwx | ((memory_type as u64) << EPT_MEMTYPE_SHIFT) | host_phys)
}

/// Encode the EPT pointer the VMCS `EPT_POINTER` field takes: the memory type (bits 2:0), the page-walk
/// length minus one (bits 5:3), an optional accessed/dirty enable (bit 6), and the 4 KiB-aligned
/// physical address of the top-level EPT PML4 (bits 12..51). `walk_length` is the real level count
/// (4 on every current CPU), encoded as length-1 per the SDM.
pub fn eptp(
    pml4_phys: u64,
    memory_type: u8,
    walk_length: u8,
    enable_ad: bool,
) -> Result<u64, EptEncodeError> {
    if pml4_phys & !EPT_PHYS_MASK != 0 {
        return Err(EptEncodeError::Misaligned);
    }
    if !memtype_ok(memory_type) {
        return Err(EptEncodeError::BadMemoryType);
    }
    if walk_length != 4 {
        return Err(EptEncodeError::BadWalkLength);
    }
    let mut v = (memory_type as u64) | (((walk_length as u64) - 1) << EPT_MEMTYPE_SHIFT) | pml4_phys;
    if enable_ad {
        v |= EPTP_ENABLE_AD;
    }
    Ok(v)
}

/// The physical address held in an EPT entry or EPTP (bits 12..51).
pub const fn ept_phys(entry_or_eptp: u64) -> u64 {
    entry_or_eptp & EPT_PHYS_MASK
}

/// Recover the [`Perms`] from an EPT entry's read/write/execute bits.
pub const fn ept_entry_perms(entry: u64) -> Perms {
    Perms {
        read: entry & EPT_READ != 0,
        write: entry & EPT_WRITE != 0,
        execute: entry & EPT_EXECUTE != 0,
    }
}

// ── EXECUTE-ONLY EPT (XOM) — the capability gate, and the reason it is not optional ───────────────
// `ept_leaf_entry` will happily encode `Perms::x()` as bits 2:0 = 0b100, because W^X is the only
// combination it refuses. On silicon that supports execute-only EPT translations that entry means
// exactly what it says. On silicon that does NOT, the SAME entry is an EPT MISCONFIGURATION (SDM
// Vol.3 §28.2.3.1: "If bit 0 of IA32_VMX_EPT_VPID_CAP is 0, an EPT paging-structure entry with bit
// 0 clear and bit 2 set is misconfigured"), and the guest access exits with basic reason 49 instead
// of 48. Both look like "the access faulted". A control that accepted either would report XOM
// working on a CPU that does not have it — the silently-narrowed-measurement shape this tree keeps
// finding. Hence: read the MSR, decide, and REFUSE to encode rather than emit a bad entry.

/// `IA32_VMX_EPT_VPID_CAP` (SDM Vol.3 Appendix A.10) — the MSR that reports which EPT and VPID
/// features this processor implements. Read it BEFORE building any execute-only mapping.
pub const MSR_IA32_VMX_EPT_VPID_CAP: u32 = 0x48C;

/// `IA32_VMX_EPT_VPID_CAP` bit 0 — "execute-only translations supported": the processor allows an
/// EPT paging-structure entry with execute permitted and read NOT permitted.
pub const EPT_VPID_CAP_EXECUTE_ONLY: u64 = 1 << 0;

/// `IA32_VMX_EPT_VPID_CAP` bit 6 — a 4-level EPT page walk is supported (the only walk length any
/// current CPU offers, and the one [`eptp`] accepts).
pub const EPT_VPID_CAP_WALK_LENGTH_4: u64 = 1 << 6;

/// Whether this processor can express EXECUTE-ONLY second-level translations, from the value read
/// out of [`MSR_IA32_VMX_EPT_VPID_CAP`].
///
/// MEASURED 2026-09-08 on the test server's Xeon E3-1220 v3 (Haswell): the MSR reads
/// `0x0000_0f01_0633_4141`, whose bit 0 is SET — so execute-only EPT is available on the hardware
/// this tree actually boots on. That number is a unit test below, not a comment: it is the exact
/// bit pattern the silicon returned, and the test would fail if this decoder were changed to read
/// the wrong bit.
pub const fn ept_execute_only_supported(ept_vpid_cap: u64) -> bool {
    ept_vpid_cap & EPT_VPID_CAP_EXECUTE_ONLY != 0
}

/// Whether this processor supports the 4-level EPT walk [`eptp`] encodes.
pub const fn ept_walk_length_4_supported(ept_vpid_cap: u64) -> bool {
    ept_vpid_cap & EPT_VPID_CAP_WALK_LENGTH_4 != 0
}

// ── EPT-violation EXIT QUALIFICATION (SDM Vol.3 Table 28-7) ───────────────────────────────────────
// The 64-bit qualification is what turns "reason 48" into a measurement. It says BOTH what the guest
// tried (bits 2:0) AND what the entry permitted at the time (bits 5:3). The second half is the one
// that matters here: the CPU itself reports whether the page was readable, so an execute-only denial
// is witnessed by the hardware rather than inferred from what we believe we wrote.

/// EPT-violation qualification bit 0 — the access was a data READ.
pub const EPTQ_ACCESS_READ: u64 = 1 << 0;
/// EPT-violation qualification bit 1 — the access was a data WRITE.
pub const EPTQ_ACCESS_WRITE: u64 = 1 << 1;
/// EPT-violation qualification bit 2 — the access was an INSTRUCTION FETCH.
pub const EPTQ_ACCESS_FETCH: u64 = 1 << 2;
/// EPT-violation qualification bit 3 — the EPT entry permitted READ.
pub const EPTQ_PERM_READ: u64 = 1 << 3;
/// EPT-violation qualification bit 4 — the EPT entry permitted WRITE.
pub const EPTQ_PERM_WRITE: u64 = 1 << 4;
/// EPT-violation qualification bit 5 — the EPT entry permitted EXECUTE.
pub const EPTQ_PERM_EXECUTE: u64 = 1 << 5;
/// EPT-violation qualification bit 7 — the guest-linear address field is valid.
pub const EPTQ_LINEAR_VALID: u64 = 1 << 7;
/// EPT-violation qualification bit 8 — the faulting access was to the guest-physical page ITSELF,
/// not to a paging-structure entry encountered while translating it. CLEAR means the fault happened
/// DURING THE GUEST PAGE WALK, which is a different event on a different frame — the distinction
/// that made the 2026-09-07 negative-control probe report `false` instead of banking a false pass.
pub const EPTQ_FINAL_TRANSLATION: u64 = 1 << 8;

/// What the guest tried, and what the EPT entry allowed, decoded out of an EPT-violation
/// qualification. `attempted` is the access; `permitted` is the entry's rights as the CPU saw them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EptViolationFacts {
    /// The access the guest attempted, as [`Perms`]-shaped flags (at most one is normally set).
    pub attempted: Perms,
    /// The rights the EPT entry actually carried at the moment of the fault.
    pub permitted: Perms,
    /// Bit 7 — the guest-linear address is valid.
    pub linear_valid: bool,
    /// Bit 8 — the fault was on the final translation, NOT on a paging-structure access.
    pub final_translation: bool,
}

/// Decode an EPT-violation `EXIT_QUALIFICATION`.
pub const fn ept_violation_facts(qualification: u64) -> EptViolationFacts {
    EptViolationFacts {
        attempted: Perms {
            read: qualification & EPTQ_ACCESS_READ != 0,
            write: qualification & EPTQ_ACCESS_WRITE != 0,
            execute: qualification & EPTQ_ACCESS_FETCH != 0,
        },
        permitted: Perms {
            read: qualification & EPTQ_PERM_READ != 0,
            write: qualification & EPTQ_PERM_WRITE != 0,
            execute: qualification & EPTQ_PERM_EXECUTE != 0,
        },
        linear_valid: qualification & EPTQ_LINEAR_VALID != 0,
        final_translation: qualification & EPTQ_FINAL_TRANSLATION != 0,
    }
}

/// Whether this qualification is the signature of an EXECUTE-ONLY PAGE REFUSING A DATA READ: the
/// guest attempted a read (and only a read), the entry permitted execute but NOT read and NOT
/// write, and the fault was taken on the final translation rather than inside the page walk.
///
/// Every clause is load-bearing. Dropping the `permitted` half would accept a violation on an
/// unmapped page; dropping [`EPTQ_FINAL_TRANSLATION`] would accept the paging-walk fault that the
/// 2026-09-07 probe produced (qualification `0x81`, bit 8 clear) on a completely different frame.
pub const fn ept_violation_is_execute_only_read_denial(qualification: u64) -> bool {
    let f = ept_violation_facts(qualification);
    f.attempted.read
        && !f.attempted.write
        && !f.attempted.execute
        && f.permitted.is_execute_only()
        && f.final_translation
}

/// Why a capability-gated EPT leaf could not be encoded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EptGateError {
    /// The perms are fine and the CPU is fine, but the entry itself does not encode — the reason is
    /// carried through unchanged from [`ept_leaf_entry`].
    Encode(EptEncodeError),
    /// The mapping is EXECUTE-ONLY and `IA32_VMX_EPT_VPID_CAP` bit 0 is CLEAR on this processor.
    /// Emitting the entry anyway would produce an EPT misconfiguration (VM-exit basic reason 49),
    /// which is a broken hypervisor rather than a denied read.
    ExecuteOnlyUnsupported,
}

/// [`ept_leaf_entry`], with the one check the encoder cannot make on its own: that this PROCESSOR
/// implements execute-only translations before an execute-only entry is handed to it.
///
/// `ept_vpid_cap` is the raw [`MSR_IA32_VMX_EPT_VPID_CAP`] value. Non-execute-only mappings pass
/// straight through, so this is a safe drop-in wherever the capability is already in hand.
pub fn ept_leaf_entry_gated(
    host_phys: u64,
    perms: Perms,
    memory_type: u8,
    ept_vpid_cap: u64,
) -> Result<u64, EptGateError> {
    if perms.is_execute_only() && !ept_execute_only_supported(ept_vpid_cap) {
        return Err(EptGateError::ExecuteOnlyUnsupported);
    }
    ept_leaf_entry(host_phys, perms, memory_type).map_err(EptGateError::Encode)
}

// ── EPT page-table BUILDER (assemble a real 4-level PML4→PDPT→PD→PT tree) ─────────────────────────
// The encoders above make individual entries; this walks the `Ept` model's mappings and lays out the
// actual multi-level tables the CPU's page-miss handler traverses. It is the last pure-logic step
// before `synthyrion_hal` writes these tables into physical RAM and points a VMCS EPT_POINTER at the root.
// A guest-physical address is split into four 9-bit table indices plus a 12-bit page offset.

const IDX_BITS: u64 = 0x1FF; // 9 bits select one of 512 entries
const PAGE: u64 = 0x1000; // 4 KiB
const LARGE: u64 = 0x20_0000; // 2 MiB (one page-directory leaf)
const GPA_BITS: u32 = 48; // a 4-level walk addresses 2^48 guest-physical bytes

const fn pml4_index(gpa: u64) -> usize {
    ((gpa >> 39) & IDX_BITS) as usize
}
const fn pdpt_index(gpa: u64) -> usize {
    ((gpa >> 30) & IDX_BITS) as usize
}
const fn pd_index(gpa: u64) -> usize {
    ((gpa >> 21) & IDX_BITS) as usize
}
const fn pt_index(gpa: u64) -> usize {
    ((gpa >> 12) & IDX_BITS) as usize
}

/// Supplies zeroed, 4 KiB-aligned physical frames for the page tables. The kernel's real frame
/// allocator implements this; a test can back it with a bump allocator. Returning `None` means out of
/// memory, which the builder surfaces rather than papering over.
pub trait FrameAllocator {
    fn alloc_frame(&mut self) -> Option<u64>;
}

/// The assembled EPT paging structures: the root PML4 frame, and every table's 512-entry contents keyed
/// by the physical frame it lives in. The HAL writes each `[u64; 512]` to its frame address, then builds
/// an EPTP from `pml4` (see [`eptp`]) for the VMCS. Kept as data (not raw memory writes) so the layout is
/// verifiable in a host test via [`EptTables::translate`].
pub struct EptTables {
    pub pml4: u64,
    pub tables: BTreeMap<u64, [u64; 512]>,
}

/// Why an EPT tree could not be assembled.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BuildError {
    /// The frame allocator ran out of frames.
    OutOfFrames,
    /// A mapping's guest or host base, or its length, is not 4 KiB-aligned — EPT is page-granular.
    Misaligned,
    /// A guest-physical address exceeds the 2^48 a 4-level walk can address.
    AddressTooLarge,
    /// A leaf entry could not be encoded (bad memory type, W^X, etc.).
    Encode(EptEncodeError),
}

impl EptTables {
    /// Descend a parent table's `idx` entry to its child table frame, allocating and linking the child
    /// (as a present R/W/X directory entry) when it does not yet exist. Intermediate entries set all
    /// three access bits: they only grant TRAVERSAL — the effective right is the AND down the walk, so
    /// the leaf's permissions are what actually restrict a page. W^X applies to leaves (pages), not to
    /// directory entries, which is why this is exempt.
    fn descend<A: FrameAllocator>(
        &mut self,
        alloc: &mut A,
        parent: u64,
        idx: usize,
    ) -> Result<u64, BuildError> {
        let existing = self.tables.get(&parent).map(|t| t[idx]).unwrap_or(0);
        if existing & EPT_LARGE_PAGE != 0 {
            return Err(BuildError::Misaligned); // a large leaf, not a table: a 4 KiB mapping cannot descend through it
        }
        if existing != 0 {
            return Ok(ept_phys(existing));
        }
        let child = alloc.alloc_frame().ok_or(BuildError::OutOfFrames)?;
        self.tables.insert(child, [0u64; 512]);
        if let Some(t) = self.tables.get_mut(&parent) {
            t[idx] = child | EPT_READ | EPT_WRITE | EPT_EXECUTE;
        }
        Ok(child)
    }

    /// Walk the assembled tables to translate a guest-physical address to host-physical, exactly as the
    /// hardware would — the verification hook proving the layout matches the model it was built from.
    /// `None` for any unmapped level.
    pub fn translate(&self, gpa: u64) -> Option<u64> {
        let mut frame = self.pml4;
        for shift in [39u32, 30, 21] {
            let e = self.tables.get(&frame)?[((gpa >> shift) & IDX_BITS) as usize];
            if e == 0 {
                return None;
            }
            if shift == 21 && e & EPT_LARGE_PAGE != 0 {
                return Some(ept_phys(e) + (gpa & (LARGE - 1))); // a 2 MiB leaf
            }
            frame = ept_phys(e);
        }
        let pte = self.tables.get(&frame)?[pt_index(gpa)];
        if pte == 0 {
            return None;
        }
        Some(ept_phys(pte) + (gpa & (PAGE - 1)))
    }

    /// The [`Perms`] on the leaf covering `gpa`, or `None` if unmapped — lets a test confirm the built
    /// leaf carries the rights the model asked for.
    pub fn leaf_perms(&self, gpa: u64) -> Option<Perms> {
        let mut frame = self.pml4;
        for shift in [39u32, 30, 21] {
            let e = self.tables.get(&frame)?[((gpa >> shift) & IDX_BITS) as usize];
            if e == 0 {
                return None;
            }
            if shift == 21 && e & EPT_LARGE_PAGE != 0 {
                return Some(ept_entry_perms(e)); // a 2 MiB leaf carries its own permissions
            }
            frame = ept_phys(e);
        }
        let pte = self.tables.get(&frame)?[pt_index(gpa)];
        if pte == 0 {
            return None;
        }
        Some(ept_entry_perms(pte))
    }

    /// How many physical frames the tree occupies (root + directories + leaf tables) — the memory cost.
    pub fn frame_count(&self) -> usize {
        self.tables.len()
    }

    /// The EPT pointer the VMCS `EPT_POINTER` field takes for THIS assembled tree — the encoded
    /// [`eptp`] over the PML4 root ([`Self::pml4`]). This is the single call that connects a built EPT
    /// to a VMCS: a 4-level walk (the only length current CPUs implement) carrying the given leaf
    /// memory type. It errors only if the root frame is not 4 KiB-aligned or the memory type is not one
    /// EPT accepts — the same validation [`eptp`] applies to any address, applied here to the root the
    /// allocator actually handed out, so a caller cannot point a VMCS at a malformed root.
    pub fn eptp(&self, memory_type: u8, enable_ad: bool) -> Result<u64, EptEncodeError> {
        eptp(self.pml4, memory_type, 4, enable_ad)
    }
}

impl Ept {
    /// Assemble the real 4-level EPT paging structures for this model's mappings, drawing table frames
    /// from `alloc` and giving every leaf the `memory_type` (WB for RAM, UC for MMIO). Adjacent mappings
    /// share upper-level tables automatically, so the tree costs no more than the address space needs.
    ///
    /// Every mapping must be 4 KiB-aligned (base and length); EPT cannot map a sub-page. The enclave-
    /// exclusion invariant is already upheld by [`Ept::map`], so no protected host frame can appear in a
    /// leaf here — the property carries from the model into the tables unchanged.
    pub fn build_tables<A: FrameAllocator>(
        &self,
        alloc: &mut A,
        memory_type: u8,
    ) -> Result<EptTables, BuildError> {
        if !memtype_ok(memory_type) {
            return Err(BuildError::Encode(EptEncodeError::BadMemoryType));
        }
        let root = alloc.alloc_frame().ok_or(BuildError::OutOfFrames)?;
        let mut out = EptTables { pml4: root, tables: BTreeMap::new() };
        out.tables.insert(root, [0u64; 512]);

        for m in &self.maps {
            if m.guest.start & (PAGE - 1) != 0 || m.host.start & (PAGE - 1) != 0
                || m.guest.len() & (PAGE - 1) != 0
            {
                return Err(BuildError::Misaligned);
            }
            let mut off = 0u64;
            while off < m.guest.len() {
                let gpa = m.guest.start + off;
                let hpa = m.host.start + off;
                if gpa >> GPA_BITS != 0 {
                    return Err(BuildError::AddressTooLarge);
                }
                let pdpt = out.descend(alloc, root, pml4_index(gpa))?;
                let pd = out.descend(alloc, pdpt, pdpt_index(gpa))?;
                // F27a U2b: a 2 MiB-aligned run of at least 2 MiB (guest AND host) is ONE page-directory leaf (PS = 1), not 512 table leaves: a hundred-MiB guest costs a handful of table pages.
                if gpa & (LARGE - 1) == 0 && hpa & (LARGE - 1) == 0 && m.guest.len() - off >= LARGE {
                    if out.tables.get(&pd).map(|t| t[pd_index(gpa)]).unwrap_or(0) != 0 {
                        return Err(BuildError::Misaligned); // a table already hangs here: overlapping mappings (the model refuses them, so this cannot happen)
                    }
                    let leaf = ept_leaf_entry_with(hpa, m.perms, memory_type, self.wx).map_err(BuildError::Encode)? | EPT_LARGE_PAGE;
                    if let Some(t) = out.tables.get_mut(&pd) {
                        t[pd_index(gpa)] = leaf;
                    }
                    off += LARGE;
                    continue;
                }
                let pt = out.descend(alloc, pd, pd_index(gpa))?;
                let leaf = ept_leaf_entry_with(hpa, m.perms, memory_type, self.wx).map_err(BuildError::Encode)?;
                if let Some(t) = out.tables.get_mut(&pt) {
                    t[pt_index(gpa)] = leaf;
                }
                off += PAGE;
            }
        }
        Ok(out)
    }
}

// ── VMX capability assessment (work-order item (c): the Type-1 hypervisor) ──────────────────────
//
// Before anything can VMXON, two independent gates must both be open: the CPU must implement VT-x
// (CPUID.1:ECX.VMX, bit 5) AND firmware's IA32_FEATURE_CONTROL MSR (0x3A) must permit it. That MSR
// has a LOCK bit (0) that, once set, can never be cleared except by a platform reset — so if firmware
// locked it with the VMXON-outside-SMX enable bit (2) clear, VMX is permanently unavailable this boot,
// no matter what CPUID says. This is pure bit decoding of values the HAL will read for real
// (`synthyrion_hal::cpuid(1, 0)` and `synthyrion_hal::read_msr(0x3A)`); the actual VMXON/VMCS/VM-entry sequence is
// the next increment, gated on this returning `Ready`.

/// CPUID.1:ECX bit 5 — VMX (Intel VT-x) is implemented.
const CPUID1_ECX_VMX: u32 = 1 << 5;
/// IA32_FEATURE_CONTROL bit 0 — the MSR is locked; writes to bits 1/2 now #GP.
const FEATURE_CONTROL_LOCK: u64 = 1 << 0;
/// IA32_FEATURE_CONTROL bit 2 — VMXON is permitted outside SMX (the normal, non-TXT case).
const FEATURE_CONTROL_VMXON_OUTSIDE_SMX: u64 = 1 << 2;

/// The result of checking whether this CPU, right now, may execute VMXON.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VmxReadiness {
    /// CPUID reports no VT-x support at all — nothing else matters.
    NotSupported,
    /// VT-x is present and firmware has not locked `IA32_FEATURE_CONTROL` yet — the OS itself may
    /// still set the lock + enable bits (typically via `write_msr`) before calling VMXON.
    UnlockedByFirmware,
    /// VT-x is present, firmware locked the MSR, and left VMXON enabled — VMXON is legal now.
    Ready,
    /// VT-x is present, firmware locked the MSR, and left VMXON *disabled* — permanently
    /// unavailable until the next platform reset; the OS cannot override a firmware lock.
    LockedDisabled,
}

/// Decide [`VmxReadiness`] from the raw `CPUID.1:ECX` value and the raw `IA32_FEATURE_CONTROL` MSR
/// value. Both are read verbatim by the HAL (`synthyrion_hal::cpuid(1, 0).2` and `synthyrion_hal::read_msr(0x3A)`)
/// and handed in here so the decision itself stays `#![forbid(unsafe_code)]` and unit-testable.
pub fn assess_vmx(cpuid1_ecx: u32, feature_control_msr: u64) -> VmxReadiness {
    if cpuid1_ecx & CPUID1_ECX_VMX == 0 {
        return VmxReadiness::NotSupported;
    }
    if feature_control_msr & FEATURE_CONTROL_LOCK == 0 {
        return VmxReadiness::UnlockedByFirmware;
    }
    if feature_control_msr & FEATURE_CONTROL_VMXON_OUTSIDE_SMX != 0 {
        VmxReadiness::Ready
    } else {
        VmxReadiness::LockedDisabled
    }
}

// ── VMCS construction LOGIC (work-order item (c), second increment) ────────────────────────────
//
// `assess_vmx` answers "may we VMXON at all?". Given `Ready`, the next real steps are (1) size the
// VMXON/VMCS regions correctly and (2) decide what to put in every "capability-constrained" VM-execution
// control field. Both are pure bit arithmetic over MSR values the HAL reads — kept here, unit-tested,
// with the actual VMXON/VMCLEAR/VMPTRLD/VMWRITE/VMLAUNCH *instructions* landing in `synthyrion_hal` (the only
// crate allowed to execute them, since a wrong encoding there can fault or misconfigure the CPU).

/// IA32_VMX_BASIC MSR index (0x480). Reports the VMCS revision ID, region size, and capability-MSR shape.
pub const MSR_IA32_VMX_BASIC: u32 = 0x480;

/// Extract the VMCS revision identifier (bits 30:0 of `IA32_VMX_BASIC`) that must be written into the
/// first 31 bits of BOTH the VMXON region and every VMCS region before it may be VMCLEARed/VMPTRLDed —
/// the CPU refuses to operate on a region whose revision ID does not match this value (SDM Vol.3 §25.11.5,
/// §31.5). Bit 31 of that field is reserved and always 0, so a `u32` mask suffices.
#[inline]
pub const fn vmcs_revision_id(ia32_vmx_basic: u64) -> u32 {
    (ia32_vmx_basic as u32) & 0x7FFF_FFFF
}

/// The VMXON/VMCS region size in bytes (bits 44:32 of `IA32_VMX_BASIC`) — never more than one page on any
/// shipping CPU, but read from the MSR rather than assumed, per the SDM's own recommendation.
#[inline]
pub const fn vmcs_region_size(ia32_vmx_basic: u64) -> u32 {
    ((ia32_vmx_basic >> 32) & 0x1FFF) as u32
}

/// True when bit 55 of `IA32_VMX_BASIC` is set — the CPU offers the "true" capability MSRs
/// (`IA32_VMX_TRUE_*_CTLS`, 0x48D..0x490) which supersede the legacy ones (0x481..0x484) for the four
/// controls that have a true variant. Newer software should prefer the true MSR whenever this is set
/// (SDM Vol.3 §A.3.1); the legacy MSR remains correct on CPUs where it is clear.
#[inline]
pub const fn has_true_capability_msrs(ia32_vmx_basic: u64) -> bool {
    ia32_vmx_basic & (1 << 55) != 0
}

/// Resolve a *desired* 32-bit VM-execution/entry/exit control value against one VMX capability MSR
/// (e.g. `IA32_VMX_PINBASED_CTLS`, `IA32_VMX_TRUE_PROCBASED_CTLS`, …), per SDM Vol.3 §A.3.1: the low 32
/// bits of the MSR name bits that MUST be 1 (a CPU errata/requirement, not optional), and the high 32
/// bits name bits that MAY be 1 (clear there ⇒ the CPU does not implement that control and it MUST be
/// 0). A control the caller never asked for can still come back set (CPU-mandated), and a control the
/// caller asked for can still come back clear (CPU does not implement it) — the caller must re-check the
/// result before relying on a bit, exactly as real VMM init code does.
#[inline]
pub const fn resolve_controls(desired: u32, capability_msr: u64) -> u32 {
    let must_be_1 = capability_msr as u32;
    let may_be_1 = (capability_msr >> 32) as u32;
    (desired & may_be_1) | must_be_1
}

/// True iff `resolved` (the output of [`resolve_controls`]) actually contains every bit the caller
/// wanted in `desired` — i.e. the CPU did not silently drop a control the caller required. Callers that
/// need a specific control (EPT, unrestricted guest, …) should check this rather than assume success.
#[inline]
pub const fn controls_satisfy(desired: u32, resolved: u32) -> bool {
    resolved & desired == desired
}

/// A curated subset of VMCS component encodings (SDM Vol.3 Appendix B) — the fields needed to get a
/// minimal guest into VM-entry: the control fields that select what the VM-exit reason space looks like,
/// plus guest/host CR0/CR3/CR4, RIP, RSP, RFLAGS, and the link pointer every VMCS must set to
/// `0xFFFF_FFFF_FFFF_FFFF` (unused VMCS shadowing) before VM-entry, or entry fails immediately. Widened
/// as later increments need more fields (segment state, MSR bitmaps, EPTP, …).
pub mod vmcs_field {
    // 16-bit control field.
    pub const VIRTUAL_PROCESSOR_ID: u64 = 0x0000;
    // 32-bit control fields.
    pub const PIN_BASED_VM_EXEC_CONTROL: u64 = 0x4000;
    pub const CPU_BASED_VM_EXEC_CONTROL: u64 = 0x4002;
    pub const EXCEPTION_BITMAP: u64 = 0x4004;
    pub const VM_EXIT_CONTROLS: u64 = 0x400C;
    pub const VM_ENTRY_CONTROLS: u64 = 0x4012;
    pub const SECONDARY_VM_EXEC_CONTROL: u64 = 0x401E;
    // 64-bit control fields (full width; the low/high split some crates use is unneeded once VMWRITE
    // takes a native u64, which it does here).
    pub const EPT_POINTER: u64 = 0x201A;
    pub const VMCS_LINK_POINTER: u64 = 0x2800;
    // Natural-width guest-state fields.
    pub const GUEST_CR0: u64 = 0x6800;
    pub const GUEST_CR3: u64 = 0x6802;
    pub const GUEST_CR4: u64 = 0x6804;
    pub const GUEST_RSP: u64 = 0x681C;
    pub const GUEST_RIP: u64 = 0x681E;
    pub const GUEST_RFLAGS: u64 = 0x6820;
    // Natural-width host-state fields.
    pub const HOST_CR0: u64 = 0x6C00;
    pub const HOST_CR3: u64 = 0x6C02;
    pub const HOST_CR4: u64 = 0x6C04;
    pub const HOST_FS_BASE: u64 = 0x6C06;
    pub const HOST_GS_BASE: u64 = 0x6C08;
    pub const HOST_TR_BASE: u64 = 0x6C0A;
    pub const HOST_GDTR_BASE: u64 = 0x6C0C;
    pub const HOST_IDTR_BASE: u64 = 0x6C0E;
    pub const HOST_RSP: u64 = 0x6C14;
    pub const HOST_RIP: u64 = 0x6C16;

    // ── Guest segment state (16-bit selectors, 32-bit limits/access-rights, natural-width bases) ──
    // VM-entry validates every one of these against the guest-state checks in SDM Vol.3 §26.3.1 — a
    // minimal guest cannot enter without all eight plus GDTR/IDTR, which is why they're added together.
    pub const GUEST_ES_SELECTOR: u64 = 0x0800;
    pub const GUEST_CS_SELECTOR: u64 = 0x0802;
    pub const GUEST_SS_SELECTOR: u64 = 0x0804;
    pub const GUEST_DS_SELECTOR: u64 = 0x0806;
    pub const GUEST_FS_SELECTOR: u64 = 0x0808;
    pub const GUEST_GS_SELECTOR: u64 = 0x080A;
    pub const GUEST_LDTR_SELECTOR: u64 = 0x080C;
    pub const GUEST_TR_SELECTOR: u64 = 0x080E;

    pub const GUEST_ES_LIMIT: u64 = 0x4800;
    pub const GUEST_CS_LIMIT: u64 = 0x4802;
    pub const GUEST_SS_LIMIT: u64 = 0x4804;
    pub const GUEST_DS_LIMIT: u64 = 0x4806;
    pub const GUEST_FS_LIMIT: u64 = 0x4808;
    pub const GUEST_GS_LIMIT: u64 = 0x480A;
    pub const GUEST_LDTR_LIMIT: u64 = 0x480C;
    pub const GUEST_TR_LIMIT: u64 = 0x480E;
    pub const GUEST_GDTR_LIMIT: u64 = 0x4810;
    pub const GUEST_IDTR_LIMIT: u64 = 0x4812;

    pub const GUEST_ES_ACCESS_RIGHTS: u64 = 0x4814;
    pub const GUEST_CS_ACCESS_RIGHTS: u64 = 0x4816;
    pub const GUEST_SS_ACCESS_RIGHTS: u64 = 0x4818;
    pub const GUEST_DS_ACCESS_RIGHTS: u64 = 0x481A;
    pub const GUEST_FS_ACCESS_RIGHTS: u64 = 0x481C;
    pub const GUEST_GS_ACCESS_RIGHTS: u64 = 0x481E;
    pub const GUEST_LDTR_ACCESS_RIGHTS: u64 = 0x4820;
    pub const GUEST_TR_ACCESS_RIGHTS: u64 = 0x4822;

    pub const GUEST_ES_BASE: u64 = 0x6806;
    pub const GUEST_CS_BASE: u64 = 0x6808;
    pub const GUEST_SS_BASE: u64 = 0x680A;
    pub const GUEST_DS_BASE: u64 = 0x680C;
    pub const GUEST_FS_BASE: u64 = 0x680E;
    pub const GUEST_GS_BASE: u64 = 0x6810;
    pub const GUEST_LDTR_BASE: u64 = 0x6812;
    pub const GUEST_TR_BASE: u64 = 0x6814;
    pub const GUEST_GDTR_BASE: u64 = 0x6816;
    pub const GUEST_IDTR_BASE: u64 = 0x6818;

    // Host segment selectors (16-bit; the host has no base/limit/access-rights fields — VM-exit
    // reloads them from the HOST_* descriptor tables the way a real mode switch would).
    pub const HOST_ES_SELECTOR: u64 = 0x0C00;
    pub const HOST_CS_SELECTOR: u64 = 0x0C02;
    pub const HOST_SS_SELECTOR: u64 = 0x0C04;
    pub const HOST_DS_SELECTOR: u64 = 0x0C06;
    pub const HOST_FS_SELECTOR: u64 = 0x0C08;
    pub const HOST_GS_SELECTOR: u64 = 0x0C0A;
    pub const HOST_TR_SELECTOR: u64 = 0x0C0C;

    // ── The fields a REAL VM-entry validates that the EPT-guest builder above never needed ──
    // Added 2026-08-17 by the step-6 measurement lane. `build_vmcs` was written to answer "can the
    // controls be resolved?"; it was never executed, so the fields VM-entry checks but that nobody had
    // to supply were simply absent. VMCLEAR does NOT architecturally zero the VMCS field values (the
    // region's format is implementation-specific — SDM Vol.3 §25.11.5 only fixes the revision ID and the
    // launch state), so every field VM-entry reads must be VMWRITTEN explicitly. These are those fields.
    pub const VM_EXIT_MSR_STORE_COUNT: u64 = 0x400E;
    pub const VM_EXIT_MSR_LOAD_COUNT: u64 = 0x4010;
    pub const VM_ENTRY_MSR_LOAD_COUNT: u64 = 0x4014;
    /// F27a: the physical address of the 4 KiB MSR bitmap (SDM Vol.3 App. B.2.1), and of the VM-exit MSR-store, VM-exit MSR-load and VM-entry MSR-load areas.
    pub const MSR_BITMAPS: u64 = 0x2004;
    pub const VM_EXIT_MSR_STORE_ADDR: u64 = 0x2006;
    pub const VM_EXIT_MSR_LOAD_ADDR: u64 = 0x2008;
    pub const VM_ENTRY_MSR_LOAD_ADDR: u64 = 0x200A;
    /// Bit 31 = "inject an event on entry". MUST be 0 or VM-entry injects garbage.
    pub const VM_ENTRY_INTR_INFO_FIELD: u64 = 0x4016;
    pub const VM_ENTRY_EXCEPTION_ERROR_CODE: u64 = 0x4018;
    pub const VM_ENTRY_INSTRUCTION_LEN: u64 = 0x401A;
    pub const CR3_TARGET_COUNT: u64 = 0x400A;
    pub const TSC_OFFSET: u64 = 0x2010;
    /// Which CR0 bits the guest may NOT own (0 = the guest owns them all — the simplest legal choice).
    pub const CR0_GUEST_HOST_MASK: u64 = 0x6000;
    pub const CR4_GUEST_HOST_MASK: u64 = 0x6002;
    pub const CR0_READ_SHADOW: u64 = 0x6004;
    pub const CR4_READ_SHADOW: u64 = 0x6006;
    /// Blocking by STI / MOV-SS / SMI / NMI. MUST be 0 for a guest entering with interrupts sane.
    pub const GUEST_INTERRUPTIBILITY_STATE: u64 = 0x4824;
    /// 0 = Active. Any other value means the guest enters halted/shutdown and never runs an instruction.
    pub const GUEST_ACTIVITY_STATE: u64 = 0x4826;
    pub const GUEST_IA32_SYSENTER_CS: u64 = 0x482A;
    pub const GUEST_DR7: u64 = 0x681A;
    pub const GUEST_PENDING_DBG_EXCEPTIONS: u64 = 0x6822;
    pub const GUEST_IA32_SYSENTER_ESP: u64 = 0x6824;
    pub const GUEST_IA32_SYSENTER_EIP: u64 = 0x6826;
    pub const GUEST_IA32_EFER: u64 = 0x2806;
    pub const HOST_IA32_EFER: u64 = 0x2C02;
    pub const HOST_IA32_SYSENTER_CS: u64 = 0x4C00;
    pub const HOST_IA32_SYSENTER_ESP: u64 = 0x6C10;
    pub const HOST_IA32_SYSENTER_EIP: u64 = 0x6C12;

    // ── VM-exit information (read-only fields the CPU fills in on the way out) ──
    pub const VM_INSTRUCTION_ERROR: u64 = 0x4400;
    pub const VM_EXIT_REASON: u64 = 0x4402;
    /// IDT-vectoring information (SDM 27.2.4): valid (bit 31) when the VM exit happened DURING delivery of an event through the IDT -- including an event the VM entry injected.
    /// The event was NOT delivered; the VMM must inject it again on the next entry or it is lost. Vector 7:0, type 10:8, error-code valid 11.
    pub const IDT_VECTORING_INFO_FIELD: u64 = 0x4408;
    /// The error code of that interrupted event (meaningful when bit 11 of the information field is set).
    pub const IDT_VECTORING_ERROR_CODE: u64 = 0x440A;
    pub const VM_EXIT_INSTRUCTION_LENGTH: u64 = 0x440C;
    pub const EXIT_QUALIFICATION: u64 = 0x6400;
    /// The GUEST-PHYSICAL address an EPT violation (basic reason 48) or EPT misconfiguration (49)
    /// faulted on — a 64-bit read-only field that exists ONLY because second-level translation does.
    /// Without it an EPT violation names no address and cannot be distinguished from a fault on some
    /// other page, which is exactly what a negative control has to rule out.
    pub const GUEST_PHYSICAL_ADDRESS: u64 = 0x2400;
    pub const GUEST_LINEAR_ADDRESS: u64 = 0x640A;
}

// ── Segment access-rights encoding (SDM Vol.3 §24.4.1, Table 24-2) ──────────────────────────────
// A guest segment register in the VMCS is not the raw descriptor byte — it is unpacked into its own
// 32-bit field so VM-entry can validate it without walking the GDT. This is the same kind of format
// translation `ept_leaf_entry`/`eptp` do for EPT: a typed model here, the exact hardware bit layout
// next to it, tested for a lossless round trip.

const SAR_TYPE_SHIFT: u32 = 0;
const SAR_S_BIT: u32 = 4;
const SAR_DPL_SHIFT: u32 = 5;
const SAR_PRESENT_BIT: u32 = 7;
const SAR_AVL_BIT: u32 = 12;
const SAR_LONG_MODE_BIT: u32 = 13;
const SAR_DB_BIT: u32 = 14;
const SAR_GRANULARITY_BIT: u32 = 15;
const SAR_UNUSABLE_BIT: u32 = 16;

/// A guest segment's access rights, unpacked from the packed 32-bit VMCS encoding. Mirrors the old
/// x86 segment-descriptor access byte plus the granularity/long-mode/DB flag bits and the VMX-only
/// "unusable" bit (set when the segment register holds a value VM-entry should not validate at all —
/// e.g. an all-zero selector loaded by real-mode-style guest code).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SegAccessRights {
    /// 4-bit segment type (descriptor-specific: code/data/system type, same encoding as a legacy
    /// segment descriptor's type field).
    pub segment_type: u8,
    /// S bit: `true` for a code/data segment, `false` for a system segment (LDT, TSS, gate, …).
    pub code_or_data: bool,
    /// Descriptor privilege level, 0..=3.
    pub dpl: u8,
    /// P bit: the segment is present.
    pub present: bool,
    /// AVL bit: software-available, ignored by the CPU.
    pub avl: bool,
    /// L bit: 64-bit code segment. Only meaningful for CS; must be 0 for every other segment.
    pub long_mode: bool,
    /// D/B bit: default operand size (32-bit code) / big (32-bit stack), ignored for 64-bit CS.
    pub db: bool,
    /// G bit: the limit field is in 4 KiB pages rather than bytes.
    pub granularity: bool,
    /// The VMX-only "unusable" bit — sidesteps every other check in this struct when set.
    pub unusable: bool,
}

impl SegAccessRights {
    /// Encode to the packed 32-bit VMCS format (bits above 16 are reserved-zero).
    pub const fn encode(&self) -> u32 {
        let mut v: u32 = 0;
        v |= (self.segment_type as u32 & 0xF) << SAR_TYPE_SHIFT;
        if self.code_or_data {
            v |= 1 << SAR_S_BIT;
        }
        v |= (self.dpl as u32 & 0x3) << SAR_DPL_SHIFT;
        if self.present {
            v |= 1 << SAR_PRESENT_BIT;
        }
        if self.avl {
            v |= 1 << SAR_AVL_BIT;
        }
        if self.long_mode {
            v |= 1 << SAR_LONG_MODE_BIT;
        }
        if self.db {
            v |= 1 << SAR_DB_BIT;
        }
        if self.granularity {
            v |= 1 << SAR_GRANULARITY_BIT;
        }
        if self.unusable {
            v |= 1 << SAR_UNUSABLE_BIT;
        }
        v
    }

    /// Decode from the packed 32-bit VMCS format — the inverse of [`Self::encode`], used to verify a
    /// round trip and to interpret a value read back with `vmread`.
    pub const fn decode(v: u32) -> Self {
        Self {
            segment_type: (v & 0xF) as u8,
            code_or_data: v & (1 << SAR_S_BIT) != 0,
            dpl: ((v >> SAR_DPL_SHIFT) & 0x3) as u8,
            present: v & (1 << SAR_PRESENT_BIT) != 0,
            avl: v & (1 << SAR_AVL_BIT) != 0,
            long_mode: v & (1 << SAR_LONG_MODE_BIT) != 0,
            db: v & (1 << SAR_DB_BIT) != 0,
            granularity: v & (1 << SAR_GRANULARITY_BIT) != 0,
            unusable: v & (1 << SAR_UNUSABLE_BIT) != 0,
        }
    }

    /// A flat 64-bit code segment suitable for a minimal long-mode guest's CS: present, execute/read
    /// (type 0xB), code/data (S=1), DPL 0, long-mode (L=1) — and per SDM Vol.3 §26.3.1.2, D/B MUST be
    /// 0 when L is 1, so it is fixed at `false` here rather than left for a caller to get wrong.
    pub const fn code64() -> Self {
        Self {
            segment_type: 0xB,
            code_or_data: true,
            dpl: 0,
            present: true,
            avl: false,
            long_mode: true,
            db: false,
            granularity: true,
            unusable: false,
        }
    }

    /// A flat read/write data segment (SS/DS/ES/FS/GS in a minimal guest): present, read/write
    /// (type 0x3), code/data, DPL 0, 32-bit (L must be 0 for a data segment).
    pub const fn data() -> Self {
        Self {
            segment_type: 0x3,
            code_or_data: true,
            dpl: 0,
            present: true,
            avl: false,
            long_mode: false,
            db: true,
            granularity: true,
            unusable: false,
        }
    }

    /// A real-mode code segment as the unrestricted-guest VMCS wants it (SDM Vol.3 §26.3.1.2: with unrestricted guest and CR0.PE = 0 the access rights of every segment are the real-mode values):
    /// present, code (type 0xB: execute/read, accessed), S = 1, DPL 0, 16-bit (D/B = 0), byte granularity.
    pub const fn real_code() -> Self {
        Self { segment_type: 0xB, code_or_data: true, dpl: 0, present: true, avl: false, long_mode: false, db: false, granularity: false, unusable: false }
    }

    /// A real-mode data segment: present, read/write (type 0x3), S = 1, DPL 0, 16-bit, byte granularity.
    pub const fn real_data() -> Self {
        Self { segment_type: 0x3, code_or_data: true, dpl: 0, present: true, avl: false, long_mode: false, db: false, granularity: false, unusable: false }
    }

    /// Guest TR: SDM Vol.3 §26.3.1.2 requires TR's unusable bit to always be 0 — unlike LDTR, a guest
    /// can never mark its task register unusable. Type 0xB is a 32-bit TSS (busy); S=0 since TR is a
    /// system-segment selector, not a code/data one.
    pub const fn tr_busy() -> Self {
        Self {
            segment_type: 0xB,
            code_or_data: false,
            dpl: 0,
            present: true,
            avl: false,
            long_mode: false,
            db: false,
            granularity: false,
            unusable: false,
        }
    }

    /// The unusable marker itself (LDTR in a guest that never loads one).
    pub const fn unused() -> Self {
        Self {
            segment_type: 0,
            code_or_data: false,
            dpl: 0,
            present: false,
            avl: false,
            long_mode: false,
            db: false,
            granularity: false,
            unusable: true,
        }
    }
}

/// One segment register's full VMCS state: selector, base, limit, and the unpacked access rights —
/// the four fields VM-entry validates together for CS/SS/DS/ES/FS/GS/LDTR/TR (SDM Vol.3 §26.3.1.2).
#[derive(Clone, Copy, Debug)]
pub struct SegmentState {
    pub selector: u16,
    pub base: u64,
    pub limit: u32,
    pub access_rights: SegAccessRights,
}

impl SegmentState {
    /// A flat 64-bit code segment: base 0, limit covers the full address space (ignored by the CPU in
    /// long mode but still validated at VM-entry per SDM Vol.3 §26.3.1.2, so a real value is supplied).
    pub const fn flat_code64(selector: u16) -> Self {
        Self { selector, base: 0, limit: 0xFFFF_FFFF, access_rights: SegAccessRights::code64() }
    }

    /// A flat read/write data segment, same base/limit convention as [`Self::flat_code64`].
    pub const fn flat_data(selector: u16) -> Self {
        Self { selector, base: 0, limit: 0xFFFF_FFFF, access_rights: SegAccessRights::data() }
    }

    /// A real-mode segment register holding `selector`: base = selector << 4, limit 0xFFFF (SDM Vol.3 §9.1.4: the segment cache of a real-mode CPU), real-mode access rights.
    pub const fn real(selector: u16, code: bool) -> Self {
        let base = if cfg!(feature = "plant_real_base_not_shifted") { selector as u64 } else { (selector as u64) << 4 };
        Self { selector, base, limit: 0xFFFF, access_rights: if code { SegAccessRights::real_code() } else { SegAccessRights::real_data() } }
    }

    /// LDTR for a guest that never loads a local descriptor table.
    pub const fn ldtr_unused() -> Self {
        Self { selector: 0, base: 0, limit: 0, access_rights: SegAccessRights::unused() }
    }

    /// A minimal task register: present and usable (required — see [`SegAccessRights::tr_busy`]),
    /// pointing at a TSS whose limit only needs to cover the fixed-size 32-bit TSS layout.
    pub const fn tr_minimal(selector: u16, base: u64) -> Self {
        Self { selector, base, limit: 0x67, access_rights: SegAccessRights::tr_busy() }
    }
}

// ── VM-exit basic reason (SDM Vol.3 Appendix C) ─────────────────────────────────────────────────
// `VM_EXIT_REASON` is a 32-bit field: bits 15:0 are the basic exit reason, bit 31 marks a VM-ENTRY
// failure (the exit happened while trying to enter the guest, before any guest instruction ran) —
// distinguishing that from an ordinary exit is the first thing exit-handling code must do, since the
// two cases resume completely differently (retry entry vs. handle the exit and VMRESUME).

/// Bit 31 of `VM_EXIT_REASON` — set only for the three VM-entry-failure reasons (33, 34, 41).
const VM_EXIT_ENTRY_FAILURE_BIT: u32 = 1 << 31;

/// True iff this raw `VM_EXIT_REASON` value signals a VM-ENTRY failure rather than a normal VM-exit.
pub const fn vmexit_is_entry_failure(raw_exit_reason: u32) -> bool {
    raw_exit_reason & VM_EXIT_ENTRY_FAILURE_BIT != 0
}

/// The basic exit reason (bits 15:0 of `VM_EXIT_REASON`), decoded from the raw field. Covers the
/// reasons a minimal guest and its hypervisor's control loop actually need to branch on; anything
/// else surfaces as [`VmExitReason::Other`] with its raw number rather than being silently misread as
/// one of the named variants.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VmExitReason {
    ExceptionOrNmi,
    ExternalInterrupt,
    TripleFault,
    InitSignal,
    StartupIpi,
    Cpuid,
    Hlt,
    Invlpg,
    Rdpmc,
    Rdtsc,
    Vmcall,
    VmxInstruction,
    CrAccess,
    MovDr,
    IoInstruction,
    Rdmsr,
    Wrmsr,
    EntryFailureInvalidGuestState,
    EntryFailureMsrLoading,
    Mwait,
    EptViolation,
    EptMisconfig,
    /// Any basic reason not named above, carrying the raw 16-bit number.
    Other(u16),
}

/// Decode the basic exit reason from a raw `VM_EXIT_REASON` field value (bits 15:0 only — callers
/// that need to know whether this was an entry failure should also check
/// [`vmexit_is_entry_failure`], since e.g. reason 33 always implies it).
pub const fn vmexit_basic_reason(raw_exit_reason: u32) -> VmExitReason {
    match (raw_exit_reason & 0xFFFF) as u16 {
        0 => VmExitReason::ExceptionOrNmi,
        1 => VmExitReason::ExternalInterrupt,
        2 => VmExitReason::TripleFault,
        3 => VmExitReason::InitSignal,
        4 => VmExitReason::StartupIpi,
        10 => VmExitReason::Cpuid,
        12 => VmExitReason::Hlt,
        14 => VmExitReason::Invlpg,
        15 => VmExitReason::Rdpmc,
        16 => VmExitReason::Rdtsc,
        18 => VmExitReason::Vmcall,
        19..=27 => VmExitReason::VmxInstruction, // VMCLEAR..VMXON, SDM reasons 19-27
        28 => VmExitReason::CrAccess,
        29 => VmExitReason::MovDr,
        30 => VmExitReason::IoInstruction,
        31 => VmExitReason::Rdmsr,
        32 => VmExitReason::Wrmsr,
        33 => VmExitReason::EntryFailureInvalidGuestState,
        34 => VmExitReason::EntryFailureMsrLoading,
        36 => VmExitReason::Mwait,
        48 => VmExitReason::EptViolation,
        49 => VmExitReason::EptMisconfig,
        other => VmExitReason::Other(other),
    }
}

// ── VMCS builder (assemble the field writes for a minimal EPT guest) ──────────────────────────────
// The EPT builder produced the second-level tables; this produces the OTHER thing the HAL must have
// before VMLAUNCH: the ordered list of (field, value) pairs to VMWRITE. Controls are RESOLVED against
// the CPU's capability MSRs (a desired bit the CPU forbids is dropped and reported; a bit the CPU
// mandates is forced on), because writing a control the CPU rejects fails VM-entry. The instructions
// themselves live in `synthyrion_hal`; this is the pure, tested bit-assembly that decides WHAT to write.

/// Capability-MSR indices (SDM Vol.3 Appendix A). The HAL reads these; the builder takes their VALUES.
pub const MSR_IA32_VMX_PINBASED_CTLS: u32 = 0x481;
pub const MSR_IA32_VMX_PROCBASED_CTLS: u32 = 0x482;
pub const MSR_IA32_VMX_EXIT_CTLS: u32 = 0x483;
pub const MSR_IA32_VMX_ENTRY_CTLS: u32 = 0x484;
pub const MSR_IA32_VMX_PROCBASED_CTLS2: u32 = 0x48B;

// Primary CPU-based VM-execution controls (SDM Vol.3 Table 24-6).
/// Bit 31 — without it the secondary controls (and thus EPT) are ignored entirely.
pub const CPU_ACTIVATE_SECONDARY_CONTROLS: u32 = 1 << 31;
// Secondary CPU-based VM-execution controls (SDM Vol.3 Table 24-7).
/// Bit 1 — turn on EPT; the guest's memory is translated by our [`EptTables`].
pub const CPU2_ENABLE_EPT: u32 = 1 << 1;
/// Bit 7 — allow an unrestricted (real-mode / non-paged) guest, so we can boot one from scratch.
pub const CPU2_UNRESTRICTED_GUEST: u32 = 1 << 7;
// VM-exit controls (SDM Vol.3 Table 24-13).
/// Bit 9 — on VM-exit the host resumes in 64-bit mode (our kernel is long-mode).
pub const EXIT_HOST_ADDRESS_SPACE_SIZE: u32 = 1 << 9;
// VM-entry controls (SDM Vol.3 Table 24-14).
/// Bit 9 — the guest enters in IA-32e (long) mode.
pub const ENTRY_IA32E_MODE_GUEST: u32 = 1 << 9;
/// VM-entry control "load IA32_EFER" (the guest's EFER comes from the VMCS), VM-exit controls "save IA32_EFER" (the guest's EFER goes back to the VMCS) and "load IA32_EFER" (the host's comes from the VMCS).
pub const ENTRY_LOAD_IA32_EFER: u32 = 1 << 15;
pub const EXIT_SAVE_IA32_EFER: u32 = 1 << 20;
pub const EXIT_LOAD_IA32_EFER: u32 = 1 << 21;

/// The raw capability-MSR VALUES the HAL read (low 32 bits = must-be-1, high 32 = may-be-1).
#[derive(Clone, Copy, Debug)]
pub struct VmxCaps {
    pub pinbased: u64,
    pub procbased: u64,
    pub procbased2: u64,
    pub exit: u64,
    pub entry: u64,
}

/// Guest control-register + instruction-pointer state to seed into the VMCS.
#[derive(Clone, Copy, Debug)]
pub struct GuestState {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub rip: u64,
    pub rsp: u64,
    pub rflags: u64,
    // SDM Vol.3 §26.3.1.2: VM-entry validates all eight segment registers plus GDTR/IDTR together —
    // a guest missing any one of these fails to enter, not just the one left out.
    pub es: SegmentState,
    pub cs: SegmentState,
    pub ss: SegmentState,
    pub ds: SegmentState,
    pub fs: SegmentState,
    pub gs: SegmentState,
    pub ldtr: SegmentState,
    pub tr: SegmentState,
    pub gdtr_base: u64,
    pub gdtr_limit: u32,
    pub idtr_base: u64,
    pub idtr_limit: u32,
}

impl GuestState {
    /// The architectural state of an application processor that has just received a STARTUP IPI with `vector` (Intel SDM Vol.3 §9.4.4.2 and Table 9-1): REAL mode, CS selector = vector << 8 and
    /// base = vector << 12, IP = 0 (so execution starts at physical `vector << 12`), the other segments zero, IDTR base 0 limit 0x3FF, GDTR/LDTR empty, RFLAGS = 2, CR0 with PE and PG clear
    /// (the VMX fixed bit NE is kept: unrestricted guest allows PE = 0), CR3 = 0, CR4 = VMXE only (the VMX fixed bit; the caller hides it from the guest with the CR4 read shadow).
    pub const fn real_mode_sipi(vector: u8) -> Self {
        let cs = (vector as u16) << 8;
        Self {
            cr0: 0x30, // NE | ET
            cr3: 0,
            cr4: 1 << 13, // VMXE
            rip: 0,
            rsp: 0,
            rflags: 0x2,
            es: SegmentState::real(0, false),
            cs: SegmentState::real(cs, true),
            ss: SegmentState::real(0, false),
            ds: SegmentState::real(0, false),
            fs: SegmentState::real(0, false),
            gs: SegmentState::real(0, false),
            ldtr: SegmentState::ldtr_unused(),
            tr: SegmentState::tr_minimal(0, 0),
            gdtr_base: 0,
            gdtr_limit: 0xFFFF,
            idtr_base: 0,
            idtr_limit: 0x3FF,
        }
    }

    /// A self-consistent minimal 64-bit long-mode guest: flat code/data segments, no LDT, a minimal
    /// TR, and empty (base 0, limit 0) descriptor tables — everything [`build_vmcs`] needs beyond the
    /// control registers and instruction pointer, with defaults a caller doesn't have to re-derive.
    pub const fn minimal_flat64(cr0: u64, cr3: u64, cr4: u64, rip: u64, rsp: u64) -> Self {
        Self {
            cr0,
            cr3,
            cr4,
            rip,
            rsp,
            rflags: 0x2, // reserved bit 1 must always be set (SDM Vol.1 §3.4.3)
            es: SegmentState::flat_data(0x10),
            cs: SegmentState::flat_code64(0x08),
            ss: SegmentState::flat_data(0x10),
            ds: SegmentState::flat_data(0x10),
            fs: SegmentState::flat_data(0x10),
            gs: SegmentState::flat_data(0x10),
            ldtr: SegmentState::ldtr_unused(),
            tr: SegmentState::tr_minimal(0x18, 0),
            gdtr_base: 0,
            gdtr_limit: 0,
            idtr_base: 0,
            idtr_limit: 0,
        }
    }
}

/// Host state VM-exits return to — where our kernel regains control.
#[derive(Clone, Copy, Debug)]
pub struct HostState {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub rip: u64,
    pub rsp: u64,
    // Host segment state is selector-only for CS/SS/DS/ES/FS/GS/TR — VM-exit reloads the base/limit
    // implicitly from these selectors' descriptors, except FS/GS/TR/GDTR/IDTR, which the CPU cannot
    // re-derive that way and so load their base straight from the VMCS (SDM Vol.3 §27.5.2).
    pub cs: u16,
    pub ss: u16,
    pub ds: u16,
    pub es: u16,
    pub fs: u16,
    pub gs: u16,
    pub tr: u16,
    pub fs_base: u64,
    pub gs_base: u64,
    pub tr_base: u64,
    pub gdtr_base: u64,
    pub idtr_base: u64,
}

/// Why a VMCS could not be assembled — always because the CPU does not offer a control this guest needs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VmcsError {
    /// The CPU does not allow enabling the secondary controls, so EPT cannot be turned on.
    SecondaryControlsUnavailable,
    /// The CPU does not implement EPT (the enable-EPT secondary bit could not be set).
    EptNotSupported,
    /// The CPU does not allow entering the guest in long mode.
    LongModeEntryUnsupported,
    /// The CPU does not offer the unrestricted-guest control (a real-mode entry needs it) or insists the IA-32e-mode-guest entry control stays set.
    RealModeEntryUnsupported,
}

/// Assemble the ordered (field, value) VMWRITE list for a minimal EPT-backed, long-mode guest.
///
/// Controls are resolved against `caps` and re-checked: if a control this guest depends on (secondary
/// controls, EPT, long-mode entry) is not offered by the CPU, that is a typed error, not a silently
/// broken VMCS. The VMCS link pointer is set to all-ones — the single most common cause of an instant
/// VM-entry failure when it is left zero.
pub fn build_vmcs(
    caps: &VmxCaps,
    eptp: u64,
    guest: &GuestState,
    host: &HostState,
) -> Result<Vec<(u64, u64)>, VmcsError> {
    use vmcs_field as f;

    let pin = resolve_controls(0, caps.pinbased);
    let procc = resolve_controls(CPU_ACTIVATE_SECONDARY_CONTROLS, caps.procbased);
    if !controls_satisfy(CPU_ACTIVATE_SECONDARY_CONTROLS, procc) {
        return Err(VmcsError::SecondaryControlsUnavailable);
    }
    let proc2 = resolve_controls(CPU2_ENABLE_EPT | CPU2_UNRESTRICTED_GUEST, caps.procbased2);
    if !controls_satisfy(CPU2_ENABLE_EPT, proc2) {
        return Err(VmcsError::EptNotSupported);
    }
    let exitc = resolve_controls(EXIT_HOST_ADDRESS_SPACE_SIZE, caps.exit);
    let entryc = resolve_controls(ENTRY_IA32E_MODE_GUEST, caps.entry);
    if !controls_satisfy(ENTRY_IA32E_MODE_GUEST, entryc) {
        return Err(VmcsError::LongModeEntryUnsupported);
    }

    // (selector field, base field, limit field, access-rights field, the segment itself) — one row
    // per guest segment register, so the four related VMWRITEs stay next to each other below.
    let segs: [(u64, u64, u64, u64, &SegmentState); 8] = [
        (f::GUEST_ES_SELECTOR, f::GUEST_ES_BASE, f::GUEST_ES_LIMIT, f::GUEST_ES_ACCESS_RIGHTS, &guest.es),
        (f::GUEST_CS_SELECTOR, f::GUEST_CS_BASE, f::GUEST_CS_LIMIT, f::GUEST_CS_ACCESS_RIGHTS, &guest.cs),
        (f::GUEST_SS_SELECTOR, f::GUEST_SS_BASE, f::GUEST_SS_LIMIT, f::GUEST_SS_ACCESS_RIGHTS, &guest.ss),
        (f::GUEST_DS_SELECTOR, f::GUEST_DS_BASE, f::GUEST_DS_LIMIT, f::GUEST_DS_ACCESS_RIGHTS, &guest.ds),
        (f::GUEST_FS_SELECTOR, f::GUEST_FS_BASE, f::GUEST_FS_LIMIT, f::GUEST_FS_ACCESS_RIGHTS, &guest.fs),
        (f::GUEST_GS_SELECTOR, f::GUEST_GS_BASE, f::GUEST_GS_LIMIT, f::GUEST_GS_ACCESS_RIGHTS, &guest.gs),
        (f::GUEST_LDTR_SELECTOR, f::GUEST_LDTR_BASE, f::GUEST_LDTR_LIMIT, f::GUEST_LDTR_ACCESS_RIGHTS, &guest.ldtr),
        (f::GUEST_TR_SELECTOR, f::GUEST_TR_BASE, f::GUEST_TR_LIMIT, f::GUEST_TR_ACCESS_RIGHTS, &guest.tr),
    ];

    let mut writes = alloc::vec![
        (f::PIN_BASED_VM_EXEC_CONTROL, pin as u64),
        (f::CPU_BASED_VM_EXEC_CONTROL, procc as u64),
        (f::SECONDARY_VM_EXEC_CONTROL, proc2 as u64),
        (f::VM_EXIT_CONTROLS, exitc as u64),
        (f::VM_ENTRY_CONTROLS, entryc as u64),
        (f::EXCEPTION_BITMAP, 0), // trap no exceptions by default
        (f::EPT_POINTER, eptp),
        // MUST be all-ones on a VMCS that does not shadow another — zero here fails VM-entry instantly.
        (f::VMCS_LINK_POINTER, 0xFFFF_FFFF_FFFF_FFFF),
        (f::GUEST_CR0, guest.cr0),
        (f::GUEST_CR3, guest.cr3),
        (f::GUEST_CR4, guest.cr4),
        (f::GUEST_RIP, guest.rip),
        (f::GUEST_RSP, guest.rsp),
        (f::GUEST_RFLAGS, guest.rflags),
        (f::GUEST_GDTR_BASE, guest.gdtr_base),
        (f::GUEST_GDTR_LIMIT, guest.gdtr_limit as u64),
        (f::GUEST_IDTR_BASE, guest.idtr_base),
        (f::GUEST_IDTR_LIMIT, guest.idtr_limit as u64),
        (f::HOST_CR0, host.cr0),
        (f::HOST_CR3, host.cr3),
        (f::HOST_CR4, host.cr4),
        (f::HOST_RIP, host.rip),
        (f::HOST_RSP, host.rsp),
        (f::HOST_CS_SELECTOR, host.cs as u64),
        (f::HOST_SS_SELECTOR, host.ss as u64),
        (f::HOST_DS_SELECTOR, host.ds as u64),
        (f::HOST_ES_SELECTOR, host.es as u64),
        (f::HOST_FS_SELECTOR, host.fs as u64),
        (f::HOST_GS_SELECTOR, host.gs as u64),
        (f::HOST_TR_SELECTOR, host.tr as u64),
        (f::HOST_FS_BASE, host.fs_base),
        (f::HOST_GS_BASE, host.gs_base),
        (f::HOST_TR_BASE, host.tr_base),
        (f::HOST_GDTR_BASE, host.gdtr_base),
        (f::HOST_IDTR_BASE, host.idtr_base),
    ];
    for (sel_f, base_f, limit_f, ar_f, s) in segs {
        writes.push((sel_f, s.selector as u64));
        writes.push((base_f, s.base));
        writes.push((limit_f, s.limit as u64));
        writes.push((ar_f, s.access_rights.encode() as u64));
    }

    Ok(writes)
}

/// Every VMCS field a 64-bit VM-entry validates, listed once, independently of the builder below.
///
/// This exists so the completeness of [`build_vmcs_flat`] is a CHECKED property rather than a claim:
/// the test `build_vmcs_flat_covers_every_required_field` walks this list and fails if the builder
/// omits any of them. Delete a `writes.push` in the builder and that test goes red — which is exactly
/// what the previous [`build_vmcs`] had no way to notice, and why it was 22 fields short of a
/// VM-entry-legal VMCS while all 49 of this crate's tests passed.
pub const VM_ENTRY_REQUIRED_FIELDS: &[u64] = {
    use vmcs_field as f;
    &[
        // Controls.
        f::PIN_BASED_VM_EXEC_CONTROL, f::CPU_BASED_VM_EXEC_CONTROL, f::VM_EXIT_CONTROLS,
        f::VM_ENTRY_CONTROLS, f::EXCEPTION_BITMAP, f::VMCS_LINK_POINTER,
        f::VM_EXIT_MSR_STORE_COUNT, f::VM_EXIT_MSR_LOAD_COUNT, f::VM_ENTRY_MSR_LOAD_COUNT,
        f::VM_ENTRY_INTR_INFO_FIELD, f::VM_ENTRY_EXCEPTION_ERROR_CODE, f::VM_ENTRY_INSTRUCTION_LEN,
        f::CR3_TARGET_COUNT, f::TSC_OFFSET,
        f::CR0_GUEST_HOST_MASK, f::CR4_GUEST_HOST_MASK, f::CR0_READ_SHADOW, f::CR4_READ_SHADOW,
        // Guest state.
        f::GUEST_CR0, f::GUEST_CR3, f::GUEST_CR4, f::GUEST_DR7,
        f::GUEST_RIP, f::GUEST_RSP, f::GUEST_RFLAGS,
        f::GUEST_GDTR_BASE, f::GUEST_GDTR_LIMIT, f::GUEST_IDTR_BASE, f::GUEST_IDTR_LIMIT,
        f::GUEST_ACTIVITY_STATE, f::GUEST_INTERRUPTIBILITY_STATE, f::GUEST_PENDING_DBG_EXCEPTIONS,
        f::GUEST_IA32_SYSENTER_CS, f::GUEST_IA32_SYSENTER_ESP, f::GUEST_IA32_SYSENTER_EIP,
        f::GUEST_ES_SELECTOR, f::GUEST_ES_BASE, f::GUEST_ES_LIMIT, f::GUEST_ES_ACCESS_RIGHTS,
        f::GUEST_CS_SELECTOR, f::GUEST_CS_BASE, f::GUEST_CS_LIMIT, f::GUEST_CS_ACCESS_RIGHTS,
        f::GUEST_SS_SELECTOR, f::GUEST_SS_BASE, f::GUEST_SS_LIMIT, f::GUEST_SS_ACCESS_RIGHTS,
        f::GUEST_DS_SELECTOR, f::GUEST_DS_BASE, f::GUEST_DS_LIMIT, f::GUEST_DS_ACCESS_RIGHTS,
        f::GUEST_FS_SELECTOR, f::GUEST_FS_BASE, f::GUEST_FS_LIMIT, f::GUEST_FS_ACCESS_RIGHTS,
        f::GUEST_GS_SELECTOR, f::GUEST_GS_BASE, f::GUEST_GS_LIMIT, f::GUEST_GS_ACCESS_RIGHTS,
        f::GUEST_LDTR_SELECTOR, f::GUEST_LDTR_BASE, f::GUEST_LDTR_LIMIT, f::GUEST_LDTR_ACCESS_RIGHTS,
        f::GUEST_TR_SELECTOR, f::GUEST_TR_BASE, f::GUEST_TR_LIMIT, f::GUEST_TR_ACCESS_RIGHTS,
        // Host state — the half a VMCS that is never launched never has to get right.
        f::HOST_CR0, f::HOST_CR3, f::HOST_CR4, f::HOST_RIP, f::HOST_RSP,
        f::HOST_CS_SELECTOR, f::HOST_SS_SELECTOR, f::HOST_DS_SELECTOR, f::HOST_ES_SELECTOR,
        f::HOST_FS_SELECTOR, f::HOST_GS_SELECTOR, f::HOST_TR_SELECTOR,
        f::HOST_FS_BASE, f::HOST_GS_BASE, f::HOST_TR_BASE, f::HOST_GDTR_BASE, f::HOST_IDTR_BASE,
        f::HOST_IA32_SYSENTER_CS, f::HOST_IA32_SYSENTER_ESP, f::HOST_IA32_SYSENTER_EIP,
    ]
};

/// Assemble the VMWRITE list for a minimal long-mode guest that runs **without EPT**.
///
/// Why a second builder rather than a flag on [`build_vmcs`]: EPT is second-level translation, and
/// turning it on obliges the caller to have real EPT paging structures resident in physical RAM with
/// an EPTP pointing at them. Nothing in this tree writes those structures yet ([`Ept::build_tables`]
/// produces them as DATA and has no caller outside tests). Without EPT the guest translates through
/// its own CR3 and guest-physical IS host-physical — which is exactly enough for the smallest thing
/// that can count as a real launch: a guest that executes one instruction and VM-exits.
///
/// The difference from [`build_vmcs`] that matters is not the missing EPTP. It is that this list is
/// COMPLETE with respect to [`VM_ENTRY_REQUIRED_FIELDS`]: `build_vmcs` omits 22 fields VM-entry
/// validates, which is invisible until something actually launches.
pub fn build_vmcs_flat(
    caps: &VmxCaps,
    guest: &GuestState,
    host: &HostState,
) -> Result<Vec<(u64, u64)>, VmcsError> {
    use vmcs_field as f;

    // Secondary controls are deliberately NOT activated: without EPT there is nothing in the secondary
    // set this guest needs, and leaving bit 31 clear means the CPU ignores SECONDARY_VM_EXEC_CONTROL
    // entirely — one fewer field whose contents can fail entry.
    let pin = resolve_controls(0, caps.pinbased);
    let procc = resolve_controls(0, caps.procbased);
    let exitc = resolve_controls(EXIT_HOST_ADDRESS_SPACE_SIZE, caps.exit);
    let entryc = resolve_controls(ENTRY_IA32E_MODE_GUEST, caps.entry);
    if !controls_satisfy(ENTRY_IA32E_MODE_GUEST, entryc) {
        return Err(VmcsError::LongModeEntryUnsupported);
    }

    let segs: [(u64, u64, u64, u64, &SegmentState); 8] = [
        (f::GUEST_ES_SELECTOR, f::GUEST_ES_BASE, f::GUEST_ES_LIMIT, f::GUEST_ES_ACCESS_RIGHTS, &guest.es),
        (f::GUEST_CS_SELECTOR, f::GUEST_CS_BASE, f::GUEST_CS_LIMIT, f::GUEST_CS_ACCESS_RIGHTS, &guest.cs),
        (f::GUEST_SS_SELECTOR, f::GUEST_SS_BASE, f::GUEST_SS_LIMIT, f::GUEST_SS_ACCESS_RIGHTS, &guest.ss),
        (f::GUEST_DS_SELECTOR, f::GUEST_DS_BASE, f::GUEST_DS_LIMIT, f::GUEST_DS_ACCESS_RIGHTS, &guest.ds),
        (f::GUEST_FS_SELECTOR, f::GUEST_FS_BASE, f::GUEST_FS_LIMIT, f::GUEST_FS_ACCESS_RIGHTS, &guest.fs),
        (f::GUEST_GS_SELECTOR, f::GUEST_GS_BASE, f::GUEST_GS_LIMIT, f::GUEST_GS_ACCESS_RIGHTS, &guest.gs),
        (f::GUEST_LDTR_SELECTOR, f::GUEST_LDTR_BASE, f::GUEST_LDTR_LIMIT, f::GUEST_LDTR_ACCESS_RIGHTS, &guest.ldtr),
        (f::GUEST_TR_SELECTOR, f::GUEST_TR_BASE, f::GUEST_TR_LIMIT, f::GUEST_TR_ACCESS_RIGHTS, &guest.tr),
    ];

    let mut writes = alloc::vec![
        (f::PIN_BASED_VM_EXEC_CONTROL, pin as u64),
        (f::CPU_BASED_VM_EXEC_CONTROL, procc as u64),
        (f::VM_EXIT_CONTROLS, exitc as u64),
        (f::VM_ENTRY_CONTROLS, entryc as u64),
        (f::EXCEPTION_BITMAP, 0),
        (f::VMCS_LINK_POINTER, 0xFFFF_FFFF_FFFF_FFFF),
        (f::VM_EXIT_MSR_STORE_COUNT, 0),
        (f::VM_EXIT_MSR_LOAD_COUNT, 0),
        (f::VM_ENTRY_MSR_LOAD_COUNT, 0),
        (f::VM_ENTRY_INTR_INFO_FIELD, 0), // bit 31 clear = inject nothing
        (f::VM_ENTRY_EXCEPTION_ERROR_CODE, 0),
        (f::VM_ENTRY_INSTRUCTION_LEN, 0),
        (f::CR3_TARGET_COUNT, 0),
        (f::TSC_OFFSET, 0),
        (f::CR0_GUEST_HOST_MASK, 0),
        (f::CR4_GUEST_HOST_MASK, 0),
        (f::CR0_READ_SHADOW, guest.cr0),
        (f::CR4_READ_SHADOW, guest.cr4),
        (f::GUEST_CR0, guest.cr0),
        (f::GUEST_CR3, guest.cr3),
        (f::GUEST_CR4, guest.cr4),
        (f::GUEST_DR7, 0x400), // the architectural reset value; bit 10 is reserved-must-be-1
        (f::GUEST_RIP, guest.rip),
        (f::GUEST_RSP, guest.rsp),
        (f::GUEST_RFLAGS, guest.rflags),
        (f::GUEST_GDTR_BASE, guest.gdtr_base),
        (f::GUEST_GDTR_LIMIT, guest.gdtr_limit as u64),
        (f::GUEST_IDTR_BASE, guest.idtr_base),
        (f::GUEST_IDTR_LIMIT, guest.idtr_limit as u64),
        (f::GUEST_ACTIVITY_STATE, 0),         // Active — anything else and no instruction ever runs
        (f::GUEST_INTERRUPTIBILITY_STATE, 0), // no STI/MOV-SS blocking carried in
        (f::GUEST_PENDING_DBG_EXCEPTIONS, 0),
        (f::GUEST_IA32_SYSENTER_CS, 0),
        (f::GUEST_IA32_SYSENTER_ESP, 0),
        (f::GUEST_IA32_SYSENTER_EIP, 0),
        (f::HOST_CR0, host.cr0),
        (f::HOST_CR3, host.cr3),
        (f::HOST_CR4, host.cr4),
        (f::HOST_RIP, host.rip),
        (f::HOST_RSP, host.rsp),
        (f::HOST_CS_SELECTOR, host.cs as u64),
        (f::HOST_SS_SELECTOR, host.ss as u64),
        (f::HOST_DS_SELECTOR, host.ds as u64),
        (f::HOST_ES_SELECTOR, host.es as u64),
        (f::HOST_FS_SELECTOR, host.fs as u64),
        (f::HOST_GS_SELECTOR, host.gs as u64),
        (f::HOST_TR_SELECTOR, host.tr as u64),
        (f::HOST_FS_BASE, host.fs_base),
        (f::HOST_GS_BASE, host.gs_base),
        (f::HOST_TR_BASE, host.tr_base),
        (f::HOST_GDTR_BASE, host.gdtr_base),
        (f::HOST_IDTR_BASE, host.idtr_base),
        (f::HOST_IA32_SYSENTER_CS, 0),
        (f::HOST_IA32_SYSENTER_ESP, 0),
        (f::HOST_IA32_SYSENTER_EIP, 0),
    ];
    for (sel_f, base_f, limit_f, ar_f, s) in segs {
        writes.push((sel_f, s.selector as u64));
        writes.push((base_f, s.base));
        writes.push((limit_f, s.limit as u64));
        writes.push((ar_f, s.access_rights.encode() as u64));
    }
    Ok(writes)
}

/// Assemble the VMWRITE list for a minimal long-mode guest translated through **EPT** — the complete
/// [`build_vmcs_flat`] field set PLUS the two fields second-level translation requires: the activated
/// secondary controls (with EPT enabled) and the `EPT_POINTER` field holding the guest's EPT PML4 root.
///
/// This closes the gap [`build_vmcs_flat`]'s own doc names. That builder leaves the guest on the host
/// CR3 — guest-physical *is* host-physical — because "nothing in this tree writes EPT structures yet".
/// This one takes an `eptp` produced from a built [`EptTables`] via [`EptTables::eptp`], so the guest's
/// memory is translated by our tables and the enclave-exclusion invariant [`Ept::map`] enforces is what
/// actually governs the guest's reach. It stays a pure logic step: no VMWRITE is issued and no VMLAUNCH
/// is attempted (that needs a CPU already in VMX operation, which this crate never assumes).
///
/// The result is COMPLETE against [`VM_ENTRY_REQUIRED_FIELDS`] because it only ADDS fields to the flat
/// set — the same completeness test that covers [`build_vmcs_flat`] covers this by construction.
pub fn build_vmcs_flat_ept(
    caps: &VmxCaps,
    eptp: u64,
    guest: &GuestState,
    host: &HostState,
) -> Result<Vec<(u64, u64)>, VmcsError> {
    use vmcs_field as f;

    // EPT lives in the SECONDARY controls, which the CPU ignores entirely unless the primary "activate
    // secondary controls" bit resolves on. Re-check both against the capability MSRs exactly as
    // `build_vmcs` does, so a CPU that withholds either is a typed error — never a VMCS that silently
    // runs the guest on the host CR3 with an EPT_POINTER the hardware never consults.
    let procc = resolve_controls(CPU_ACTIVATE_SECONDARY_CONTROLS, caps.procbased);
    if !controls_satisfy(CPU_ACTIVATE_SECONDARY_CONTROLS, procc) {
        return Err(VmcsError::SecondaryControlsUnavailable);
    }
    let proc2 = resolve_controls(CPU2_ENABLE_EPT, caps.procbased2);
    if !controls_satisfy(CPU2_ENABLE_EPT, proc2) {
        return Err(VmcsError::EptNotSupported);
    }

    // Start from the COMPLETE flat field set (every field VM-entry validates, long-mode entry check
    // included via `?`) and add EPT on top, so this builder cannot drift out of completeness
    // independently of `build_vmcs_flat`.
    let mut writes = build_vmcs_flat(caps, guest, host)?;

    // The flat builder left the secondary controls deactivated; EPT needs them on. Overwrite the single
    // existing CPU_BASED row in place — a second row would leave the effective value dependent on
    // VMWRITE ordering, which is exactly the kind of latent field-duplication bug the completeness
    // list exists to keep out.
    if let Some(row) = writes.iter_mut().find(|(field, _)| *field == f::CPU_BASED_VM_EXEC_CONTROL) {
        row.1 = procc as u64;
    }
    writes.push((f::SECONDARY_VM_EXEC_CONTROL, proc2 as u64));
    writes.push((f::EPT_POINTER, eptp));
    Ok(writes)
}

/// F27a SMP phase 2b: the VMWRITE list for a **real-mode** guest (an application processor after INIT + STARTUP IPI, see [`GuestState::real_mode_sipi`]) translated through EPT.
/// It is [`build_vmcs_flat_ept`]'s complete field set with two changes the real-mode entry needs (Intel SDM Vol.3 §26.3.1.1, §26.2.1.1): the "IA-32e mode guest" ENTRY control is
/// CLEAR (the guest is not in long mode; leaving it set with CR0.PG = 0 fails VM-entry), and the "unrestricted guest" secondary control is SET (it is what lets CR0.PE and CR0.PG be 0).
/// The guest's EFER is VIRTUALISED (entry "load IA32_EFER", exit "save IA32_EFER" + "load IA32_EFER" with `host_efer`): a real-mode CPU that turns on long mode needs an EFER of its own (LME set by
/// its own WRMSR, LMA set by the hardware when it enables paging), and without the controls a VM-exit puts the HOST's EFER back and the next entry clears LMA. The driver keeps the IA-32e entry
/// bit equal to the saved EFER.LMA at every resume.
/// A CPU that will not offer unrestricted guest or the EFER controls, or that forces the IA-32e entry bit on, is a typed error, never a half-built VMCS.
pub fn build_vmcs_real_ept(caps: &VmxCaps, eptp: u64, guest: &GuestState, host: &HostState, host_efer: u64) -> Result<Vec<(u64, u64)>, VmcsError> {
    use vmcs_field as f;
    let mut writes = build_vmcs_flat_ept(caps, eptp, guest, host)?;
    // unrestricted guest requires EPT (already on) and the CPU's permission
    let proc2 = resolve_controls(CPU2_ENABLE_EPT | CPU2_UNRESTRICTED_GUEST, caps.procbased2);
    if !controls_satisfy(CPU2_ENABLE_EPT | CPU2_UNRESTRICTED_GUEST, proc2) {
        return Err(VmcsError::RealModeEntryUnsupported);
    }
    // the IA-32e entry control must be clear; a CPU whose must-be-1 mask forces it on cannot run a real-mode guest
    let entryc = resolve_controls(0, caps.entry);
    if entryc & ENTRY_IA32E_MODE_GUEST != 0 {
        return Err(VmcsError::RealModeEntryUnsupported);
    }
    let efer_entry = resolve_controls(ENTRY_LOAD_IA32_EFER, caps.entry);
    let efer_exit = resolve_controls(EXIT_SAVE_IA32_EFER | EXIT_LOAD_IA32_EFER, caps.exit);
    let with_efer = !cfg!(feature = "plant_real_no_efer");
    if with_efer && (!controls_satisfy(ENTRY_LOAD_IA32_EFER, efer_entry) || !controls_satisfy(EXIT_SAVE_IA32_EFER | EXIT_LOAD_IA32_EFER, efer_exit)) {
        return Err(VmcsError::RealModeEntryUnsupported);
    }
    for row in writes.iter_mut() {
        if row.0 == f::SECONDARY_VM_EXEC_CONTROL {
            row.1 = u64::from(proc2);
        } else if row.0 == f::VM_ENTRY_CONTROLS {
            if !cfg!(feature = "plant_real_keeps_ia32e") {
                row.1 = u64::from(entryc);
            }
            if with_efer {
                row.1 |= u64::from(ENTRY_LOAD_IA32_EFER);
            }
        } else if row.0 == f::VM_EXIT_CONTROLS && with_efer {
            row.1 |= u64::from(EXIT_SAVE_IA32_EFER | EXIT_LOAD_IA32_EFER);
        }
    }
    if with_efer {
        writes.push((f::GUEST_IA32_EFER, 0)); // a reset CPU: no long mode, no NX, no SYSCALL
        writes.push((f::HOST_IA32_EFER, host_efer));
    }
    Ok(writes)
}

/// The fields [`VM_ENTRY_REQUIRED_FIELDS`] names that `writes` does NOT set. Empty means complete.
/// Used by the completeness test and available to a caller that wants to audit its own field list.
pub fn missing_required_fields(writes: &[(u64, u64)]) -> Vec<u64> {
    VM_ENTRY_REQUIRED_FIELDS
        .iter()
        .copied()
        .filter(|f| !writes.iter().any(|(w, _)| w == f))
        .collect()
}

/// Look up the value the builder assigned to one VMCS field (helper for callers and tests).
pub fn vmcs_value(writes: &[(u64, u64)], field: u64) -> Option<u64> {
    writes.iter().find(|(f, _)| *f == field).map(|(_, v)| *v)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    // enclave RAM at [0x9000_0000, 0x9010_0000)
    fn enclave() -> Protected {
        Protected(Range::new(0x9000_0000, 0x0010_0000))
    }

    #[test]
    fn normal_mapping_works() {
        let mut ept = Ept::new(vec![enclave()]);
        let g = Range::new(0x0000, 0x1000);
        let h = Range::new(0x1_0000, 0x1000);
        assert_eq!(ept.map(g, h, Perms::rw()), Ok(()));
        assert_eq!(ept.translate(0x0100), Some(0x1_0100));
    }

    #[test]
    fn guest_cannot_map_enclave_ram_even_when_it_tries() {
        let mut ept = Ept::new(vec![enclave()]);
        // a compromised guest asks to map its page straight onto enclave RAM
        let g = Range::new(0x0000, 0x1000);
        let attack = Range::new(0x9000_0000, 0x1000); // inside the enclave
        assert_eq!(ept.map(g, attack, Perms::rw()), Err(MapError::HitsProtected));
        // even a range that just CLIPS the enclave edge is refused (same length as its guest range)
        let g2 = Range::new(0x2000, 0x2000);
        let clip = Range::new(0x8FFF_F000, 0x2000); // last page overlaps the enclave start
        assert_eq!(ept.map(g2, clip, Perms::rw()), Err(MapError::HitsProtected));
        assert!(!ept.any_protected_reachable(), "invariant: no protected range is ever reachable");
    }

    #[test]
    fn a_flood_of_hostile_mappings_never_reaches_the_enclave() {
        let mut ept = Ept::new(vec![enclave()]);
        // simulate a compromised guest brute-forcing mappings across the region STRADDLING the enclave
        // (host base chosen so the sweep crosses 0x9000_0000, so some requests land inside the enclave)
        let mut denied_into_enclave = 0;
        for i in 0..4096u64 {
            let host_start = 0x8FF0_0000 + i * 0x1000;
            let g = Range::new(0x1_0000_0000 + i * 0x1000, 0x1000);
            let h = Range::new(host_start, 0x1000);
            match ept.map(g, h, Perms::rw()) {
                Ok(()) => assert!(!enclave().0.overlaps(&h), "an accepted map must never touch the enclave"),
                Err(MapError::HitsProtected) => denied_into_enclave += 1,
                Err(_) => {}
            }
        }
        assert!(denied_into_enclave > 0, "attempts into the enclave range must be denied");
        assert!(!ept.any_protected_reachable());
    }

    #[test]
    fn unmapped_guest_address_faults() {
        let ept = Ept::new(vec![enclave()]);
        assert_eq!(ept.translate(0xDEAD_BEEF), None);
    }

    #[test]
    fn double_map_and_bad_ranges_rejected() {
        let mut ept = Ept::new(vec![enclave()]);
        let g = Range::new(0, 0x1000);
        ept.map(g, Range::new(0x2000, 0x1000), Perms::rw()).unwrap();
        assert_eq!(ept.map(g, Range::new(0x3000, 0x1000), Perms::rw()), Err(MapError::AlreadyMapped));
        assert_eq!(ept.map(Range::new(0, 0), Range::new(0, 0), Perms::rw()), Err(MapError::Invalid));
        assert_eq!(ept.map(Range::new(0x5000, 0x1000), Range::new(0x6000, 0x2000), Perms::rw()), Err(MapError::Invalid));
    }

    #[test]
    fn write_execute_mapping_is_refused_by_wx() {
        // The guest cannot obtain a page that is both writable and executable — the injection primitive.
        let mut ept = Ept::new(vec![enclave()]);
        let g = Range::new(0, 0x1000);
        let h = Range::new(0x2000, 0x1000);
        let wx = Perms { read: true, write: true, execute: true };
        assert_eq!(ept.map(g, h, wx), Err(MapError::WriteExecute));
        // and the safe forms are accepted
        assert_eq!(ept.map(g, h, Perms::rw()), Ok(()));
    }

    #[test]
    fn access_is_authorized_against_the_mapping_permissions() {
        let mut ept = Ept::new(vec![enclave()]);
        let code = Range::new(0x0000, 0x1000);
        let data = Range::new(0x1000, 0x1000);
        let rodata = Range::new(0x2000, 0x1000);
        ept.map(code, Range::new(0x10_0000, 0x1000), Perms::rx()).unwrap();
        ept.map(data, Range::new(0x11_0000, 0x1000), Perms::rw()).unwrap();
        ept.map(rodata, Range::new(0x12_0000, 0x1000), Perms::ro()).unwrap();

        // Code page: execute and read OK, write faults.
        assert_eq!(ept.access(0x0000, Access::Execute), Ok(0x10_0000));
        assert_eq!(ept.access(0x0000, Access::Read), Ok(0x10_0000));
        assert_eq!(ept.access(0x0000, Access::Write), Err(AccessFault::Protection));

        // Data page: read/write OK, EXECUTE faults — a guest cannot run its data (W^X's other half).
        assert_eq!(ept.access(0x1000, Access::Write), Ok(0x11_0000));
        assert_eq!(ept.access(0x1000, Access::Execute), Err(AccessFault::Protection));

        // Read-only page: write faults.
        assert_eq!(ept.access(0x2000, Access::Read), Ok(0x12_0000));
        assert_eq!(ept.access(0x2000, Access::Write), Err(AccessFault::Protection));
    }

    #[test]
    fn access_distinguishes_unmapped_from_protection() {
        // The two EPT-violation causes must be told apart: nothing there vs. there-but-forbidden.
        let mut ept = Ept::new(vec![enclave()]);
        ept.map(Range::new(0x1000, 0x1000), Range::new(0x2000, 0x1000), Perms::ro()).unwrap();
        assert_eq!(ept.access(0xDEAD_0000, Access::Read), Err(AccessFault::Unmapped));
        assert_eq!(ept.access(0x1000, Access::Write), Err(AccessFault::Protection));
    }

    // ── EPT hardware encoding ──

    #[test]
    fn perms_map_onto_the_hardware_rwx_bits() {
        assert_eq!(ept_perm_bits(Perms::ro()), 0b001); // read
        assert_eq!(ept_perm_bits(Perms::rw()), 0b011); // read+write
        assert_eq!(ept_perm_bits(Perms::rx()), 0b101); // read+execute
    }

    #[test]
    fn a_leaf_entry_composes_rwx_memtype_and_address() {
        let phys = 0x1234_5000; // 4 KiB-aligned
        let e = ept_leaf_entry(phys, Perms::rw(), EPT_MT_WB).unwrap();
        assert_eq!(ept_phys(e), phys, "address survives round-trip");
        assert_eq!(ept_entry_perms(e), Perms::rw(), "rights survive round-trip");
        assert_eq!((e >> EPT_MEMTYPE_SHIFT) & 0b111, EPT_MT_WB as u64, "memory type in bits 5:3");
        assert_eq!(e & EPT_READ, EPT_READ);
        assert_eq!(e & EPT_EXECUTE, 0, "rw data is not executable");
    }

    #[test]
    fn a_leaf_entry_refuses_write_execute_and_bad_inputs() {
        let wx = Perms { read: true, write: true, execute: true };
        assert_eq!(ept_leaf_entry(0x1000, wx, EPT_MT_WB), Err(EptEncodeError::WriteExecute));
        // misaligned physical address
        assert_eq!(ept_leaf_entry(0x1001, Perms::rw(), EPT_MT_WB), Err(EptEncodeError::Misaligned));
        // memory type the paging structures don't accept
        assert_eq!(ept_leaf_entry(0x1000, Perms::rw(), 3), Err(EptEncodeError::BadMemoryType));
        // no access bits = not a present leaf
        let none = Perms { read: false, write: false, execute: false };
        assert_eq!(ept_leaf_entry(0x1000, none, EPT_MT_WB), Err(EptEncodeError::NotPresent));
    }

    #[test]
    fn eptp_encodes_walk_length_memtype_and_pml4() {
        let pml4 = 0x7FFF_F000;
        let p = eptp(pml4, EPT_MT_WB, 4, true).unwrap();
        assert_eq!(p & 0b111, EPT_MT_WB as u64, "memory type in bits 2:0");
        assert_eq!((p >> EPT_MEMTYPE_SHIFT) & 0b111, 3, "4-level walk encodes as length-1 = 3");
        assert_eq!(p & EPTP_ENABLE_AD, EPTP_ENABLE_AD, "A/D enable set");
        assert_eq!(ept_phys(p), pml4, "PML4 address in bits 12..51");
        assert_eq!((p >> 8) & 0b1111, 0, "bits 11:8 are reserved-zero");
    }

    #[test]
    fn eptp_refuses_bad_walk_length_and_alignment() {
        assert_eq!(eptp(0x1000, EPT_MT_WB, 3, false), Err(EptEncodeError::BadWalkLength));
        assert_eq!(eptp(0x1001, EPT_MT_WB, 4, false), Err(EptEncodeError::Misaligned));
        assert_eq!(eptp(0x1000, 3, 4, false), Err(EptEncodeError::BadMemoryType));
        // without A/D enable, bit 6 is clear
        let p = eptp(0x1000, EPT_MT_WB, 4, false).unwrap();
        assert_eq!(p & EPTP_ENABLE_AD, 0);
    }

    // ── EPT page-table builder ──

    // A test frame allocator: hands out page-aligned frames from a fixed window.
    struct Bump {
        next: u64,
        end: u64,
    }
    impl FrameAllocator for Bump {
        fn alloc_frame(&mut self) -> Option<u64> {
            if self.next < self.end {
                let f = self.next;
                self.next += 0x1000;
                Some(f)
            } else {
                None
            }
        }
    }
    fn bump() -> Bump {
        Bump { next: 0x40_0000, end: 0x80_0000 } // 1024 frames from 4 MiB
    }

    #[test]
    fn build_maps_a_single_page_and_translates_it() {
        let mut ept = Ept::new(vec![enclave()]);
        ept.map(Range::new(0x1000, 0x1000), Range::new(0xAB_000, 0x1000), Perms::rw()).unwrap();
        let t = ept.build_tables(&mut bump(), EPT_MT_WB).unwrap();
        assert_eq!(t.translate(0x1000), Some(0xAB_000));
        assert_eq!(t.translate(0x1FFF), Some(0xAB_FFF)); // offset within the page is preserved
        assert_eq!(t.translate(0x2000), None); // the next page is unmapped
        assert_eq!(t.leaf_perms(0x1000), Some(Perms::rw()));
        assert_eq!(t.frame_count(), 4, "one page needs exactly PML4+PDPT+PD+PT");
    }

    #[test]
    fn built_tables_match_the_model_across_a_pt_boundary() {
        let mut ept = Ept::new(vec![enclave()]);
        // 513 pages straddling a 2 MiB boundary, so the layout spans more than one PT.
        let base_g = 0x20_0000 - 0x1000;
        let len = 0x201 * 0x1000;
        ept.map(Range::new(base_g, len), Range::new(0x100_0000, len), Perms::rx()).unwrap();
        let t = ept.build_tables(&mut bump(), EPT_MT_WB).unwrap();
        let mut off = 0;
        while off < len {
            let gpa = base_g + off;
            // the built tables must translate EXACTLY as the logic model does
            assert_eq!(t.translate(gpa), ept.translate(gpa), "mismatch at gpa {gpa:#x}");
            assert_eq!(t.leaf_perms(gpa), Some(Perms::rx()));
            off += 0x1000;
        }
    }

    #[test]
    fn adjacent_mappings_share_upper_level_tables() {
        let mut ept = Ept::new(vec![enclave()]);
        ept.map(Range::new(0x1000, 0x1000), Range::new(0x10_000, 0x1000), Perms::rw()).unwrap();
        ept.map(Range::new(0x2000, 0x1000), Range::new(0x11_000, 0x1000), Perms::rw()).unwrap();
        let t = ept.build_tables(&mut bump(), EPT_MT_WB).unwrap();
        // Two pages under the same PT → still just 4 frames, not 8: the upper tables are reused.
        assert_eq!(t.frame_count(), 4);
        assert_eq!(t.translate(0x1000), Some(0x10_000));
        assert_eq!(t.translate(0x2000), Some(0x11_000));
    }

    #[test]
    fn build_reports_out_of_frames() {
        let mut ept = Ept::new(vec![]);
        ept.map(Range::new(0x1000, 0x1000), Range::new(0x10_000, 0x1000), Perms::rw()).unwrap();
        let mut stingy = Bump { next: 0x40_0000, end: 0x40_2000 }; // 2 frames; a page needs 4
        assert!(matches!(ept.build_tables(&mut stingy, EPT_MT_WB), Err(BuildError::OutOfFrames)));
    }

    #[test]
    fn build_rejects_a_non_page_aligned_mapping() {
        // map() itself does not require 4 KiB alignment, but the page-granular table builder must.
        let mut ept = Ept::new(vec![]);
        ept.map(Range::new(0x1800, 0x1000), Range::new(0x10_800, 0x1000), Perms::rw()).unwrap();
        assert!(matches!(ept.build_tables(&mut bump(), EPT_MT_WB), Err(BuildError::Misaligned)));
    }

    #[test]
    fn build_preserves_each_leaf_permission() {
        let mut ept = Ept::new(vec![enclave()]);
        ept.map(Range::new(0x0000, 0x1000), Range::new(0x20_000, 0x1000), Perms::rx()).unwrap();
        ept.map(Range::new(0x1000, 0x1000), Range::new(0x21_000, 0x1000), Perms::ro()).unwrap();
        let t = ept.build_tables(&mut bump(), EPT_MT_WB).unwrap();
        assert_eq!(t.leaf_perms(0x0000), Some(Perms::rx()));
        assert_eq!(t.leaf_perms(0x1000), Some(Perms::ro()));
        // enclave exclusion carries in for free: a leaf into the enclave was impossible at map() time.
        assert!(ept.map(Range::new(0x9000, 0x1000), Range::new(0x9000_0000, 0x1000), Perms::rw()).is_err());
    }

    #[test]
    fn eptp_points_at_the_built_root() {
        let mut ept = Ept::new(vec![]);
        ept.map(Range::new(0, 0x1000), Range::new(0x30_000, 0x1000), Perms::rw()).unwrap();
        let t = ept.build_tables(&mut bump(), EPT_MT_WB).unwrap();
        let p = eptp(t.pml4, EPT_MT_WB, 4, true).unwrap();
        assert_eq!(ept_phys(p), t.pml4, "the EPTP must address the built PML4 root");
    }

    /// **G-1 — EVERY REFUSAL `build_tables` CAN PRODUCE, REACHED BY NAME.**
    ///
    /// `synthyrion_guardmut hunt hypervisor` on 2026-09-08: 26 mutable guards, 26 measured, 17 KILLED and
    /// **9 SURVIVED**. Three of the nine are in `build_tables` — the memory-type check, the root
    /// frame's `.ok_or(OutOfFrames)`, and the guest-physical width check — and they survived for a
    /// reason worth naming: every existing builder test passes `EPT_MT_WB`, a `bump()` with 1024
    /// frames, and a guest-physical address in the first megabyte. Those are the values a WORKING
    /// call uses, so three refusals that only fire on the other side of them had no reachable input.
    ///
    /// `build_reports_out_of_frames` looks like it covers the allocator, and does not cover THIS one:
    /// it hands over two frames, so the ROOT allocation succeeds and the failure happens later, inside
    /// `descend`. Zero frames is the only shape that reaches the root's `.ok_or`. Two allocator
    /// exhaustion points, one of them measured, and the difference is invisible from the verdict —
    /// which is why both are driven here.
    ///
    /// Non-vacuity is the named-refusal shape: `Err(_)` would be satisfied by any one of these three
    /// catching every case, so each asserts its own variant and a refusal from the wrong guard fails
    /// printing both. The positive control at the end requires the same model to BUILD when none of
    /// the three conditions holds.
    #[test]
    fn g_1_every_build_tables_refusal_is_reached_by_its_own_name() {
        fn one_page_model() -> Ept {
            let mut e = Ept::new(vec![]);
            e.map(Range::new(0x1000, 0x1000), Range::new(0x10_000, 0x1000), Perms::rw()).unwrap();
            e
        }

        // ── THE MEMORY TYPE, and the first version of this case DID NOT KILL THE GUARD. ──
        //
        // `memtype_ok` admits exactly UC (0) and WB (6). Driving all six other 3-bit values through
        // the one-page model above left `lib.rs:695` reporting `SURVIVED` on re-measurement, because
        // `ept_leaf_entry` validates the memory type AGAIN at `lib.rs:358` and returns the SAME
        // `BuildError::Encode(EptEncodeError::BadMemoryType)`. The assertion was satisfied by the
        // LAST guard in the chain while the FIRST one was absent — the exact defect this sweep's own
        // comment warns about, committed inside the fix for it.
        //
        // The shape that separates them is a model with NO MAPPINGS: the loop never runs, so
        // `ept_leaf_entry` is never called, and `lib.rs:695` is the only thing standing between a
        // caller and an `EptTables` assembled around a memory type EPT does not accept. Both shapes
        // are kept — the one-page model pins the chain, the empty model reaches the front gate.
        // Empty BY CONSTRUCTION: `Ept::new` starts with no mappings and `map` is never called on it.
        let empty_model = Ept::new(vec![]);
        for mt in [1u8, 2, 3, 4, 5, 7] {
            assert_eq!(
                empty_model.build_tables(&mut bump(), mt).err(),
                Some(BuildError::Encode(EptEncodeError::BadMemoryType)),
                "an EMPTY model with memory type {mt} must still be refused: with no mapping there \
                 is no leaf to encode, so build_tables' own check is the only one that can fire"
            );
        }
        // And the empty model with a LEGAL memory type builds, so the six above are not satisfied by
        // an empty model being refused for being empty.
        assert!(empty_model.build_tables(&mut bump(), EPT_MT_WB).is_ok());

        for mt in [1u8, 2, 3, 4, 5, 7] {
            // `.err()` rather than comparing the whole `Result`: `EptTables` is deliberately neither
            // `Debug` nor `PartialEq` (it holds a 512-entry table per frame), and a bespoke wrapper
            // to make it printable would be a fixture that exists only to satisfy an assertion.
            assert_eq!(
                one_page_model().build_tables(&mut bump(), mt).err(),
                Some(BuildError::Encode(EptEncodeError::BadMemoryType)),
                "memory type {mt} is not one EPT accepts and must be refused before a frame is taken"
            );
        }

        // The ROOT frame allocation, which is a different site from the one `build_reports_out_of_frames`
        // reaches. An allocator with nothing in it at all.
        let mut empty = Bump { next: 0x40_0000, end: 0x40_0000 };
        assert_eq!(
            one_page_model().build_tables(&mut empty, EPT_MT_WB).err(),
            Some(BuildError::OutOfFrames),
            "an allocator with ZERO frames fails at the ROOT, not inside descend"
        );

        // The guest-physical width. A 4-level walk addresses 2^48; a mapping above that must be a
        // typed refusal and never a silently truncated index into the PML4.
        let mut wide = Ept::new(vec![]);
        wide.map(Range::new(1 << GPA_BITS, 0x1000), Range::new(0x10_000, 0x1000), Perms::rw()).unwrap();
        assert_eq!(
            wide.build_tables(&mut bump(), EPT_MT_WB).err(),
            Some(BuildError::AddressTooLarge),
            "a guest-physical address at 2^48 exceeds what a 4-level walk can address"
        );
        // And the boundary from the other side, so a `>=` that became a `>` is red too: the LAST
        // addressable guest-physical page builds.
        let mut edge = Ept::new(vec![]);
        let last = (1u64 << GPA_BITS) - 0x1000;
        edge.map(Range::new(last, 0x1000), Range::new(0x10_000, 0x1000), Perms::rw()).unwrap();
        let t = edge
            .build_tables(&mut bump(), EPT_MT_WB)
            .expect("the highest addressable guest-physical page is legal");
        assert_eq!(t.translate(last), Some(0x10_000));

        // THE POSITIVE CONTROL. A builder that refused everything would satisfy every assertion above.
        let good = one_page_model().build_tables(&mut bump(), EPT_MT_WB).expect("the model builds");
        assert_eq!(good.translate(0x1000), Some(0x10_000));
    }

    /// **G-2 — THE EPT WALK REPORTS AN ABSENT UPPER LEVEL, NOT JUST AN ABSENT LEAF.**
    ///
    /// `translate` and `leaf_perms` each walk PML4 -> PDPT -> PD checking `e == 0` at every level, then
    /// check `pte == 0` at the leaf. The sweep reported the LEAF checks covered and **three of the
    /// four upper-level checks SURVIVED** (`lib.rs:636`, `:654`, `:660`), and the cause is one line in
    /// `build_maps_a_single_page_and_translates_it`: it asserts `translate(0x2000) == None`, and
    /// `0x2000` shares a PT with the mapped `0x1000`. Every existing "unmapped" fixture in this file
    /// is unmapped *within a table that exists*, so the walk never once ran off a missing directory.
    ///
    /// The distinction is not cosmetic. An upper-level entry that reads as present when it is not
    /// sends the walk to `ept_phys(0)` — physical frame zero — and continues indexing there, so the
    /// failure mode of a missing `e == 0` is a translation that returns an ANSWER rather than `None`.
    ///
    /// Every level is driven separately, at a guest-physical address whose index differs from the
    /// mapped page's at that level and matches it above, so each case reaches exactly one of the three
    /// checks. Both walkers are asked, because they are two copies of the same loop and a fix applied
    /// to one would leave the other unmeasured.
    #[test]
    fn g_2_a_walk_off_a_missing_upper_level_is_none_in_both_walkers() {
        let mut ept = Ept::new(vec![]);
        ept.map(Range::new(0x1000, 0x1000), Range::new(0xAB_000, 0x1000), Perms::rw()).unwrap();
        let t = ept.build_tables(&mut bump(), EPT_MT_WB).unwrap();

        // Each address diverges from the mapped page at exactly one level of the walk.
        let cases: [(&str, u64); 3] = [
            ("a different PML4 slot — the PDPT does not exist", 1u64 << 39),
            ("the same PML4 slot, a different PDPT slot — the PD does not exist", 1u64 << 30),
            ("the same PD entry is absent — the PT does not exist", 1u64 << 21),
        ];
        for (why, gpa) in cases {
            assert_eq!(t.translate(gpa), None, "translate: {why} ({gpa:#x})");
            assert_eq!(t.leaf_perms(gpa), None, "leaf_perms: {why} ({gpa:#x})");
        }

        // An absent LEAF entry under tables that all exist. `translate` was already asserted here by
        // `build_maps_a_single_page_and_translates_it`; `leaf_perms` was not, and its `pte == 0` at
        // `lib.rs:660` therefore had nothing driving it. Without that check `leaf_perms` returns
        // `Some(Perms { r: false, w: false, x: false })` for an unmapped page — a caller asking "what
        // rights does this page carry" gets an answer about a page that does not exist.
        assert_eq!(t.translate(0x2000), None, "same PT, absent entry");
        assert_eq!(t.leaf_perms(0x2000), None, "same PT, absent entry — NOT Some(no rights)");

        // ── AND THE PART THAT MAKES `e == 0` LOAD-BEARING, which the three cases above do not. ──
        //
        // Re-measurement said `lib.rs:636` and `:654` still SURVIVED after those cases were added,
        // and the reason is the allocator. Neutralise `e == 0` and the walk sets `frame =
        // ept_phys(0) = 0`, then does `self.tables.get(&0)?` — which is `None` for any allocator
        // whose frames start above zero, so the walk returns `None` anyway and nothing can tell.
        //
        // **The check is only unreachable while physical frame 0 is never a table.** That is a
        // property of the ALLOCATOR, not of this code, and `FrameAllocator` is a trait any caller may
        // implement. An allocator that hands out frame 0 makes "this entry is absent" and "this entry
        // points at the root" the same 64-bit value, and the walk then indexes the ROOT table with
        // the next level's bits and returns an ANSWER for an address that is not mapped.
        //
        // So the case is driven against exactly that allocator. With the guard present both walkers
        // say `None`; with it neutralised, `translate` returns `Some(..)` for an unmapped GPA.
        let mut at_zero = Bump { next: 0, end: 0x10_000 };
        let mut ept0 = Ept::new(vec![]);
        ept0.map(Range::new(0x1000, 0x1000), Range::new(0xAB_000, 0x1000), Perms::rw()).unwrap();
        let t0 = ept0.build_tables(&mut at_zero, EPT_MT_WB).unwrap();
        assert_eq!(t0.pml4, 0, "FIXTURE: this allocator must place the root AT frame zero");
        for (why, gpa) in cases {
            assert_eq!(
                t0.translate(gpa),
                None,
                "translate over a root at frame 0: {why} ({gpa:#x}) — an absent upper-level entry \
                 must not be read as a pointer back to the root"
            );
            assert_eq!(t0.leaf_perms(gpa), None, "leaf_perms over a root at frame 0: {why}");
        }

        // THE POSITIVE CONTROL, in both walkers and under both allocators: the mapped page still
        // resolves and still carries its permissions. Without it, a walk that returned `None` for
        // everything would pass every assertion above.
        assert_eq!(t.translate(0x1000), Some(0xAB_000));
        assert_eq!(t.leaf_perms(0x1000), Some(Perms::rw()));
        assert_eq!(t0.translate(0x1000), Some(0xAB_000));
        assert_eq!(t0.leaf_perms(0x1000), Some(Perms::rw()));
    }

    // ── VMCS builder ──

    // A capability MSR that allows every control (may-be-1 = all) and forces none (must-be-1 = 0).
    const PERMISSIVE: u64 = 0xFFFF_FFFF_0000_0000;
    fn caps() -> VmxCaps {
        VmxCaps {
            pinbased: PERMISSIVE,
            procbased: PERMISSIVE,
            procbased2: PERMISSIVE,
            exit: PERMISSIVE,
            entry: PERMISSIVE,
        }
    }
    fn gstate() -> GuestState {
        GuestState::minimal_flat64(0x8000_0021, 0x1000, 0x2020, 0x1_0000, 0x2_0000)
    }
    fn hstate() -> HostState {
        HostState {
            cr0: 0x8000_0021,
            cr3: 0x10_0000,
            cr4: 0x2020,
            rip: 0xFFFF_0000,
            rsp: 0xFFFF_8000,
            cs: 0x08,
            ss: 0x10,
            ds: 0x10,
            es: 0x10,
            fs: 0x10,
            gs: 0x10,
            tr: 0x18,
            fs_base: 0,
            gs_base: 0,
            tr_base: 0x20_0000,
            gdtr_base: 0x21_0000,
            idtr_base: 0x22_0000,
        }
    }

    #[test]
    fn vmcs_build_sets_the_critical_fields() {
        use vmcs_field as f;
        // Build a real EPTP so the two builders compose, then thread it into the VMCS.
        let e = eptp(0x5_5000, EPT_MT_WB, 4, true).unwrap();
        let w = build_vmcs(&caps(), e, &gstate(), &hstate()).unwrap();

        // The classic gotcha: the VMCS link pointer MUST be all-ones or VM-entry fails instantly.
        assert_eq!(vmcs_value(&w, f::VMCS_LINK_POINTER), Some(0xFFFF_FFFF_FFFF_FFFF));
        assert_eq!(vmcs_value(&w, f::EPT_POINTER), Some(e), "the EPTP is wired into the VMCS");
        assert_eq!(vmcs_value(&w, f::GUEST_RIP), Some(0x1_0000));
        assert_eq!(vmcs_value(&w, f::HOST_RSP), Some(0xFFFF_8000));

        // The enabling control bits survived resolution against the (permissive) CPU.
        let cpu = vmcs_value(&w, f::CPU_BASED_VM_EXEC_CONTROL).unwrap() as u32;
        let cpu2 = vmcs_value(&w, f::SECONDARY_VM_EXEC_CONTROL).unwrap() as u32;
        let entry = vmcs_value(&w, f::VM_ENTRY_CONTROLS).unwrap() as u32;
        let exit = vmcs_value(&w, f::VM_EXIT_CONTROLS).unwrap() as u32;
        assert!(cpu & CPU_ACTIVATE_SECONDARY_CONTROLS != 0, "secondary controls activated");
        assert!(cpu2 & CPU2_ENABLE_EPT != 0, "EPT enabled");
        assert!(entry & ENTRY_IA32E_MODE_GUEST != 0, "guest enters long mode");
        assert!(exit & EXIT_HOST_ADDRESS_SPACE_SIZE != 0, "host resumes 64-bit");
    }

    #[test]
    fn vmcs_build_writes_every_guest_segment_and_descriptor_table() {
        use vmcs_field as f;
        let e = eptp(0x5_5000, EPT_MT_WB, 4, true).unwrap();
        let w = build_vmcs(&caps(), e, &gstate(), &hstate()).unwrap();

        // CS is the flat 64-bit code segment minimal_flat64() built.
        assert_eq!(vmcs_value(&w, f::GUEST_CS_SELECTOR), Some(0x08));
        assert_eq!(vmcs_value(&w, f::GUEST_CS_BASE), Some(0));
        assert_eq!(vmcs_value(&w, f::GUEST_CS_ACCESS_RIGHTS), Some(SegAccessRights::code64().encode() as u64));

        // LDTR is unusable; TR must NOT be, per SDM Vol.3 §26.3.1.2 (unlike LDTR, TR has no "unused").
        let ldtr_ar = SegAccessRights::decode(vmcs_value(&w, f::GUEST_LDTR_ACCESS_RIGHTS).unwrap() as u32);
        let tr_ar = SegAccessRights::decode(vmcs_value(&w, f::GUEST_TR_ACCESS_RIGHTS).unwrap() as u32);
        assert!(ldtr_ar.unusable, "a guest with no LDT must mark LDTR unusable");
        assert!(!tr_ar.unusable, "TR must always be usable at VM-entry");

        // GDTR/IDTR ride along with the rest of the descriptor-table state.
        assert_eq!(vmcs_value(&w, f::GUEST_GDTR_BASE), Some(0));
        assert_eq!(vmcs_value(&w, f::GUEST_IDTR_BASE), Some(0));
    }

    #[test]
    fn vmcs_build_writes_host_segment_bases_the_cpu_cannot_rederive() {
        use vmcs_field as f;
        let e = eptp(0x5_5000, EPT_MT_WB, 4, true).unwrap();
        let h = hstate();
        let w = build_vmcs(&caps(), e, &gstate(), &h).unwrap();

        // FS/GS/TR/GDTR/IDTR load their base straight from the VMCS on VM-exit; every other host
        // segment reloads via its selector alone, so only these five natural-width fields exist.
        assert_eq!(vmcs_value(&w, f::HOST_FS_BASE), Some(h.fs_base));
        assert_eq!(vmcs_value(&w, f::HOST_GS_BASE), Some(h.gs_base));
        assert_eq!(vmcs_value(&w, f::HOST_TR_BASE), Some(h.tr_base));
        assert_eq!(vmcs_value(&w, f::HOST_GDTR_BASE), Some(h.gdtr_base));
        assert_eq!(vmcs_value(&w, f::HOST_IDTR_BASE), Some(h.idtr_base));
        assert_eq!(vmcs_value(&w, f::HOST_TR_SELECTOR), Some(h.tr as u64));
    }

    #[test]
    fn mandatory_control_bits_are_forced_on() {
        // A CPU that MANDATES pin-based bit 2 (must-be-1) even though the builder asked for nothing there.
        let mut c = caps();
        c.pinbased = (0xFFFF_FFFFu64 << 32) | (1 << 2);
        let w = build_vmcs(&c, 0x1000, &gstate(), &hstate()).unwrap();
        assert!(vmcs_value(&w, vmcs_field::PIN_BASED_VM_EXEC_CONTROL).unwrap() as u32 & (1 << 2) != 0);
    }

    #[test]
    fn a_cpu_without_ept_is_reported() {
        let mut c = caps();
        c.procbased2 = (0xFFFF_FFFFu64 & !(1u64 << 1)) << 32; // enable-EPT not offered
        assert_eq!(build_vmcs(&c, 0x1000, &gstate(), &hstate()), Err(VmcsError::EptNotSupported));
    }

    #[test]
    fn a_cpu_without_secondary_controls_is_reported() {
        let mut c = caps();
        c.procbased = 0x7FFF_FFFFu64 << 32; // activate-secondary (bit 31) not offered
        assert_eq!(
            build_vmcs(&c, 0x1000, &gstate(), &hstate()),
            Err(VmcsError::SecondaryControlsUnavailable)
        );
    }

    #[test]
    fn a_cpu_without_long_mode_entry_is_reported() {
        let mut c = caps();
        c.entry = (0xFFFF_FFFFu64 & !(1u64 << 9)) << 32; // IA-32e-mode-guest not offered
        assert_eq!(
            build_vmcs(&c, 0x1000, &gstate(), &hstate()),
            Err(VmcsError::LongModeEntryUnsupported)
        );
    }

    // ── VmxReadiness ──
    #[test]
    fn no_vmx_bit_means_not_supported_regardless_of_msr() {
        // MSR fully locked-and-enabled, but CPUID says the CPU has no VT-x — CPUID wins.
        assert_eq!(assess_vmx(0, 0b101), VmxReadiness::NotSupported);
    }

    #[test]
    fn vmx_supported_but_firmware_has_not_locked_yet() {
        assert_eq!(assess_vmx(CPUID1_ECX_VMX, 0), VmxReadiness::UnlockedByFirmware);
        // lock bit clear even with other bits noisy — still unlocked
        assert_eq!(assess_vmx(CPUID1_ECX_VMX, 0b100), VmxReadiness::UnlockedByFirmware);
    }

    #[test]
    fn vmx_locked_and_enabled_is_ready() {
        let msr = FEATURE_CONTROL_LOCK | FEATURE_CONTROL_VMXON_OUTSIDE_SMX;
        assert_eq!(assess_vmx(CPUID1_ECX_VMX, msr), VmxReadiness::Ready);
    }

    #[test]
    fn vmx_locked_but_firmware_disabled_it_permanently() {
        let msr = FEATURE_CONTROL_LOCK; // locked, enable bit clear
        assert_eq!(assess_vmx(CPUID1_ECX_VMX, msr), VmxReadiness::LockedDisabled);
    }

    #[test]
    fn unrelated_cpuid_and_msr_bits_are_ignored() {
        // noisy CPUID with the VMX bit set + noisy MSR with lock+enable set — extra bits don't matter.
        let noisy_cpuid = CPUID1_ECX_VMX | 0xFF00_00A1;
        let noisy_msr = FEATURE_CONTROL_LOCK | FEATURE_CONTROL_VMXON_OUTSIDE_SMX | 0xFFFF_FFF0;
        assert_eq!(assess_vmx(noisy_cpuid, noisy_msr), VmxReadiness::Ready);
    }

    // ── VMCS construction ──

    #[test]
    fn revision_id_masks_off_the_reserved_high_bit() {
        // bit 31 set (reserved, must be ignored), bit 30..0 = the real revision ID.
        let basic = 0xFFFF_FFFF_8000_0001u64;
        assert_eq!(vmcs_revision_id(basic), 1);
        // a realistic-shaped value: revision 0x0000_0001, region size in bits 44:32, true-MSR bit 55 set.
        let realistic = (1u64 << 55) | (0x1000u64 << 32) | 0x0000_0001;
        assert_eq!(vmcs_revision_id(realistic), 1);
        assert_eq!(vmcs_region_size(realistic), 0x1000);
        assert!(has_true_capability_msrs(realistic));
    }

    #[test]
    fn true_capability_bit_off_by_default() {
        assert!(!has_true_capability_msrs(0x0000_0001_0000_0001));
    }

    #[test]
    fn resolve_controls_forces_required_bits_on() {
        // low32 = must-be-1 mask, high32 = may-be-1 mask. Bit 0 is CPU-mandated on even though the
        // caller never asked for it — real firmware does this (e.g. "external-interrupt exiting" on
        // some pinbased-control MSRs).
        let must_be_1: u32 = 0b0000_0001;
        let may_be_1: u32 = 0b0000_1111;
        let msr = ((may_be_1 as u64) << 32) | must_be_1 as u64;
        let resolved = resolve_controls(0, msr);
        assert_eq!(resolved, must_be_1, "a CPU-mandated bit must appear even if not requested");
    }

    #[test]
    fn resolve_controls_drops_unimplemented_bits() {
        // caller wants bit 4, but the CPU's may-be-1 mask doesn't include it -> dropped, not silently kept.
        let must_be_1: u32 = 0;
        let may_be_1: u32 = 0b0000_1111; // bits 0..3 only
        let msr = ((may_be_1 as u64) << 32) | must_be_1 as u64;
        let desired = 1 << 4;
        let resolved = resolve_controls(desired, msr);
        assert_eq!(resolved, 0);
        assert!(!controls_satisfy(desired, resolved), "caller must detect the CPU refused this control");
    }

    #[test]
    fn resolve_controls_keeps_desired_bits_the_cpu_allows() {
        let must_be_1: u32 = 0b0000_0001;
        let may_be_1: u32 = 0b0000_1111;
        let msr = ((may_be_1 as u64) << 32) | must_be_1 as u64;
        let desired = 0b0000_1010; // bits 1 and 3, both within the may-be-1 mask
        let resolved = resolve_controls(desired, msr);
        assert_eq!(resolved, 0b0000_1011); // desired bits kept, plus the mandated bit 0
        assert!(controls_satisfy(desired, resolved));
    }

    #[test]
    fn resolve_controls_is_idempotent() {
        // re-resolving an already-resolved value must be a no-op (real init code calls this once per
        // control field; idempotency is what makes that safe to do again after a hot-restart).
        let msr = (0b1111_0000_u64 << 32) | 0b0000_0011;
        let once = resolve_controls(0b1010_1010, msr);
        let twice = resolve_controls(once, msr);
        assert_eq!(once, twice);
    }

    #[test]
    fn vmcs_field_encodings_are_distinct() {
        use vmcs_field::*;
        let all = [
            VIRTUAL_PROCESSOR_ID, PIN_BASED_VM_EXEC_CONTROL, CPU_BASED_VM_EXEC_CONTROL, EXCEPTION_BITMAP,
            VM_EXIT_CONTROLS, VM_ENTRY_CONTROLS, SECONDARY_VM_EXEC_CONTROL, EPT_POINTER, VMCS_LINK_POINTER,
            GUEST_CR0, GUEST_CR3, GUEST_CR4, GUEST_RSP, GUEST_RIP, GUEST_RFLAGS,
            HOST_CR0, HOST_CR3, HOST_CR4, HOST_RSP, HOST_RIP,
            GUEST_ES_SELECTOR, GUEST_CS_SELECTOR, GUEST_SS_SELECTOR, GUEST_DS_SELECTOR,
            GUEST_FS_SELECTOR, GUEST_GS_SELECTOR, GUEST_LDTR_SELECTOR, GUEST_TR_SELECTOR,
            GUEST_ES_LIMIT, GUEST_CS_LIMIT, GUEST_SS_LIMIT, GUEST_DS_LIMIT, GUEST_FS_LIMIT,
            GUEST_GS_LIMIT, GUEST_LDTR_LIMIT, GUEST_TR_LIMIT, GUEST_GDTR_LIMIT, GUEST_IDTR_LIMIT,
            GUEST_ES_ACCESS_RIGHTS, GUEST_CS_ACCESS_RIGHTS, GUEST_SS_ACCESS_RIGHTS,
            GUEST_DS_ACCESS_RIGHTS, GUEST_FS_ACCESS_RIGHTS, GUEST_GS_ACCESS_RIGHTS,
            GUEST_LDTR_ACCESS_RIGHTS, GUEST_TR_ACCESS_RIGHTS,
            GUEST_ES_BASE, GUEST_CS_BASE, GUEST_SS_BASE, GUEST_DS_BASE, GUEST_FS_BASE, GUEST_GS_BASE,
            GUEST_LDTR_BASE, GUEST_TR_BASE, GUEST_GDTR_BASE, GUEST_IDTR_BASE,
            HOST_ES_SELECTOR, HOST_CS_SELECTOR, HOST_SS_SELECTOR, HOST_DS_SELECTOR,
            HOST_FS_SELECTOR, HOST_GS_SELECTOR, HOST_TR_SELECTOR,
            HOST_FS_BASE, HOST_GS_BASE, HOST_TR_BASE, HOST_GDTR_BASE, HOST_IDTR_BASE,
            VM_INSTRUCTION_ERROR, VM_EXIT_REASON, VM_EXIT_INSTRUCTION_LENGTH, EXIT_QUALIFICATION,
            GUEST_LINEAR_ADDRESS,
        ];
        for i in 0..all.len() {
            for j in (i + 1)..all.len() {
                assert_ne!(all[i], all[j], "duplicate VMCS field encoding at indices {i}/{j}");
            }
        }
    }

    // ── Segment access rights ──

    #[test]
    fn code64_and_data_and_unused_round_trip_through_encode_decode() {
        for sar in [SegAccessRights::code64(), SegAccessRights::data(), SegAccessRights::unused()] {
            assert_eq!(SegAccessRights::decode(sar.encode()), sar, "lossy round trip for {sar:?}");
        }
    }

    #[test]
    fn code64_sets_long_mode_and_clears_db_per_sdm_26_3_1_2() {
        let cs = SegAccessRights::code64();
        assert!(cs.long_mode, "64-bit code segment must set L");
        assert!(!cs.db, "SDM Vol.3 26.3.1.2: D/B must be 0 when L is 1");
        assert!(cs.present && cs.code_or_data);
    }

    #[test]
    fn unused_segment_sets_only_the_unusable_bit() {
        let ldtr = SegAccessRights::unused();
        assert!(ldtr.unusable);
        assert!(!ldtr.present, "an unusable segment is not present");
        assert_eq!(ldtr.encode() & (1 << SAR_UNUSABLE_BIT), 1 << SAR_UNUSABLE_BIT);
    }

    #[test]
    fn encode_places_each_field_at_its_sdm_bit_position() {
        let sar = SegAccessRights {
            segment_type: 0xA,
            code_or_data: true,
            dpl: 3,
            present: true,
            avl: true,
            long_mode: false,
            db: true,
            granularity: true,
            unusable: false,
        };
        let v = sar.encode();
        assert_eq!(v & 0xF, 0xA, "type in bits 3:0");
        assert_eq!((v >> SAR_S_BIT) & 1, 1);
        assert_eq!((v >> SAR_DPL_SHIFT) & 0b11, 3, "DPL in bits 6:5");
        assert_eq!((v >> SAR_PRESENT_BIT) & 1, 1);
        assert_eq!((v >> SAR_AVL_BIT) & 1, 1);
        assert_eq!((v >> SAR_LONG_MODE_BIT) & 1, 0);
        assert_eq!((v >> SAR_DB_BIT) & 1, 1);
        assert_eq!((v >> SAR_GRANULARITY_BIT) & 1, 1);
        assert_eq!((v >> SAR_UNUSABLE_BIT) & 1, 0);
    }

    // ── VM-exit reason decoding ──

    #[test]
    fn ordinary_exits_are_not_entry_failures() {
        assert!(!vmexit_is_entry_failure(12)); // HLT
        assert!(!vmexit_is_entry_failure(48)); // EPT violation
    }

    #[test]
    fn entry_failure_bit_is_independent_of_the_basic_reason() {
        let raw = 33u32 | (1 << 31);
        assert!(vmexit_is_entry_failure(raw));
        assert_eq!(vmexit_basic_reason(raw), VmExitReason::EntryFailureInvalidGuestState);
    }

    #[test]
    fn known_basic_reasons_decode_to_their_named_variant() {
        assert_eq!(vmexit_basic_reason(10), VmExitReason::Cpuid);
        assert_eq!(vmexit_basic_reason(12), VmExitReason::Hlt);
        assert_eq!(vmexit_basic_reason(18), VmExitReason::Vmcall);
        assert_eq!(vmexit_basic_reason(30), VmExitReason::IoInstruction);
        assert_eq!(vmexit_basic_reason(31), VmExitReason::Rdmsr);
        assert_eq!(vmexit_basic_reason(32), VmExitReason::Wrmsr);
        assert_eq!(vmexit_basic_reason(48), VmExitReason::EptViolation);
        assert_eq!(vmexit_basic_reason(49), VmExitReason::EptMisconfig);
    }

    #[test]
    fn vmx_instruction_exits_span_their_whole_sdm_range() {
        for reason in 19..=27u32 {
            assert_eq!(vmexit_basic_reason(reason), VmExitReason::VmxInstruction, "reason {reason}");
        }
    }

    #[test]
    fn unnamed_reason_surfaces_as_other_with_its_raw_number() {
        assert_eq!(vmexit_basic_reason(9001), VmExitReason::Other(9001));
    }

    #[test]
    fn high_bits_above_the_16_bit_basic_reason_are_ignored() {
        // A real VM_EXIT_REASON only ever has bit 31 (entry-failure) set alongside the low 16 bits —
        // this proves the decoder does not accidentally fold that bit into the basic-reason match.
        assert_eq!(vmexit_basic_reason(12 | (1 << 31)), VmExitReason::Hlt);
    }

    // ── VM-entry field completeness (step-6 lane, 2026-08-17) ──────────────────────────────────────
    // These two tests exist because 49 tests passed over a VMCS builder that was 22 fields short of a
    // legal VM-entry. A builder is only "complete" against a list written INDEPENDENTLY of it, and the
    // test must go red when a field is removed — verified by deleting `GUEST_ACTIVITY_STATE`'s push
    // from `build_vmcs_flat`, which turned the first test below red naming exactly `0x4826`.

    fn caps_all_permissive() -> VmxCaps {
        // Low 32 = must-be-1 (nothing forced), high 32 = may-be-1 (everything offered).
        let permissive = 0xFFFF_FFFF_0000_0000u64;
        VmxCaps {
            pinbased: permissive,
            procbased: permissive,
            procbased2: permissive,
            exit: permissive,
            entry: permissive,
        }
    }

    fn host_state_probe() -> HostState {
        HostState {
            cr0: 0x8000_0033, cr3: 0x1000, cr4: 0x2000,
            rip: 0xDEAD_0000, rsp: 0xBEEF_0000,
            cs: 0x08, ss: 0x10, ds: 0x10, es: 0x10, fs: 0x10, gs: 0x10, tr: 0x18,
            fs_base: 0, gs_base: 0, tr_base: 0x7000, gdtr_base: 0x8000, idtr_base: 0x9000,
        }
    }

    #[test]
    fn build_vmcs_flat_covers_every_required_field() {
        let guest = GuestState::minimal_flat64(0x8000_0033, 0x1000, 0x2000, 0x4000, 0x5000);
        let writes = build_vmcs_flat(&caps_all_permissive(), &guest, &host_state_probe()).unwrap();
        let missing = missing_required_fields(&writes);
        assert!(missing.is_empty(), "build_vmcs_flat omits VM-entry fields: {missing:x?}");
    }

    #[test]
    fn the_original_ept_builder_is_measurably_incomplete() {
        // NOT a failure of `build_vmcs` — it was written as control-resolution logic and never
        // executed. This PINS the size of the gap the roadmap's step-6 row was really describing, so
        // that closing it is visible as this number moving rather than as an assertion in prose.
        let guest = GuestState::minimal_flat64(0x8000_0033, 0x1000, 0x2000, 0x4000, 0x5000);
        let writes = build_vmcs(&caps_all_permissive(), 0x1006, &guest, &host_state_probe()).unwrap();
        let missing = missing_required_fields(&writes);
        assert_eq!(
            missing.len(),
            22,
            "the EPT builder's VM-entry field gap changed; missing = {missing:x?}"
        );
    }

    #[test]
    fn ept_tables_eptp_encodes_the_assembled_root() {
        // A built EPT tree's own `.eptp()` must carry its allocated PML4 root in the address field and
        // encode a 4-level walk — the connection point between the assembled tables and a VMCS.
        let mut ept = Ept::new(vec![enclave()]);
        ept.map(Range::new(0, 0x1000), Range::new(0x40_0000, 0x1000), Perms::rw()).unwrap();
        let tables = ept.build_tables(&mut bump(), EPT_MT_WB).unwrap();
        let p = tables.eptp(EPT_MT_WB, false).unwrap();
        assert_eq!(ept_phys(p), tables.pml4, "EPTP address field is the PML4 root");
        assert_eq!(p & 0x7, EPT_MT_WB as u64, "memory type WB in bits 2:0");
        assert_eq!((p >> EPT_MEMTYPE_SHIFT) & 0x7, 3, "walk length-1 = 3 (a 4-level walk)");
    }

    #[test]
    fn build_vmcs_flat_ept_populates_eptp_from_the_ept_root() {
        // THE WIRING PROOF: the EPT_POINTER in a launch-complete VMCS is the eptp of a REAL built EPT
        // tree, not a hand-picked constant. Build the tree, derive its eptp through the tree's own
        // `.eptp()`, hand it to the builder, and read the field back out of the VMWRITE list.
        let mut ept = Ept::new(vec![enclave()]);
        ept.map(Range::new(0, 0x2000), Range::new(0x40_0000, 0x2000), Perms::rx()).unwrap();
        let tables = ept.build_tables(&mut bump(), EPT_MT_WB).unwrap();
        let root_eptp = tables.eptp(EPT_MT_WB, false).unwrap();

        let guest = GuestState::minimal_flat64(0x8000_0033, 0x1000, 0x2000, 0x4000, 0x5000);
        let writes =
            build_vmcs_flat_ept(&caps_all_permissive(), root_eptp, &guest, &host_state_probe()).unwrap();

        assert_eq!(
            vmcs_value(&writes, vmcs_field::EPT_POINTER),
            Some(root_eptp),
            "EPT_POINTER must be the built tree's eptp"
        );
        assert_eq!(
            ept_phys(vmcs_value(&writes, vmcs_field::EPT_POINTER).unwrap()),
            tables.pml4,
            "and its address field must be the EPT PML4 root"
        );
        // The CPU ignores the EPT_POINTER entirely unless secondary controls are active and EPT enabled.
        let cpu = vmcs_value(&writes, vmcs_field::CPU_BASED_VM_EXEC_CONTROL).unwrap() as u32;
        assert!(cpu & CPU_ACTIVATE_SECONDARY_CONTROLS != 0, "secondary controls activated");
        let cpu2 = vmcs_value(&writes, vmcs_field::SECONDARY_VM_EXEC_CONTROL).unwrap() as u32;
        assert!(cpu2 & CPU2_ENABLE_EPT != 0, "EPT enabled in the secondary controls");
    }

    #[test]
    fn build_vmcs_flat_ept_stays_vm_entry_complete() {
        // Adding EPT must not drop any of the fields a real VM-entry validates: the flat+EPT list is a
        // superset of the flat list, so completeness carries.
        let guest = GuestState::minimal_flat64(0x8000_0033, 0x1000, 0x2000, 0x4000, 0x5000);
        let writes =
            build_vmcs_flat_ept(&caps_all_permissive(), 0x1_001E, &guest, &host_state_probe()).unwrap();
        assert!(
            missing_required_fields(&writes).is_empty(),
            "flat+EPT VMCS must stay complete"
        );
        // Exactly one CPU_BASED row survives the in-place override — no duplicate whose value would
        // depend on VMWRITE order.
        let n = writes
            .iter()
            .filter(|(f, _)| *f == vmcs_field::CPU_BASED_VM_EXEC_CONTROL)
            .count();
        assert_eq!(n, 1, "one CPU_BASED_VM_EXEC_CONTROL row, not a duplicate");
    }

    /// **G-3 — A WITHHELD CPU CAPABILITY IS REFUSED BY *EVERY* BUILDER THAT CHECKS IT.**
    ///
    /// The sweep's sharpest hypervisor finding, because the guard is not missing — it is duplicated
    /// and measured on one copy. `build_vmcs`'s three capability checks (`lib.rs:1383`, `:1387`,
    /// `:1392`) are all KILLED: `a_cpu_without_ept_is_reported`,
    /// `a_cpu_without_secondary_controls_is_reported` and `a_cpu_without_long_mode_entry_is_reported`
    /// drive them. The SAME checks in the flat builders are `lib.rs:1523` (long-mode entry, in
    /// `build_vmcs_flat`) and `lib.rs:1630` (secondary controls, in `build_vmcs_flat_ept`), and both
    /// SURVIVED — the tests only ever call `build_vmcs`, and `build_vmcs_flat_ept_refuses_a_cpu_without_ept`
    /// is the single exception, covering one of the flat builders' three checks.
    ///
    /// So the capability gate was measured on one of three call paths. Anything reaching the guest
    /// through `build_vmcs_flat` or `build_vmcs_flat_ept` — which is the path `boot_uefi` takes — had
    /// an unproven gate in front of it, and the failure it stops is not a wrong answer: without it the
    /// builder emits a VMCS the CPU cannot enter, or worse enters with a control the hardware silently
    /// ignores.
    ///
    /// This is a MATRIX over (builder x withheld capability), not three more single tests, precisely
    /// because the defect was a builder nobody asked. A fourth builder added later is one row.
    #[test]
    fn g_3_every_builder_refuses_every_withheld_capability_it_gates_on() {
        fn guest() -> GuestState {
            GuestState::minimal_flat64(0x8000_0033, 0x1000, 0x2000, 0x4000, 0x5000)
        }
        // Withhold ONE may-be-1 bit from an otherwise fully permissive CPU, so a refusal can only come
        // from the capability under test and never from a neighbouring one.
        fn without(field: fn(&mut VmxCaps) -> &mut u64, bit: u32) -> VmxCaps {
            let mut c = caps_all_permissive();
            *field(&mut c) &= !(1u64 << (32 + bit));
            c
        }

        // (builder name, withheld capability, the caps, the refusal every builder that gates on it owes)
        const SECONDARY_BIT: u32 = 31;
        const EPT_BIT: u32 = 1;
        const LONG_MODE_BIT: u32 = 9;

        // ── build_vmcs: all three, the already-measured control row of the matrix.
        let g = guest();
        let h = host_state_probe();
        assert_eq!(
            build_vmcs(&without(|c| &mut c.procbased, SECONDARY_BIT), 0x1000, &g, &h),
            Err(VmcsError::SecondaryControlsUnavailable)
        );
        assert_eq!(
            build_vmcs(&without(|c| &mut c.procbased2, EPT_BIT), 0x1000, &g, &h),
            Err(VmcsError::EptNotSupported)
        );
        assert_eq!(
            build_vmcs(&without(|c| &mut c.entry, LONG_MODE_BIT), 0x1000, &g, &h),
            Err(VmcsError::LongModeEntryUnsupported)
        );

        // ── build_vmcs_flat: gates on long-mode entry ONLY. Secondary controls and EPT are
        //    deliberately not activated there, so it must NOT refuse for either — a builder that
        //    refused everything would satisfy the row above it.
        assert_eq!(
            build_vmcs_flat(&without(|c| &mut c.entry, LONG_MODE_BIT), &g, &h),
            Err(VmcsError::LongModeEntryUnsupported),
            "lib.rs:1523 — the flat builder's own long-mode gate, which nothing drove"
        );
        assert!(
            build_vmcs_flat(&without(|c| &mut c.procbased, SECONDARY_BIT), &g, &h).is_ok(),
            "the flat builder does not activate secondary controls, so withholding them is not its \
             business — asserting otherwise would pin a gate it must not have"
        );
        assert!(
            build_vmcs_flat(&without(|c| &mut c.procbased2, EPT_BIT), &g, &h).is_ok(),
            "and it uses no EPT"
        );

        // ── build_vmcs_flat_ept: gates on all three — its own two, plus long-mode inherited through
        //    the `?` on build_vmcs_flat. The inherited one is asserted because a refactor that stopped
        //    delegating would drop it silently.
        assert_eq!(
            build_vmcs_flat_ept(&without(|c| &mut c.procbased, SECONDARY_BIT), 0x1_001E, &g, &h),
            Err(VmcsError::SecondaryControlsUnavailable),
            "lib.rs:1630 — EPT lives in the secondary controls; without them the EPT_POINTER is a \
             field the hardware never reads, and the guest runs on the host CR3"
        );
        assert_eq!(
            build_vmcs_flat_ept(&without(|c| &mut c.procbased2, EPT_BIT), 0x1_001E, &g, &h),
            Err(VmcsError::EptNotSupported)
        );
        assert_eq!(
            build_vmcs_flat_ept(&without(|c| &mut c.entry, LONG_MODE_BIT), 0x1_001E, &g, &h),
            Err(VmcsError::LongModeEntryUnsupported),
            "inherited from build_vmcs_flat through `?` — pinned so a refactor cannot drop it"
        );

        // THE POSITIVE CONTROL: on a fully permissive CPU all three builders succeed.
        let all = caps_all_permissive();
        assert!(build_vmcs(&all, 0x1000, &g, &h).is_ok());
        assert!(build_vmcs_flat(&all, &g, &h).is_ok());
        assert!(build_vmcs_flat_ept(&all, 0x1_001E, &g, &h).is_ok());
    }

    #[test]
    fn build_vmcs_flat_ept_refuses_a_cpu_without_ept() {
        // NEGATIVE CONTROL: a CPU whose procbased2 does not offer bit 1 (EPT) yields a typed refusal,
        // never a VMCS that quietly runs the guest on the host CR3 with an ignored EPT_POINTER.
        let mut caps = caps_all_permissive();
        caps.procbased2 = 0xFFFF_FFFD_0000_0000; // may-be-1 for everything EXCEPT bit 1 (EPT)
        let guest = GuestState::minimal_flat64(0x8000_0033, 0x1000, 0x2000, 0x4000, 0x5000);
        assert_eq!(
            build_vmcs_flat_ept(&caps, 0x1_001E, &guest, &host_state_probe()),
            Err(VmcsError::EptNotSupported)
        );
    }

    // ── EXECUTE-ONLY EPT (XOM): the encoding, the capability gate, and the CPU's own witness ──────
    // These tests are driven by NUMBERS THE HARDWARE PRODUCED, not by numbers chosen to pass:
    //   * 0x0000_0f01_0633_4141 is IA32_VMX_EPT_VPID_CAP read out of /dev/cpu/0/msr on the test server's
    //     Xeon E3-1220 v3 on 2026-09-08.
    //   * 0x19C and 0x81 are EXIT_QUALIFICATION values captured in
    //     serial_vmlaunch_ept_testsrv_2026-09-07.txt and serial_vmlaunch_ept_PROBE_testsrv_2026-09-07.txt.

    /// The exact IA32_VMX_EPT_VPID_CAP the test server's Haswell Xeon returned, 2026-09-08.
    const Testsrv_EPT_VPID_CAP: u64 = 0x0000_0f01_0633_4141;

    #[test]
    fn execute_only_perms_encode_execute_without_read() {
        let p = Perms::x();
        assert!(p.execute && !p.read && !p.write);
        assert!(p.is_execute_only());
        // The whole point: bit 0 (read) is CLEAR while bit 2 (execute) is SET.
        assert_eq!(ept_perm_bits(p), EPT_EXECUTE);
        assert_eq!(ept_perm_bits(p) & EPT_READ, 0, "an execute-only entry must not grant read");
        let e = ept_leaf_entry(0x0004_2000, p, EPT_MT_WB).expect("X-only is a valid EPT leaf");
        assert_eq!(e & 0x7, EPT_EXECUTE);
        assert_eq!(ept_entry_perms(e), p);
        // ...and it is NOT confused with rx(), which differs by exactly the bit that matters.
        assert_ne!(e & 0x7, ept_perm_bits(Perms::rx()));
        assert!(!Perms::rx().is_execute_only());
        assert!(!Perms::rw().is_execute_only());
        assert!(!Perms::ro().is_execute_only());
    }

    #[test]
    fn execute_only_mapping_denies_a_read_and_permits_a_fetch() {
        // The logic model must agree with what the hardware will do, or the two layers diverge
        // silently and only a boot on real silicon would ever show it.
        let mut ept = Ept::new(Vec::new());
        ept.map(Range::new(0x10_0000, 0x1000), Range::new(0x10_0000, 0x1000), Perms::x()).unwrap();
        assert_eq!(ept.access(0x10_0000, Access::Execute), Ok(0x10_0000));
        assert_eq!(ept.access(0x10_0000, Access::Read), Err(AccessFault::Protection));
        assert_eq!(ept.access(0x10_0000, Access::Write), Err(AccessFault::Protection));
        // Positive control on the SAME assertion: rx() differs only in the read bit, and a read of
        // it must SUCCEED. Without this, a model that denied every access would pass the line above.
        let mut rxept = Ept::new(Vec::new());
        rxept.map(Range::new(0x10_0000, 0x1000), Range::new(0x10_0000, 0x1000), Perms::rx()).unwrap();
        assert_eq!(rxept.access(0x10_0000, Access::Read), Ok(0x10_0000));
    }

    #[test]
    fn the_testsrv_silicon_reports_execute_only_ept_support() {
        assert!(
            ept_execute_only_supported(Testsrv_EPT_VPID_CAP),
            "measured 2026-09-08: the test server's E3-1220 v3 sets IA32_VMX_EPT_VPID_CAP bit 0"
        );
        assert!(ept_walk_length_4_supported(Testsrv_EPT_VPID_CAP));
        // A CPU WITHOUT the feature is the same value with bit 0 cleared — the decoder must say no,
        // or it is reading the wrong bit and would report support on every processor ever made.
        assert!(!ept_execute_only_supported(Testsrv_EPT_VPID_CAP & !1));
        assert!(!ept_execute_only_supported(0));
        assert!(!ept_walk_length_4_supported(Testsrv_EPT_VPID_CAP & !(1 << 6)));
    }

    #[test]
    fn the_gate_refuses_execute_only_on_a_cpu_that_cannot_do_it() {
        let no_xo = Testsrv_EPT_VPID_CAP & !1;
        assert_eq!(
            ept_leaf_entry_gated(0x0004_2000, Perms::x(), EPT_MT_WB, no_xo),
            Err(EptGateError::ExecuteOnlyUnsupported),
            "emitting this entry would be an EPT MISCONFIGURATION (exit reason 49), not a denial"
        );
        // On the real test server value the same call succeeds — so the refusal is about the CAPABILITY,
        // not about execute-only being rejected outright.
        assert_eq!(
            ept_leaf_entry_gated(0x0004_2000, Perms::x(), EPT_MT_WB, Testsrv_EPT_VPID_CAP),
            Ok(ept_leaf_entry(0x0004_2000, Perms::x(), EPT_MT_WB).unwrap())
        );
        // Non-execute-only mappings are untouched by the gate on BOTH CPUs.
        for cap in [no_xo, Testsrv_EPT_VPID_CAP] {
            assert!(ept_leaf_entry_gated(0x0004_2000, Perms::rx(), EPT_MT_WB, cap).is_ok());
            assert!(ept_leaf_entry_gated(0x0004_2000, Perms::rw(), EPT_MT_WB, cap).is_ok());
            // ...and a real encoding error still comes through, wrapped rather than swallowed.
            assert_eq!(
                ept_leaf_entry_gated(0x0004_2001, Perms::rx(), EPT_MT_WB, cap),
                Err(EptGateError::Encode(EptEncodeError::Misaligned))
            );
        }
    }

    #[test]
    fn the_captured_ept_violation_qualifications_decode_to_what_the_run_mapped() {
        // 0x19C — serial_vmlaunch_ept_testsrv_2026-09-07.txt, the run whose code page was Perms::rw().
        // The CPU reported: instruction fetch, against a page that was readable+writable but NOT
        // executable, on the final translation. That is exactly the map that run installed, which
        // is what makes this decoder checkable against reality instead of against itself.
        let f = ept_violation_facts(0x19C);
        assert_eq!(f.attempted, Perms { read: false, write: false, execute: true });
        assert_eq!(f.permitted, Perms::rw());
        assert!(f.linear_valid && f.final_translation);
        assert!(!ept_violation_is_execute_only_read_denial(0x19C), "a FETCH denial is not a READ denial");

        // 0x81 — the PROBE run, where the guest's own page-table frames were unmapped. Bit 8 CLEAR:
        // the fault happened inside the guest page walk, on a firmware page-table frame. The
        // execute-only predicate must reject it, or the probe would have been banked as a pass.
        let p = ept_violation_facts(0x81);
        assert_eq!(p.attempted, Perms { read: true, write: false, execute: false });
        assert!(p.linear_valid);
        assert!(!p.final_translation, "0x81 has bit 8 clear - a paging-structure access");
        assert!(!ept_violation_is_execute_only_read_denial(0x81));
    }

    #[test]
    fn the_execute_only_read_denial_signature_convicts_only_the_real_thing() {
        // What an execute-only page refusing a data read MUST look like: attempted read (bit 0),
        // permitted execute only (bit 5 set, bits 3-4 clear), linear valid (bit 7), final
        // translation (bit 8).
        let real = EPTQ_ACCESS_READ | EPTQ_PERM_EXECUTE | EPTQ_LINEAR_VALID | EPTQ_FINAL_TRANSLATION;
        assert_eq!(real, 0x1A1);
        assert!(ept_violation_is_execute_only_read_denial(real));

        // Now break it one bit at a time. Each of these is a DIFFERENT event that a looser check
        // ("reason 48 happened") would have accepted, and every one must be refused.
        assert!(!ept_violation_is_execute_only_read_denial(real & !EPTQ_FINAL_TRANSLATION),
            "a fault during the guest page walk is not our page being read");
        assert!(!ept_violation_is_execute_only_read_denial(real | EPTQ_PERM_READ),
            "if the entry PERMITTED read, this violation was about something else");
        assert!(!ept_violation_is_execute_only_read_denial(real | EPTQ_PERM_WRITE),
            "an rw/rwx page is not execute-only");
        assert!(!ept_violation_is_execute_only_read_denial(real & !EPTQ_PERM_EXECUTE),
            "an entry with no permissions at all is UNMAPPED, not execute-only");
        assert!(!ept_violation_is_execute_only_read_denial(real & !EPTQ_ACCESS_READ),
            "no access bit set is not a read denial");
        assert!(!ept_violation_is_execute_only_read_denial(real | EPTQ_ACCESS_FETCH),
            "a fetch is not the access XOM is supposed to deny");
        assert!(!ept_violation_is_execute_only_read_denial(real | EPTQ_ACCESS_WRITE),
            "a write to an X-only page also faults, but it is not the read denial being measured");
    }
}

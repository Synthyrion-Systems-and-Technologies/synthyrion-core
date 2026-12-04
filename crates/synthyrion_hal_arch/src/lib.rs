// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — **hal/arch**: x86-64 architecture descriptor ENCODING (`synthyrion_hal_arch`).
//!
//! # Read the name first
//!
//! This is a **HAL component**, and it is the one `synthyrion_hal` calls. It was called `synthyrion_arch` until
//! 2026-08-18. That name was wrong twice over: it says "architecture" where it means "x86-64 CPU
//! descriptor layout", and it COLLIDED with the architecture-CONFORMANCE crate the validator plan
//! names at rows V-112..V-120. The collision was not cosmetic — `cargo check -p synthyrion_arch` returned
//! GREEN by checking *this* crate, so an entire capability (5, assure architecture) reported a
//! successful build while holding no code at all. A measurement that cannot fail. The package was
//! renamed rather than merely re-documented, because a documented distinction can be misread and a
//! package name cannot: `cargo check -p synthyrion_arch` now compiles the conformance crate or nothing.
//!
//! Nothing here was deleted. The crate moved from `crates/synthyrion_arch` to `crates/synthyrion_hal_arch` with
//! its full history; `synthyrion_arch` is now `crates/synthyrion_arch`, a different crate with a different job.
//!
//! This crate computes the *bit-patterns* the CPU's descriptor tables are made of: the 8-byte GDT
//! segment descriptor, the 16-byte long-mode IDT gate descriptor, and the 64-bit TSS layout. It is
//! pure arithmetic + struct layout — no I/O, no privileged instructions. The actual `lgdt`/`lidt`
//! table loads and the context-switch/`iretq` assembly are `unsafe` and live in `synthyrion_hal`, NOT here.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

// ── GDT: 8-byte segment descriptors ────────────────────────────────────────────────────────────

/// Pack an 8-byte GDT segment descriptor from its parts.
///
/// Layout (bit ranges within the u64):
/// - `bits[0:15]`   = limit low 16
/// - `bits[16:39]`  = base low 24
/// - `bits[40:47]`  = access byte
/// - `bits[48:51]`  = limit high 4
/// - `bits[52:55]`  = flags low 4 (granularity/size/long-mode)
/// - `bits[56:63]`  = base high 8
pub fn segment_descriptor(base: u32, limit: u32, access: u8, flags: u8) -> u64 {
    (limit as u64 & 0xFFFF)
        | (((base as u64) & 0xFF_FFFF) << 16)
        | ((access as u64) << 40)
        | ((((limit >> 16) as u64) & 0xF) << 48)
        | (((flags as u64) & 0xF) << 52)
        | ((((base >> 24) as u64) & 0xFF) << 56)
}

/// The null descriptor — mandatory GDT slot 0.
pub const NULL_DESC: u64 = 0;

/// Ring-0 64-bit code segment. access 0x9A (present, ring0, code, exec/read), flags 0xA (G | L).
pub const KERNEL_CODE: u64 = 0x00AF_9A00_0000_FFFF;

/// Ring-0 data segment. access 0x92 (present, ring0, data, read/write), flags 0xC (G | DB).
pub const KERNEL_DATA: u64 = 0x00CF_9200_0000_FFFF;

/// Ring-3 64-bit code segment. access 0xFA (present, ring3, code, exec/read), flags 0xA (G | L).
pub const USER_CODE: u64 = 0x00AF_FA00_0000_FFFF;

/// Ring-3 data segment. access 0xF2 (present, ring3, data, read/write), flags 0xC (G | DB).
pub const USER_DATA: u64 = 0x00CF_F200_0000_FFFF;

/// Access byte for an available 64-bit TSS system descriptor: present, DPL 0, S=0 (system), type=0b1001
/// (SDM Vol.3 §7.2.3). `ltr` requires the *available* type (busy is set by the CPU itself on load).
pub const TSS_AVAILABLE: u8 = 0x89;

/// Pack a 16-byte long-mode system descriptor (a TSS or LDT descriptor — SDM Vol.3 §7.2.3): the low
/// qword has the same shape as [`segment_descriptor`] (with `S=0` baked into `access`'s type field),
/// the high qword carries base bits 63:32 in its low 32 bits (bits 32:63 of the descriptor are
/// reserved, always 0). Returns `(low, high)` — the two consecutive GDT slots the descriptor occupies.
pub fn tss_descriptor(base: u64, limit: u32, access: u8, flags: u8) -> (u64, u64) {
    let low = segment_descriptor(base as u32, limit, access, flags);
    let high = (base >> 32) & 0xFFFF_FFFF;
    (low, high)
}

// ── Segment selectors + a minimal GDT laid out for `syscall`/`sysret` ─────────────────────────────
// The order below is REQUIRED by sysret: it derives the user CS/SS from a base value by +16/+8, so user
// data must sit at 0x18 and user code at 0x20 (right after the kernel segments).
/// Kernel code selector: GDT index 1, RPL 0.
pub const SEL_KERNEL_CODE: u16 = 0x08;
/// Kernel data selector: GDT index 2, RPL 0.
pub const SEL_KERNEL_DATA: u16 = 0x10;
/// User data selector: GDT index 3, RPL 3.
pub const SEL_USER_DATA: u16 = 0x18 | 3;
/// User code selector: GDT index 4, RPL 3.
pub const SEL_USER_CODE: u16 = 0x20 | 3;
/// TSS selector: GDT indices 5+6 (a long-mode TSS descriptor is 16 bytes — two slots). Placed after
/// the fixed sysret-derived quartet above so it never disturbs their offsets.
pub const SEL_TSS: u16 = 0x28;

/// A minimal long-mode GDT: null, kernel code, kernel data, user data, user code, TSS (16 bytes) — in
/// the exact order `syscall`/`sysret` require, plus one system descriptor for `ltr`. The `lgdt`/`ltr`
/// loads and segment reloads are `unsafe` and live in `synthyrion_hal`. Natural 8-byte alignment (every slot
/// is 8 bytes, the TSS descriptor spans two); `lgdt` imposes no stricter requirement.
#[repr(C)]
pub struct Gdt {
    entries: [u64; 7],
}

impl Gdt {
    /// Byte length of the table (for the `lgdt` limit = BYTES - 1).
    pub const BYTES: u16 = 7 * 8;

    /// The canonical GDT: null + kernel code/data (ring 0) + user data/code (ring 3) + a zeroed TSS
    /// descriptor slot ([`Gdt::set_tss`] fills it in once the TSS's runtime address is known).
    pub const fn new() -> Self {
        Self { entries: [NULL_DESC, KERNEL_CODE, KERNEL_DATA, USER_DATA, USER_CODE, 0, 0] }
    }

    /// The table's base virtual address, to hand to `lgdt`. Taking the address of a field is safe.
    pub fn base(&self) -> u64 {
        self.entries.as_ptr() as u64
    }

    /// Read a raw descriptor (for tests/inspection). TOTAL (KERNEL-MATH-5, 2026-10-14): an index past the seven slots reads as the NULL
    /// descriptor -- what a selector beyond the table limit loads on the CPU is a fault, and the null descriptor is the architecture's
    /// "no descriptor" value -- instead of panicking. Every index below 7 is unchanged (`entry_is_total_and_unchanged_in_range`).
    pub fn entry(&self, index: usize) -> u64 {
        self.entries.get(index).copied().unwrap_or(NULL_DESC)
    }

    /// Install the TSS descriptor (indices 5/6, selector [`SEL_TSS`]) pointing at a live [`Tss`] at
    /// `tss_base` (its virtual == physical address under identity-mapped UEFI boot). Must be called
    /// before `lgdt`/`ltr` reference this table.
    pub fn set_tss(&mut self, tss_base: u64) {
        let (lo, hi) = tss_descriptor(tss_base, TSS_LIMIT, TSS_AVAILABLE, 0);
        self.entries[5] = lo;
        self.entries[6] = hi;
    }
}

impl Default for Gdt {
    fn default() -> Self {
        Self::new()
    }
}

/// The TSS descriptor's limit: its size minus one. A constant, so the subtraction is evaluated (and could only
/// fail) at COMPILE time -- `set_tss` used to compute it at run time from `size_of`, a call the first-party model
/// checker cannot see into, which left an underflow check it could not discharge (KERNEL-MATH-4, 2026-10-10).
const TSS_LIMIT: u32 = (core::mem::size_of::<Tss>() - 1) as u32;

/// The `STAR` MSR value for this GDT: `syscall` loads kernel CS/SS from `bits[47:32]` (CS = base, SS = base+8),
/// and `sysret` derives the user CS/SS from `bits[63:48]` (CS = base+16, SS = base+8, RPL forced to 3). With the
/// GDT above, the sysret base is [`SEL_KERNEL_DATA`] (0x10) so +16 → user code (0x20) and +8 → user data (0x18).
pub const fn syscall_star() -> u64 {
    ((SEL_KERNEL_DATA as u64) << 48) | ((SEL_KERNEL_CODE as u64) << 32)
}

// ── IDT: 16-byte long-mode gate descriptors ────────────────────────────────────────────────────

/// Type/attr byte for a 64-bit interrupt gate: present, ring 0, type 0xE. IF is cleared on entry.
pub const GATE_INTERRUPT: u8 = 0x8E;

/// Type/attr byte for a 64-bit trap gate: present, ring 0, type 0xF. IF is left unchanged on entry.
pub const GATE_TRAP: u8 = 0x8F;

/// Build a 16-byte x86-64 IDT gate descriptor.
///
/// Byte layout:
/// - bytes[0..2]   = handler offset bits 0:15   (little-endian)
/// - bytes[2..4]   = segment selector           (little-endian)
/// - `byte[4]`       = IST index (low 3 bits used)
/// - `byte[5]`       = type_attr (e.g. [`GATE_INTERRUPT`] / [`GATE_TRAP`])
/// - bytes[6..8]   = handler offset bits 16:31  (little-endian)
/// - bytes[8..12]  = handler offset bits 32:63  (little-endian)
/// - bytes[12..16] = reserved (zero)
pub fn interrupt_gate(handler: u64, selector: u16, ist: u8, type_attr: u8) -> [u8; 16] {
    let off0 = (handler & 0xFFFF) as u16;
    let off1 = ((handler >> 16) & 0xFFFF) as u16;
    let off2 = ((handler >> 32) & 0xFFFF_FFFF) as u32;
    // KERNEL-MATH-5 (2026-10-14): the sixteen bytes laid out by constant indices into fixed arrays (the bytes the `copy_from_slice` range
    // writes produced, `g[12..16]` zero) -- no range slice or length check to fail. Pinned by `interrupt_gate_layout_is_the_documented_bytes`.
    let (o0, s, o1, o2) = (off0.to_le_bytes(), selector.to_le_bytes(), off1.to_le_bytes(), off2.to_le_bytes());
    [o0[0], o0[1], s[0], s[1], ist & 0x7, type_attr, o1[0], o1[1], o2[0], o2[1], o2[2], o2[3], 0, 0, 0, 0]
}

/// A structured view of an IDT gate descriptor, for callers that prefer named fields over raw bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GateDescriptor {
    pub handler: u64,
    pub selector: u16,
    pub ist: u8,
    pub type_attr: u8,
}

impl GateDescriptor {
    /// A new interrupt gate (`GATE_INTERRUPT`) for `handler` under `selector`, no IST.
    pub fn interrupt(handler: u64, selector: u16) -> Self {
        GateDescriptor { handler, selector, ist: 0, type_attr: GATE_INTERRUPT }
    }

    /// A new trap gate (`GATE_TRAP`) for `handler` under `selector`, no IST.
    pub fn trap(handler: u64, selector: u16) -> Self {
        GateDescriptor { handler, selector, ist: 0, type_attr: GATE_TRAP }
    }

    /// Encode to the 16-byte descriptor the CPU reads.
    pub fn to_bytes(&self) -> [u8; 16] {
        interrupt_gate(self.handler, self.selector, self.ist, self.type_attr)
    }
}

// ── CPU-EXCEPTION ENTRY STUBS: ONE LAYOUT FOR BOTH BOOT PATHS (K16, the ISR-stub redesign, 2026-10-10) ─────────
//
// The firmware kernel had 32 per-vector stubs plus a hand-ordered 32-entry address table (`EX_STUBS`) that, in its own
// words, "could be written out of order ... There is no automatic check for it". The UEFI path had no per-vector stub
// at all: every exception vector shared one `hlt` stub, so a fault there could never say WHICH fault. Both now
// instantiate ONE stub definition (`synthyrion_hal::synthyrion_exception_stubs!`) laid out at a FIXED STRIDE: the stub for
// vector `v` sits at `base + v * EX_STUB_STRIDE`, so a gate's address is COMPUTED from the vector, and there is no
// table left to misorder. What a correct stub's first bytes are is stated here, as data, so the boot-time check
// (`synthyrion_hal::verify_exception_stubs`) and the host tests below judge the assembled bytes against the same facts.

/// CPU exception vectors 0..=31 (Intel SDM Vol. 3A Table 6-1; AMD APM Vol. 2 Table 8-1).
pub const EXCEPTION_VECTORS: usize = 32;

/// Bytes between consecutive exception stubs. A stub is at most 9 bytes (`push 0`, `push v`, `jmp rel32`); 16 keeps
/// each one on its own 16-byte boundary so `.balign 16` places it, and the address is `base + 16 * v`.
pub const EX_STUB_STRIDE: usize = 16;

/// Whether the CPU pushes an error code for exception vector `v`: #DF 8, #TS 10, #NP 11, #SS 12, #GP 13, #PF 14,
/// #AC 17, #CP 21 (Intel SDM Vol. 3A Table 6-1), #VC 29 and #SX 30 (AMD APM Vol. 2 Table 8-1). Every other vector
/// pushes none, and its stub pushes a 0 in its place so every stub hands its common tail the SAME frame.
pub const fn pushes_error_code(v: u8) -> bool {
    matches!(v, 8 | 10 | 11 | 12 | 13 | 14 | 17 | 21 | 29 | 30)
}

/// Byte offset of vector `v`'s stub from the stub block's base; `None` for a vector that is not a CPU exception.
pub const fn exception_stub_offset(v: u8) -> Option<usize> {
    if (v as usize) < EXCEPTION_VECTORS {
        Some(v as usize * EX_STUB_STRIDE)
    } else {
        None
    }
}

/// The bytes a correct stub for vector `v` begins with, and how many of them are fixed: `6A 00` (`push 0`) when the
/// CPU pushes no error code, then `6A v` (`push v`). The byte after them must be a `jmp` (`E9` rel32 or `EB` rel8:
/// the assembler chooses by distance, both reach the common tail).
pub const fn exception_stub_prefix(v: u8) -> ([u8; 4], usize) {
    if pushes_error_code(v) {
        ([0x6A, v, 0, 0], 2)
    } else {
        ([0x6A, 0x00, 0x6A, v], 4)
    }
}

/// Judge an assembled stub block: `code` is the `EXCEPTION_VECTORS * EX_STUB_STRIDE` bytes starting at its base.
/// `Err(v)` names the FIRST vector whose stub is not exactly "the right pushes, then a jmp" -- a stub that pushes
/// another vector's number, an error-code mismatch, or a block whose stride is not the one gates are computed with.
pub fn check_exception_stubs(code: &[u8]) -> Result<(), u8> {
    for v in 0..EXCEPTION_VECTORS as u8 {
        let off = v as usize * EX_STUB_STRIDE;
        let (want, n) = exception_stub_prefix(v);
        // KERNEL-MATH-5 (2026-10-14): byte by byte through `get`, where a range slice and two `[..n]` / `[n]` indexes stood. A block too short for
        // the stub, a wrong push byte and a wrong jump opcode are the same `Err(v)` as before (`check_exception_stubs_equals_the_slice_form`).
        for i in 0..n {
            if code.get(off.saturating_add(i)) != want.get(i) {
                return Err(v);
            }
        }
        match code.get(off.saturating_add(n)) {
            Some(&0xE9) | Some(&0xEB) => {}
            _ => return Err(v),
        }
    }
    Ok(())
}

// ── IDT: the 256-gate Interrupt Descriptor Table ───────────────────────────────────────────────

/// Number of gate slots in the IDT. The x86-64 architecture fixes this at 256 (vectors 0..=255).
pub const IDT_ENTRIES: usize = 256;

/// Total byte size of the IDT: 256 gates × 16 bytes = 4096. This is the `limit`-carrying size the
/// `lidt` descriptor reports (as `IDT_BYTES - 1`), exposed here as the raw table length.
pub const IDT_BYTES: u16 = (IDT_ENTRIES * 16) as u16;

/// The raw 256-gate Interrupt Descriptor Table. Each entry is one encoded 16-byte long-mode gate
/// (see [`interrupt_gate`]). The table is 16-byte aligned per the SDM's recommendation. This type
/// only *builds* the table in memory; the privileged `lidt` load lives in `synthyrion_hal`.
#[repr(C, align(16))]
pub struct Idt {
    entries: [[u8; 16]; IDT_ENTRIES],
}

impl Idt {
    /// A fresh IDT with every gate zeroed. A zero gate has its present bit clear, so any vector that
    /// fires before a handler is installed will fault rather than jump to address 0.
    pub const fn new() -> Self {
        Idt { entries: [[0u8; 16]; IDT_ENTRIES] }
    }

    /// Install `handler` at `vector`, encoding the 16-byte gate with the given `selector` and
    /// `type_attr` (e.g. [`GATE_INTERRUPT`] / [`GATE_TRAP`]). No IST is used.
    pub fn set_handler(&mut self, vector: u8, handler: u64, selector: u16, type_attr: u8) {
        self.entries[vector as usize] = interrupt_gate(handler, selector, 0, type_attr);
    }

    /// Convenience: install `handler` at `vector` as a 64-bit interrupt gate ([`GATE_INTERRUPT`]).
    pub fn set_interrupt(&mut self, vector: u8, handler: u64, selector: u16) {
        self.set_handler(vector, handler, selector, GATE_INTERRUPT);
    }

    /// The base address of the table, as the `u64` `lidt` expects. Taking the address of the
    /// `entries` array is safe — it is never dereferenced here.
    pub fn base(&self) -> u64 {
        self.entries.as_ptr() as u64
    }

    /// A flat view of the whole table as its raw `IDT_BYTES` bytes, for inspection/testing.
    pub fn as_bytes(&self) -> &[u8] {
        self.entries.as_flattened()
    }

    /// A view of the whole table as `IDT_ENTRIES` discrete 16-byte gates, for inspection/testing.
    pub fn as_gates(&self) -> &[[u8; 16]] {
        &self.entries
    }
}

impl Default for Idt {
    fn default() -> Self {
        Idt::new()
    }
}

// ── TSS: the 64-bit Task State Segment ─────────────────────────────────────────────────────────

/// The 64-bit Task State Segment. In long mode the TSS no longer holds a full register context;
/// it carries the privilege-level stacks (`rsp0..rsp2`), the Interrupt Stack Table (`ist1..ist7`),
/// and the I/O permission-bitmap base. `size_of::<Tss>() == 104` (0x68).
#[repr(C, packed)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tss {
    reserved0: u32,
    pub rsp0: u64,
    pub rsp1: u64,
    pub rsp2: u64,
    reserved1: u64,
    pub ist1: u64,
    pub ist2: u64,
    pub ist3: u64,
    pub ist4: u64,
    pub ist5: u64,
    pub ist6: u64,
    pub ist7: u64,
    reserved2: u64,
    reserved3: u16,
    pub iomap_base: u16,
}

impl Tss {
    /// A fully-zeroed TSS. `iomap_base` at 0 is the caller's to set (typically to `size_of::<Tss>()`
    /// to signal "no I/O bitmap").
    ///
    /// `const` for the same reason [`Gdt::new`] and [`Idt::new`] are: the only place a TSS can live is
    /// a `static`, because the CPU keeps a pointer to it for as long as the task register is loaded,
    /// and a `static` initialiser must be a constant expression. A non-const constructor made the one
    /// type that MUST be static the only one of the three that could not be.
    pub const fn new() -> Self {
        Tss {
            reserved0: 0,
            rsp0: 0,
            rsp1: 0,
            rsp2: 0,
            reserved1: 0,
            ist1: 0,
            ist2: 0,
            ist3: 0,
            ist4: 0,
            ist5: 0,
            ist6: 0,
            ist7: 0,
            reserved2: 0,
            reserved3: 0,
            iomap_base: 0,
        }
    }

    /// Set the ring-0 stack pointer used on a privilege-level transition into the kernel.
    pub fn set_rsp0(&mut self, rsp: u64) {
        self.rsp0 = rsp;
    }
}

impl Default for Tss {
    fn default() -> Self {
        Tss::new()
    }
}

// ── SMEP/SMAP: hardening the ring-3 boundary the demo_ring3 privilege drop proved is real ─────────
//
// Once user pages exist (U/S=1 in the page tables — see synthyrion_hal::demo_ring3), two CPU features close
// off the classic exploitation path of "trick the kernel into touching attacker-controlled user
// memory": SMEP (Supervisor Mode Execution Prevention) faults if ring-0 ever fetches an instruction
// from a U/S=1 page; SMAP (Supervisor Mode Access Prevention) faults if ring-0 ever reads/writes a
// U/S=1 page's data without first setting RFLAGS.AC (via `stac`/`clac`, which the kernel would bracket
// around its few legitimate copy-to/from-user paths). Detection is CPUID.7.0:EBX (leaf 7, subleaf 0);
// enable is CR4 bits 20 (SMEP) and 21 (SMAP). Kept here as pure bit arithmetic, unit-tested — the actual
// CPUID/CR4 execution is `synthyrion_hal`'s job, same split as the VMX assessment in `hypervisor`.

/// CPUID.(EAX=7,ECX=0):EBX bit 7 — SMEP is implemented.
pub const CPUID7_EBX_SMEP: u32 = 1 << 7;
/// CPUID.(EAX=7,ECX=0):EBX bit 20 — SMAP is implemented.
pub const CPUID7_EBX_SMAP: u32 = 1 << 20;
/// CR4 bit 20 — SMEP enable.
pub const CR4_SMEP: u64 = 1 << 20;
/// CR4 bit 21 — SMAP enable.
pub const CR4_SMAP: u64 = 1 << 21;

/// Whether the CPU implements SMEP / SMAP, decoded from the raw `CPUID.(EAX=7,ECX=0):EBX` value
/// (`synthyrion_hal::cpuid(7, 0).1`, handed in verbatim so this stays pure and testable).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SmepSmapSupport {
    pub smep: bool,
    pub smap: bool,
}

/// Decode SMEP/SMAP support from `CPUID.(EAX=7,ECX=0):EBX`.
pub const fn assess_smep_smap(cpuid7_ebx: u32) -> SmepSmapSupport {
    SmepSmapSupport {
        smep: cpuid7_ebx & CPUID7_EBX_SMEP != 0,
        smap: cpuid7_ebx & CPUID7_EBX_SMAP != 0,
    }
}

/// Compute the CR4 value to write in order to enable every CPU-supported feature in `support`,
/// starting from the CPU's current `cr4`. Never sets a bit the CPU didn't report — writing an
/// unimplemented CR4 bit is `#GP` (SDM Vol.3 §2.5), so an unsupported feature is simply left off
/// rather than attempted.
pub const fn cr4_enabling_smep_smap(cr4: u64, support: SmepSmapSupport) -> u64 {
    let mut v = cr4;
    if support.smep {
        v |= CR4_SMEP;
    }
    if support.smap {
        v |= CR4_SMAP;
    }
    v
}

/// True iff `cr4` has every bit `support` claims the CPU implements — the readback check that
/// confirms the write actually stuck (a hypervisor or firmware CR4 mask could otherwise silently
/// drop a bit, exactly the failure `resolve_controls`/`controls_satisfy` guard against for VMX).
pub const fn smep_smap_enabled(cr4: u64, support: SmepSmapSupport) -> bool {
    (!support.smep || cr4 & CR4_SMEP != 0) && (!support.smap || cr4 & CR4_SMAP != 0)
}

/// **The 8259A pair's initialization sequence (K16, 2026-10-08): ONE definition of the byte order.** The `(port, value)`
/// writes, in order, that remap IRQ 0..7 to vectors 0x20..0x27 and IRQ 8..15 to 0x28..0x2F (clear of the CPU exception
/// range 0..0x1F) and then set both interrupt masks. Facts from the Intel 8259A datasheet: ICW1 = 0x11 (edge, cascade,
/// ICW4 needed) to the command ports 0x20/0xA0; ICW2 = the vector base to the data ports 0x21/0xA1; ICW3 = 0x04 on the
/// master (a slave on IR2) and 0x02 on the slave (its cascade identity); ICW4 = 0x01 (8086 mode); then OCW1 = the masks.
/// Until this date the sequence was written out by hand four times (three in `synthyrion_hal`, one in `kernel_legacy`).
pub const fn pic_init_writes(master_mask: u8, slave_mask: u8) -> [(u16, u8); 10] {
    [
        (0x20, 0x11),
        (0xA0, 0x11),
        (0x21, 0x20),
        (0xA1, 0x28),
        (0x21, 0x04),
        (0xA1, 0x02),
        (0x21, 0x01),
        (0xA1, 0x01),
        (0x21, master_mask),
        (0xA1, slave_mask),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A block assembled exactly as `synthyrion_exception_stubs!` lays it out: push 0 (no error code), push v, jmp rel32,
    /// padded to the stride.
    fn reference_block() -> Vec<u8> {
        let mut b = vec![0xCCu8; EXCEPTION_VECTORS * EX_STUB_STRIDE];
        for v in 0..EXCEPTION_VECTORS as u8 {
            let o = v as usize * EX_STUB_STRIDE;
            let mut s = Vec::new();
            if !pushes_error_code(v) {
                s.extend_from_slice(&[0x6A, 0x00]);
            }
            s.extend_from_slice(&[0x6A, v, 0xE9, 1, 2, 3, 4]);
            b[o..o + s.len()].copy_from_slice(&s);
        }
        b
    }

    #[test]
    fn the_error_code_vectors_are_the_architectural_set() {
        let set: Vec<u8> = (0..32u8).filter(|&v| pushes_error_code(v)).collect();
        assert_eq!(set, vec![8, 10, 11, 12, 13, 14, 17, 21, 29, 30]);
        assert!(!pushes_error_code(32) && !pushes_error_code(255));
    }

    #[test]
    fn stub_addresses_are_computed_from_the_vector() {
        assert_eq!(exception_stub_offset(0), Some(0));
        assert_eq!(exception_stub_offset(13), Some(13 * 16));
        assert_eq!(exception_stub_offset(31), Some(31 * 16));
        assert_eq!(exception_stub_offset(32), None);
        assert!(9 <= EX_STUB_STRIDE, "the longest stub (push 0, push v, jmp rel32) is 9 bytes");
    }

    #[test]
    fn a_correct_block_passes_and_a_wrong_vector_is_named() {
        let good = reference_block();
        assert_eq!(check_exception_stubs(&good), Ok(()));
        // the stub at gate 13 pushes 14: the report would name the wrong fault
        let mut b = good.clone();
        b[13 * 16 + 1] = 14;
        assert_eq!(check_exception_stubs(&b), Err(13));
        // vector 6 (#UD, no error code) written as if the CPU pushed one: the frame would be off by one word
        let mut b = good.clone();
        b[6 * 16..6 * 16 + 9].copy_from_slice(&[0x6A, 6, 0xE9, 1, 2, 3, 4, 0xCC, 0xCC]);
        assert_eq!(check_exception_stubs(&b), Err(6));
        // a block laid out at stride 8 instead of 16: gates computed with 16 land in the wrong stub
        let mut b = vec![0xCCu8; 512];
        for v in 0..32u8 {
            let s: &[u8] = if pushes_error_code(v) { &[0x6A, v, 0xEB, 0] } else { &[0x6A, 0, 0x6A, v, 0xEB, 0] };
            let o = v as usize * 8;
            if o + s.len() <= 512 {
                b[o..o + s.len()].copy_from_slice(s);
            }
        }
        assert!(check_exception_stubs(&b).is_err());
        // too short
        assert_eq!(check_exception_stubs(&good[..100]), Err(6));
    }

    #[test]
    fn pic_init_writes_follow_the_8259a_sequence() {
        let w = pic_init_writes(0xFE, 0xFF);
        // ICW1 to both command ports first, both masks last.
        assert_eq!(&w[..2], &[(0x20, 0x11), (0xA0, 0x11)]);
        assert_eq!(&w[8..], &[(0x21, 0xFE), (0xA1, 0xFF)]);
        // Each data port sees ICW2, ICW3, ICW4, OCW1 in that order.
        let master: [u8; 4] = [w[2].1, w[4].1, w[6].1, w[8].1];
        let slave: [u8; 4] = [w[3].1, w[5].1, w[7].1, w[9].1];
        assert_eq!(master, [0x20, 0x04, 0x01, 0xFE]);
        assert_eq!(slave, [0x28, 0x02, 0x01, 0xFF]);
        assert!(w[2..].iter().all(|&(p, _)| p == 0x21 || p == 0xA1), "after ICW1 only the data ports are written");
        // The vector bases clear the 32 CPU exception vectors and do not overlap each other.
        assert!(w[2].1 >= 0x20 && w[3].1 == w[2].1 + 8);
    }

    #[test]
    fn segment_descriptor_kernel_code() {
        assert_eq!(segment_descriptor(0, 0xFFFFF, 0x9A, 0xA), 0x00AF_9A00_0000_FFFF);
    }

    #[test]
    fn segment_descriptor_kernel_data() {
        assert_eq!(segment_descriptor(0, 0xFFFFF, 0x92, 0xC), 0x00CF_9200_0000_FFFF);
    }

    #[test]
    fn standard_descriptor_consts_match() {
        assert_eq!(NULL_DESC, 0);
        assert_eq!(KERNEL_CODE, 0x00AF_9A00_0000_FFFF);
        assert_eq!(KERNEL_DATA, 0x00CF_9200_0000_FFFF);
        assert_eq!(USER_CODE, 0x00AF_FA00_0000_FFFF);
        assert_eq!(USER_DATA, 0x00CF_F200_0000_FFFF);
    }

    #[test]
    fn consts_equal_the_encoder() {
        // The encoder and the literal consts must agree.
        assert_eq!(segment_descriptor(0, 0xFFFFF, 0x9A, 0xA), KERNEL_CODE);
        assert_eq!(segment_descriptor(0, 0xFFFFF, 0x92, 0xC), KERNEL_DATA);
        assert_eq!(segment_descriptor(0, 0xFFFFF, 0xFA, 0xA), USER_CODE);
        assert_eq!(segment_descriptor(0, 0xFFFFF, 0xF2, 0xC), USER_DATA);
    }

    #[test]
    fn segment_descriptor_packs_base_and_limit() {
        // base spread across bits[16:39] and bits[56:63]; limit-high in bits[48:51].
        let d = segment_descriptor(0x1234_5678, 0xABCDE, 0x00, 0x0);
        assert_eq!(d & 0xFFFF, 0xBCDE); // limit low16
        assert_eq!((d >> 16) & 0xFF_FFFF, 0x34_5678); // base low24
        assert_eq!((d >> 48) & 0xF, 0xA); // limit high4
        assert_eq!((d >> 56) & 0xFF, 0x12); // base high8
    }

    #[test]
    fn interrupt_gate_byte_layout() {
        let g = interrupt_gate(0x1122_3344_5566_7788, 0x08, 0, GATE_INTERRUPT);
        assert_eq!(&g[0..2], &[0x88, 0x77]); // offset 0:15 LE
        assert_eq!(&g[2..4], &[0x08, 0x00]); // selector LE
        assert_eq!(g[4], 0x00); // ist
        assert_eq!(g[5], 0x8E); // type_attr
        assert_eq!(&g[6..8], &[0x66, 0x55]); // offset 16:31 LE
        assert_eq!(&g[8..12], &[0x44, 0x33, 0x22, 0x11]); // offset 32:63 LE
        assert_eq!(&g[12..16], &[0, 0, 0, 0]); // reserved
    }

    #[test]
    fn interrupt_gate_masks_ist_and_carries_trap_type() {
        // Only the low 3 bits of ist are used.
        let g = interrupt_gate(0, 0x08, 0xFF, GATE_TRAP);
        assert_eq!(g[4], 0x07);
        assert_eq!(g[5], 0x8F);
    }

    #[test]
    fn gate_descriptor_struct_encodes_same_as_fn() {
        let gd = GateDescriptor::interrupt(0x1122_3344_5566_7788, 0x08);
        assert_eq!(gd.to_bytes(), interrupt_gate(0x1122_3344_5566_7788, 0x08, 0, GATE_INTERRUPT));
        let td = GateDescriptor::trap(0xDEAD_BEEF, 0x08);
        assert_eq!(td.to_bytes()[5], GATE_TRAP);
    }

    #[test]
    fn idt_bytes_and_size_are_4096() {
        assert_eq!(IDT_BYTES, 4096);
        assert_eq!(core::mem::size_of::<Idt>(), 4096);
    }

    #[test]
    fn idt_new_is_all_zero() {
        let idt = Idt::new();
        // Spot-check a couple of gates are entirely zero (not-present).
        assert_eq!(idt.entries[0], [0u8; 16]);
        assert_eq!(idt.entries[255], [0u8; 16]);
        assert_eq!(idt.entries[0x80], [0u8; 16]);
        // And the flat byte view is all zero.
        assert!(idt.as_bytes().iter().all(|&b| b == 0));
        assert_eq!(idt.as_bytes().len(), 4096);
    }

    #[test]
    fn idt_set_interrupt_encodes_gate_and_leaves_others_zero() {
        let mut idt = Idt::new();
        idt.set_interrupt(0x20, 0x1122_3344_5566_7788, 0x08);
        // The written gate matches the standalone encoder.
        assert_eq!(
            idt.entries[0x20],
            interrupt_gate(0x1122_3344_5566_7788, 0x08, 0, GATE_INTERRUPT)
        );
        // Explicit byte spot-checks from the spec.
        assert_eq!(&idt.entries[0x20][0..2], &[0x88, 0x77]);
        assert_eq!(idt.entries[0x20][5], 0x8E);
        assert_eq!(&idt.entries[0x20][8..12], &[0x44, 0x33, 0x22, 0x11]);
        // A different vector stays zero.
        assert_eq!(idt.entries[0x21], [0u8; 16]);
        assert_eq!(idt.entries[0x1F], [0u8; 16]);
    }

    #[test]
    fn idt_set_handler_honors_trap_type() {
        let mut idt = Idt::new();
        idt.set_handler(0x0E, 0xDEAD_BEEF, 0x08, GATE_TRAP);
        assert_eq!(idt.entries[0x0E][5], GATE_TRAP);
        assert_eq!(idt.entries[0x0E], interrupt_gate(0xDEAD_BEEF, 0x08, 0, GATE_TRAP));
    }

    #[test]
    fn idt_base_is_nonzero_and_16_aligned() {
        let idt = Idt::new();
        assert_ne!(idt.base(), 0);
        assert_eq!(idt.base() % 16, 0);
    }

    #[test]
    fn tss_new_is_all_zero_and_set_rsp0_works() {
        let mut t = Tss::new();
        assert_eq!(t, Tss::new());
        // Every field zero.
        let z = Tss {
            reserved0: 0, rsp0: 0, rsp1: 0, rsp2: 0, reserved1: 0,
            ist1: 0, ist2: 0, ist3: 0, ist4: 0, ist5: 0, ist6: 0, ist7: 0,
            reserved2: 0, reserved3: 0, iomap_base: 0,
        };
        assert_eq!(t, z);
        t.set_rsp0(0xFFFF_8000_0010_0000);
        assert_eq!({ t.rsp0 }, 0xFFFF_8000_0010_0000);
    }

    #[test]
    fn gdt_layout_and_star_are_syscall_correct() {
        let g = Gdt::new();
        assert_eq!(g.entry(0), NULL_DESC);
        assert_eq!(g.entry(1), KERNEL_CODE);
        assert_eq!(g.entry(2), KERNEL_DATA);
        assert_eq!(g.entry(3), USER_DATA);
        assert_eq!(g.entry(4), USER_CODE);
        // selectors point at the right slots, user selectors carry RPL 3
        assert_eq!(SEL_KERNEL_CODE >> 3, 1);
        assert_eq!(SEL_KERNEL_DATA >> 3, 2);
        assert_eq!(SEL_USER_DATA & 3, 3);
        assert_eq!(SEL_USER_CODE & 3, 3);
        assert_eq!(SEL_USER_DATA & !3, 0x18);
        assert_eq!(SEL_USER_CODE & !3, 0x20);
        // STAR: syscall CS = kernel code; sysret base derives the user segments by +16 (CS) / +8 (SS)
        let star = syscall_star();
        assert_eq!((star >> 32) & 0xFFFF, SEL_KERNEL_CODE as u64);
        let sysret_base = (star >> 48) & 0xFFFF;
        assert_eq!(sysret_base + 16, (SEL_USER_CODE & !3) as u64);
        assert_eq!(sysret_base + 8, (SEL_USER_DATA & !3) as u64);
        assert_eq!(Gdt::BYTES, 56);
        assert_eq!(core::mem::size_of::<Gdt>(), 56);
        assert_eq!(SEL_TSS, 0x28);
        // TSS slots start zeroed until set_tss() installs a real descriptor.
        assert_eq!(g.entry(5), 0);
        assert_eq!(g.entry(6), 0);
    }

    #[test]
    fn tss_size_is_104() {
        assert_eq!(core::mem::size_of::<Tss>(), 104);
    }

    #[test]
    fn tss_descriptor_round_trips_base_limit_and_type() {
        let base: u64 = 0xFFFF_8123_4567_8900;
        let limit = (core::mem::size_of::<Tss>() - 1) as u32;
        let (lo, hi) = tss_descriptor(base, limit, TSS_AVAILABLE, 0);
        // decode exactly like a real CPU walking the descriptor would.
        let limit_lo = lo & 0xFFFF;
        let base_lo24 = (lo >> 16) & 0xFF_FFFF;
        let access = ((lo >> 40) & 0xFF) as u8;
        let limit_hi = (lo >> 48) & 0xF;
        let base_hi8 = (lo >> 56) & 0xFF;
        let base_hi32 = hi & 0xFFFF_FFFF;
        let decoded_base = base_lo24 | (base_hi8 << 24) | (base_hi32 << 32);
        let decoded_limit = (limit_lo | (limit_hi << 16)) as u32;
        assert_eq!(decoded_base, base);
        assert_eq!(decoded_limit, limit);
        assert_eq!(access, TSS_AVAILABLE);
        assert_eq!(access & 0x10, 0, "system descriptor: S bit must be 0");
        assert_eq!(access & 0x0F, 0x09, "type must be 0b1001 (available 64-bit TSS)");
    }

    #[test]
    fn gdt_set_tss_installs_a_valid_descriptor_at_sel_tss() {
        let mut g = Gdt::new();
        let tss_addr: u64 = 0x1000_2000;
        g.set_tss(tss_addr);
        assert_ne!(g.entry(5), 0, "TSS descriptor low qword must be populated");
        // selector -> GDT index is sel >> 3; SEL_TSS must land exactly on index 5.
        assert_eq!((SEL_TSS >> 3) as usize, 5);
        let base_lo24 = (g.entry(5) >> 16) & 0xFF_FFFF;
        let base_hi8 = (g.entry(5) >> 56) & 0xFF;
        let base_hi32 = g.entry(6) & 0xFFFF_FFFF;
        let decoded = base_lo24 | (base_hi8 << 24) | (base_hi32 << 32);
        assert_eq!(decoded, tss_addr);
    }

    // ── SMEP/SMAP ──

    #[test]
    fn assess_smep_smap_reads_the_right_bits() {
        assert_eq!(assess_smep_smap(0), SmepSmapSupport { smep: false, smap: false });
        assert_eq!(assess_smep_smap(CPUID7_EBX_SMEP), SmepSmapSupport { smep: true, smap: false });
        assert_eq!(assess_smep_smap(CPUID7_EBX_SMAP), SmepSmapSupport { smep: false, smap: true });
        assert_eq!(
            assess_smep_smap(CPUID7_EBX_SMEP | CPUID7_EBX_SMAP),
            SmepSmapSupport { smep: true, smap: true }
        );
        // unrelated bits (other CPUID.7:EBX features) must not be mistaken for SMEP/SMAP.
        assert_eq!(assess_smep_smap(0xFFFF_FF7F & !CPUID7_EBX_SMAP), SmepSmapSupport { smep: false, smap: false });
    }

    #[test]
    fn cr4_enabling_smep_smap_only_sets_cpu_supported_bits() {
        let base_cr4: u64 = 0x0020; // some pre-existing bit (e.g. CR4.PAE) already set
        let none = cr4_enabling_smep_smap(base_cr4, SmepSmapSupport { smep: false, smap: false });
        assert_eq!(none, base_cr4, "unsupported features must never be written — CR4 unsupported bits #GP");

        let smep_only = cr4_enabling_smep_smap(base_cr4, SmepSmapSupport { smep: true, smap: false });
        assert_eq!(smep_only, base_cr4 | CR4_SMEP);
        assert_eq!(smep_only & CR4_SMAP, 0, "SMAP must stay off when unsupported");

        let both = cr4_enabling_smep_smap(base_cr4, SmepSmapSupport { smep: true, smap: true });
        assert_eq!(both, base_cr4 | CR4_SMEP | CR4_SMAP);
    }

    #[test]
    fn cr4_enabling_smep_smap_is_idempotent() {
        let support = SmepSmapSupport { smep: true, smap: true };
        let once = cr4_enabling_smep_smap(0, support);
        let twice = cr4_enabling_smep_smap(once, support);
        assert_eq!(once, twice);
    }

    #[test]
    fn smep_smap_enabled_matches_actual_cr4_state() {
        let support = SmepSmapSupport { smep: true, smap: true };
        assert!(!smep_smap_enabled(0, support), "neither bit set yet");
        assert!(!smep_smap_enabled(CR4_SMEP, support), "SMAP still missing");
        assert!(smep_smap_enabled(CR4_SMEP | CR4_SMAP, support));
    }

    #[test]
    fn smep_smap_enabled_ignores_bits_the_cpu_does_not_support() {
        // CPU has no SMAP at all — CR4.SMAP being clear must not read as "not enabled".
        let support = SmepSmapSupport { smep: true, smap: false };
        assert!(smep_smap_enabled(CR4_SMEP, support));
        // but if SMEP (which IS supported) is missing, that's a real readback failure.
        assert!(!smep_smap_enabled(0, support));
    }
}

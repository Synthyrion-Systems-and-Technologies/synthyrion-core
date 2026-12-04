// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The exit dispatch: what the VMM does with ONE VM-exit. A pure function of the exit, the guest's registers and the VMM's own state (bus, RAM bounds), so every verdict is
//! testable without a CPU. Facts used: Intel SDM Vol.3 Table 27-5 (I/O exit qualification, via `hypervisor::runloop::decode_io_qualification`), the CPUID policy of
//! `hypervisor::runloop::cpuid_policy`, and Vol.3 27.1 (instruction length for RIP advance).

use crate::apic_platform::ApicPlatform;
use crate::bus::{BusError, PortBus};
use crate::mem::GuestMemory;
use crate::pci::{PciConfigPorts, PciHost, PciIoWindow, CONFIG_ADDRESS, IO_WINDOW_FIRST, IO_WINDOW_LAST};
use crate::pic::{PicPair, PicPorts, MASTER_BASE, SLAVE_BASE};
use crate::pit::{Pit, PitPorts, PitWindow, PIT_BASE, PORT_B};
use alloc::boxed::Box;
use alloc::rc::Rc;
use core::cell::{Cell, RefCell};
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use hypervisor::runloop::{cpuid_policy, decode_io_qualification, GuestRegs, HV_VENDOR};

/// The exits U1 handles, already decoded by the VCPU layer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuestExit {
    Cpuid,
    /// `qualification` is the raw I/O exit qualification.
    Io { qualification: u64 },
    /// A guest access to a guest-physical address the EPT does not (or may not) map.
    EptViolation { gpa: u64, write: bool },
    Hlt,
    /// RDMSR (basic exit reason 31) or WRMSR (32): the MSR index is in ECX, the value in EDX:EAX.
    Msr { write: bool },
    /// Any other basic exit reason: refused.
    Other { reason: u32 },
}

/// The guest state an exit carries and the VMM may change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitCtx {
    pub regs: GuestRegs,
    pub rip: u64,
    /// `VM_EXIT_INSTRUCTION_LEN`.
    pub instr_len: u32,
    /// The guest's RFLAGS at the exit (IF = bit 9 decides whether a HLT can be woken by an interrupt).
    pub rflags: u64,
}

/// Why the VMM stopped the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopReason {
    /// An exit reason the VMM does not handle.
    UnhandledExit(u32),
    /// String or REP I/O (INS/OUTS): not modelled yet, refused rather than half-done.
    StringIo,
    /// An I/O qualification the SDM does not define (reserved bits, size encoding 2).
    BadIoQualification,
    /// The guest touched a guest-physical address that is neither RAM nor a device.
    WildGpa(u64),
    /// An access to an APIC page whose instruction the decoder refuses (or was not supplied): the gpa.
    BadMmio(u64),
    /// RIP + instruction length overflowed.
    RipOverflow,
    /// The guest asked the machine to reset (ACPI reset register, 8042 command 0xFE or the chipset reset control register). The run ends at that very port write; restarting is the driver's job.
    GuestReset,
}

/// What the run loop does next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Re-enter the guest with the (updated) context.
    Resume,
    /// The guest executed HLT: clean end of U1's guests.
    Halted,
    /// Back the guest-physical page `gpa` (page-aligned) with a frame, then re-enter at the SAME instruction.
    MapPage { gpa: u64 },
    Stop(StopReason),
}

/// A defect to plant (a deliberately broken VMM, so a named test can be shown to convict it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// The instruction is not skipped after an emulated exit: the guest re-executes it forever.
    NoRipAdvance,
    /// CPUID passes the host's answer through instead of the policy (modelled as a leaf the policy never gives).
    CpuidLeaksHost,
    /// A read of an unclaimed port returns 0 instead of all ones.
    UnclaimedReadsZero,
    /// A guest access outside RAM is backed with a page instead of refused.
    WildGpaMaps,
    /// String I/O is silently treated as a single access.
    StringIoAccepted,
    /// RDMSR always returns 0, whatever the guest wrote.
    MsrReadsZero,
    /// A HLT with interrupts DISABLED (IF=0) is woken by the timer like one with IF=1 (the guest would sleep forever on real hardware).
    HltIgnoresIf,
    /// An emulated MMIO access advances RIP by the exit's `instr_len` (which EPT violations do not define) instead of the decoded length.
    MmioUsesExitLength,
    /// F27a SMP P2c: CPUID leaf 1 reports initial APIC id 0 on every processor (the OS would see two CPUs with one id).
    CpuidIdIsZero,
    /// F27a SMP TSC: the TSC-frequency CPUID leaves are not published although the TSC is virtual: the guest has to calibrate it against the PIT.
    CpuidNoTscLeaves,
    /// F27a SMP: PIT ticks that pass while the previous tick is still undelivered are DROPPED (coalesced into one), so jiffies fall behind the TSC and the clocksource watchdog marks the TSC unstable.
    PitDropsCoalesced,
}

/// The frequency of the guest's TSC and of the crystal clock the CPUID 0x15 ratio is taken against, in kHz. In the SMP scene the guest TSC IS the virtual clock at this rate.
pub const GUEST_TSC_KHZ: u64 = 2_000_000;
/// Virtual nanoseconds one VM exit costs the guest's clock (1 us). Every trapped RDTSC is an exit, so it is also the least step between two consecutive trapped TSC reads.
pub const DEFAULT_NS_PER_EXIT: u64 = 1_000;
pub const GUEST_CRYSTAL_KHZ: u64 = 25_000;

/// What a VMM with a VIRTUAL TSC publishes so the guest need not calibrate it against the PIT, the way real hypervisors do (None = the leaf is not one of these). CPUID 15H: TSC / crystal ratio
/// (TSC = ECX * EBX / EAX = 25 MHz * 80 / 1); 16H: base, maximum and bus frequency in MHz; 4000_0010H: the hypervisor timing leaf (EAX = TSC kHz, EBX = bus kHz, as VMware and KVM publish it);
/// 8000_0007H EDX bit 8: invariant TSC. Leaf 0 raises the highest basic leaf to 0x16 and 4000_0000H the highest hypervisor leaf to 0x4000_0010.
pub fn tsc_leaf(leaf: u32, mut r: [u32; 4]) -> Option<[u32; 4]> {
    match leaf {
        0 => {
            r[0] = 0x16;
            Some(r)
        }
        0x15 => Some([1, (GUEST_TSC_KHZ / GUEST_CRYSTAL_KHZ) as u32, (GUEST_CRYSTAL_KHZ * 1000) as u32, 0]),
        0x16 => Some([(GUEST_TSC_KHZ / 1000) as u32, (GUEST_TSC_KHZ / 1000) as u32, 100, 0]),
        0x4000_0000 => {
            r[0] = 0x4000_0010;
            Some(r)
        }
        0x4000_0010 => Some([GUEST_TSC_KHZ as u32, 100_000, 0, 0]),
        0x8000_0007 => Some([0, 0, 0, 1 << 8]),
        _ => None,
    }
}

/// The VMM.
pub struct Vmm {
    /// PIT ticks (IRQ0 edges) that passed while the previous one was still undelivered, delivered ONE AT A TIME as each is taken (KVM's PIT "reinject" policy); only with `with_pit_reinject`.
    pit_backlog: u64,
    /// Diagnostics of the reinjecting PIT: (edges the counter produced, ticks raised on the controller, ticks dropped because the line was masked, ticks dropped over the backlog bound).
    pit_stats: (u64, u64, u64, u64),
    /// The vector of the IRQ0 tick raised and not yet taken by a CPU.
    pit_inflight: Option<u8>,
    pit_reinject: bool,
    /// The guest's TSC is the VMM's virtual clock (the SMP scene): publish its frequency in CPUID ([`tsc_leaf`]).
    virtual_tsc: bool,
    pub bus: PortBus,
    ram_base: u64,
    ram_len: u64,
    plant: Plant,
    pub exits: u64,
    cpu: CpuModel,
    /// MSRs the guest has written (and the defaults it reads): a real OS writes and reads some back. Unknown ones read as 0 and are counted in `unknown_msr_reads`.
    pub msrs: BTreeMap<u32, u64>,
    pub unknown_msr_reads: u64,
    /// The first unknown MSR indices read or written (up to 16), so a stop can name what the guest was after.
    pub unknown_msrs: Vec<u32>,
    /// The interrupt controller pair and the interval timer, once [`Vmm::install_timer`] has put them on the bus.
    timer: Option<TimerPlatform>,
    /// The PCI configuration host, once [`Vmm::install_pci`] has put it on the bus.
    pci: Option<Rc<RefCell<PciHost>>>,
    /// Virtual nanoseconds that pass per VM-exit (the VMM's clock is its exits, so a run is deterministic).
    pub ns_per_exit: u64,
    /// Raised by the ACPI PM1 control block when the guest requests S5 (power off); see [`Vmm::install_acpi_pm`].
    power_off: Option<Rc<Cell<bool>>>,
    /// Raised by the ACPI reset register / the 8042 / port 0xCF9 when the guest requests a reset; see [`Vmm::install_reset`].
    reset_req: Option<Rc<Cell<bool>>>,
    /// The plant the reset mechanisms were installed with.
    reset_plant: crate::acpi::Plant,
    /// The local APIC + I/O APIC, once [`Vmm::install_apic`] has put them on the machine.
    apic: Option<ApicPlatform>,
    /// The instruction bytes at the guest RIP, supplied by the driver before an EPT violation on an APIC page (see [`Vmm::set_insn`]).
    insn: Vec<u8>,
    pub mmio_accesses: u64,
    /// Total virtual nanoseconds that have passed (every [`Vmm::advance_time`], including the jumps a HLT makes). A driver that ties virtual time to the host clock
    /// advances by the difference between its own reading and this.
    pub virt_ns: u64,
}

/// The PC timer platform a guest kernel expects: two 8259A and an 8254, shared between the bus (the guest's port accesses) and the VMM (time and interrupt delivery).
struct TimerPlatform {
    pic: Rc<RefCell<PicPair>>,
    pit: Rc<RefCell<Pit>>,
}

/// Which CPU the guest is told it has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CpuModel {
    /// The small fixed policy of `hypervisor::runloop::cpuid_policy` (an SYNTHYRION test guest).
    Minimal,
    /// A generic 64-bit x86 CPU an OS like Linux will run on: long mode, NX, SYSCALL, PAE/PSE/PGE/PAT, FXSR/SSE2, no local APIC and no VMX, the hypervisor bit with the SYNTHYRION signature.
    /// Everything not listed reads as zero (feature absent): the guest is never told about a host feature the VMM did not decide on.
    Generic64,
}

/// What the guest sees for `CPUID` leaf/subleaf under `model`: `[eax, ebx, ecx, edx]`.
pub fn cpuid_for(model: CpuModel, leaf: u32, sub: u32) -> [u32; 4] {
    if model == CpuModel::Minimal {
        return cpuid_policy(leaf, sub);
    }
    let w = |o: usize| u32::from_le_bytes([HV_VENDOR[o], HV_VENDOR[o + 1], HV_VENDOR[o + 2], HV_VENDOR[o + 3]]);
    // "GenuineIntel" in EBX, EDX, ECX order
    let (b, d, c) = (u32::from_le_bytes(*b"Genu"), u32::from_le_bytes(*b"ineI"), u32::from_le_bytes(*b"ntel"));
    match leaf {
        0 => [7, b, c, d],
        // family 6, model 0x1A, stepping 5 (an Intel-ish signature); EBX: CLFLUSH line size 8 qwords in 15:8; ECX: the hypervisor bit
        1 => {
            let edx: u32 = (1 << 0) // FPU
                | (1 << 1) // VME
                | (1 << 2) // DE
                | (1 << 3) // PSE
                | (1 << 4) // TSC
                | (1 << 5) // MSR
                | (1 << 6) // PAE
                | (1 << 8) // CX8
                | (1 << 13) // PGE
                | (1 << 15) // CMOV
                | (1 << 16) // PAT
                | (1 << 17) // PSE36
                | (1 << 19) // CLFSH
                | (1 << 24) // FXSR
                | (1 << 25) // SSE
                | (1 << 26); // SSE2
            [0x0001_06A5, 8 << 8, 1 << 31, edx]
        }
        7 | 0xD => [0, 0, 0, 0],
        0x4000_0000 => [0x4000_0000, w(0), w(4), w(8)],
        0x8000_0000 => [0x8000_0008, 0, 0, 0],
        // SYSCALL (11), NX (20), long mode (29)
        0x8000_0001 => [0, 0, 0, (1 << 11) | (1 << 20) | (1 << 29)],
        // 40 physical address bits, 48 virtual
        0x8000_0008 => [0x0000_3028, 0, 0, 0],
        _ => [0, 0, 0, 0],
    }
}

/// IA32_EFER, which a 64-bit guest has already set up: SCE | LME | LMA | NXE.
pub const MSR_EFER: u32 = 0xC000_0080;
/// IA32_APIC_BASE.
pub const MSR_APIC_BASE: u32 = 0x1B;
const EFER_LONG_MODE_ACTIVE: u64 = (1 << 0) | (1 << 8) | (1 << 10) | (1 << 11);

impl Vmm {
    /// A VMM whose guest RAM is `[ram_base, ram_base + ram_len)`.
    pub fn new(bus: PortBus, ram_base: u64, ram_len: u64) -> Vmm {
        let mut msrs = BTreeMap::new();
        msrs.insert(MSR_EFER, EFER_LONG_MODE_ACTIVE);
        Vmm { pit_stats: (0, 0, 0, 0), pit_backlog: 0, pit_inflight: None, pit_reinject: false, virtual_tsc: false, bus, ram_base, ram_len, plant: Plant::None, exits: 0, cpu: CpuModel::Minimal, msrs, unknown_msr_reads: 0, unknown_msrs: Vec::new(), timer: None, pci: None, ns_per_exit: DEFAULT_NS_PER_EXIT, power_off: None, reset_req: None, reset_plant: crate::acpi::Plant::None, apic: None, insn: Vec::new(), mmio_accesses: 0, virt_ns: 0 }
    }

    fn note_unknown_msr(&mut self, index: u32) {
        if self.unknown_msrs.len() < 16 && !self.unknown_msrs.contains(&index) {
            self.unknown_msrs.push(index);
        }
    }

    /// Choose the CPU the guest is told it has (default [`CpuModel::Minimal`]).
    pub fn with_cpu(mut self, cpu: CpuModel) -> Vmm {
        self.cpu = cpu;
        self
    }

    pub fn with_plant(mut self, plant: Plant) -> Vmm {
        self.plant = plant;
        self
    }

    /// Put the PC timer platform on the bus: the master 8259A (0x20..=0x21), the slave (0xA0..=0xA1), the 8254 (0x40..=0x43) and system-control port B (0x61).
    /// Refuses (and leaves the bus as it was only up to the failing registration) when a range is already claimed.
    pub fn install_timer(&mut self, pic: PicPair, pit: Pit) -> Result<(), BusError> {
        let pic = Rc::new(RefCell::new(pic));
        let pit = Rc::new(RefCell::new(pit));
        self.bus.register(MASTER_BASE, 2, Box::new(PicPorts::master(pic.clone())))?;
        self.bus.register(SLAVE_BASE, 2, Box::new(PicPorts::slave(pic.clone())))?;
        self.bus.register(PIT_BASE, 4, Box::new(PitPorts::new(pit.clone(), PitWindow::Timer)))?;
        self.bus.register(PORT_B, 1, Box::new(PitPorts::new(pit.clone(), PitWindow::PortB)))?;
        self.timer = Some(TimerPlatform { pic, pit });
        Ok(())
    }

    /// Put the PCI host on the bus: configuration ports 0xCF8..=0xCFF and the I/O window its BARs decode into (0xC000..=0xCEFF). Refuses on an overlap.
    pub fn install_pci(&mut self, host: PciHost) -> Result<Rc<RefCell<PciHost>>, BusError> {
        let host = Rc::new(RefCell::new(host));
        self.bus.register(IO_WINDOW_FIRST, IO_WINDOW_LAST - IO_WINDOW_FIRST + 1, Box::new(PciIoWindow(host.clone())))?;
        self.bus.register(CONFIG_ADDRESS, 8, Box::new(PciConfigPorts(host.clone())))?;
        self.pci = Some(host.clone());
        Ok(host)
    }

    /// Run the work devices queued during the exit: hand the PCI devices the guest's memory and raise the interrupt lines they assert. The driver calls this after
    /// every exit (with the memory the guest sees). Returns the number of lines raised.
    pub fn service(&mut self, mem: &mut dyn GuestMemory) -> usize {
        let Some(p) = self.pci.clone() else { return 0 };
        let lines = p.borrow_mut().service(mem);
        for l in &lines {
            self.raise_irq(*l);
        }
        // MSI-X messages the devices fired (the host already applied the table and the masks): each is a write to the interrupt window, delivered to the local APIC
        let msis = p.borrow_mut().take_msis();
        let mut sent = 0;
        for m in &msis {
            if let Some(a) = &mut self.apic {
                if a.deliver_msi(m.addr, m.data) {
                    sent += 1;
                }
            }
        }
        lines.len() + sent
    }

    /// Put the ACPI PM1a event and control blocks on the bus. A guest write of SLP_EN with the S5 sleep type then ends the run (`Verdict::Halted`) at that very port write.
    pub fn install_acpi_pm(&mut self, plant: crate::acpi::Plant) -> Result<(), BusError> {
        let off = Rc::new(Cell::new(false));
        self.bus.register(crate::acpi::PM1A_EVT, 4, Box::new(crate::acpi::Pm1::new(off.clone(), plant)))?;
        self.bus.register(crate::acpi::PM1A_CNT, 2, Box::new(crate::acpi::Pm1::new(off.clone(), plant)))?;
        self.power_off = Some(off);
        Ok(())
    }

    /// Put the CMOS real-time clock on the bus (ports 0x70 and 0x71). Without it the guest reads all ones from register 0x0A, sees "update in progress" forever and waits out a one-second
    /// timeout on every RTC access; on the trapped virtual TSC that is hundreds of thousands of exits each. The clock is frozen at a fixed instant (no host clock is read).
    pub fn install_cmos(&mut self, plant: crate::cmos::CmosPlant) -> Result<(), BusError> {
        self.bus.register(crate::cmos::CMOS_INDEX, crate::cmos::CMOS_PORTS, Box::new(crate::cmos::Cmos::new().with_plant(plant)))
    }

    /// Put the three reset mechanisms on the machine: the ACPI reset register ([`crate::acpi::ACPI_RESET_PORT`], advertised in the FADT), the 8042 command port 0x64 (command 0xFE) and the
    /// chipset reset control register 0xCF9 (a byte write, intercepted before the PCI host's config-address register that shares the port). Any of them ends the run with
    /// `StopReason::GuestReset` at that port write.
    pub fn install_reset(&mut self, plant: crate::acpi::Plant) -> Result<(), BusError> {
        let flag = Rc::new(Cell::new(false));
        self.bus.register(crate::acpi::ACPI_RESET_PORT, 1, Box::new(crate::acpi::ResetReg::new(flag.clone(), plant)))?;
        self.bus.register(crate::acpi::KBC_COMMAND_PORT, 1, Box::new(crate::acpi::KbcReset::new(flag.clone(), plant)))?;
        self.reset_req = Some(flag);
        self.reset_plant = plant;
        Ok(())
    }

    /// Whether a reset has been requested (and not yet taken).
    pub fn reset_requested(&self) -> bool {
        self.reset_req.as_ref().is_some_and(|f| f.get())
    }

    /// Clear the reset request (the driver calls this when it restarts the guest).
    pub fn clear_reset(&mut self) {
        if let Some(f) = &self.reset_req {
            f.set(false);
        }
    }

    /// Whether the guest has asked the machine to power off through ACPI.
    pub fn powered_off(&self) -> bool {
        self.power_off.as_ref().is_some_and(|f| f.get())
    }

    /// The vector the interrupt controller would deliver now (it is NOT acknowledged: see [`Vmm::ack_interrupt`]). `None`: no timer platform, or nothing deliverable.
    pub fn peek_interrupt(&self) -> Option<u8> {
        if let Some(a) = &self.apic {
            if let Some(v) = a.peek() {
                return Some(v);
            }
            if a.cpu() != 0 {
                return None; // the 8259A and the I/O APIC feed the BSP; an AP takes only what its own local APIC holds
            }
            // virtual wire: with the local APIC off, or LINT0 in ExtINT mode, the 8259A feeds the CPU directly
            if a.lapic.enabled() && !a.lapic.lint0_extint() {
                return None;
            }
        }
        self.timer.as_ref()?.pic.borrow().peek()
    }

    /// The driver has queued the vector on the VCPU: take it out of the controller (IRR -> ISR) and return it.
    pub fn ack_interrupt(&mut self) -> Option<u8> {
        let v = self.ack_interrupt_raw();
        if v.is_some() && v == self.pit_inflight {
            self.pit_inflight = None;
            self.pump_pit(); // the next backlogged tick is raised now: it waits behind the one in service and is taken after its EOI
        }
        v
    }

    fn ack_interrupt_raw(&mut self) -> Option<u8> {
        if let Some(a) = &mut self.apic {
            if let Some(v) = a.ack() {
                return Some(v);
            }
            if a.cpu() != 0 {
                return None;
            }
            if a.lapic.enabled() && !a.lapic.lint0_extint() {
                return None;
            }
        }
        self.timer.as_ref()?.pic.borrow_mut().ack()
    }

    /// Raise system IRQ line `irq` on the interrupt controller (a device model outside the timer calls this).
    pub fn raise_irq(&mut self, irq: u8) {
        if let Some(a) = &mut self.apic {
            if a.route_isa(irq) {
                return;
            }
        }
        if let Some(t) = &self.timer {
            t.pic.borrow_mut().raise(irq);
        }
    }

    /// Interrupts the controller has acknowledged so far.
    pub fn interrupts_acked(&self) -> u64 {
        self.timer.as_ref().map_or(0, |t| t.pic.borrow().acked) + self.apic.as_ref().map_or(0, |a| a.acked)
    }

    /// Put a local APIC and an I/O APIC on the machine: their MMIO pages (handled in [`Vmm::handle`] from the decoded instruction), the APIC bit in CPUID leaf 1 and
    /// `IA32_APIC_BASE`. Until the guest software-enables the local APIC and unmasks an entry, every line still goes to the 8259A.
    /// Never lose a PIT tick: edges that pass while the previous tick is still pending are counted and delivered one at a time as each is taken (the KVM PIT's reinject policy), so the guest's tick
    /// counting clock (jiffies) keeps pace with its TSC however long the host kept a CPU out of its interrupt window.
    pub fn with_pit_reinject(mut self) -> Vmm {
        self.pit_reinject = true;
        self
    }

    /// The vector IRQ0 would be delivered on right now, or `None` when the line is masked (so a raise would go nowhere).
    fn irq0_vector(&self) -> Option<u8> {
        if let Some(a) = &self.apic {
            if a.routes_isa(0) {
                return Some(a.ioapic.entry(2) as u8);
            }
            // the 8259A reaches a CPU only in virtual-wire mode (local APIC off, or LINT0 in ExtINT mode): a tick it cannot deliver is not raised
            if a.lapic.enabled() && !a.lapic.lint0_extint() {
                return None;
            }
        }
        let t = self.timer.as_ref()?;
        let pic = t.pic.borrow();
        (pic.imr(0) & 1 == 0).then(|| pic.vector_base(0))
    }

    /// Raise the next backlogged tick if the previous one has been taken.
    fn pump_pit(&mut self) {
        // the tick raised earlier counts as in flight only while a controller still holds it undelivered (a tick that went nowhere, or was taken on another path, must not block the next one for ever)
        if let Some(v) = self.pit_inflight {
            let in_lapic = self.apic.as_ref().is_some_and(|a| (0..a.cpu_count()).any(|c| a.lapic_of(c).is_some_and(|l| l.irr_has(v))));
            let in_pic = self.timer.as_ref().is_some_and(|t| {
                let p = t.pic.borrow();
                p.vector_base(0) == v && p.irr(0) & 1 != 0
            });
            if !in_lapic && !in_pic {
                self.pit_inflight = None;
            }
        }
        if self.pit_inflight.is_some() || self.pit_backlog == 0 {
            return;
        }
        if let Some(v) = self.irq0_vector() {
            self.pit_backlog -= 1;
            self.pit_stats.1 += 1;
            self.pit_inflight = Some(v);
            self.raise_irq(0);
        } else {
            self.pit_stats.2 += self.pit_backlog;
            self.pit_backlog = 0; // the line is masked: edges that pass are not remembered (the replay of a long masked stretch would be a storm)
        }
    }

    /// Declare the guest TSC virtual: CPUID then publishes its frequency (unless the plant `CpuidNoTscLeaves` withholds it).
    pub fn with_virtual_tsc(mut self) -> Vmm {
        self.virtual_tsc = true;
        self
    }

    pub fn install_apic(&mut self, platform: ApicPlatform) {
        self.msrs.insert(MSR_APIC_BASE, crate::lapic::LAPIC_BASE | (1 << 11) | (1 << 8)); // enabled, bootstrap processor
        self.apic = Some(platform);
    }

    /// Tell the VMM which CPU the next exit belongs to (its APIC register page, its start state). CPU 0 is the BSP.
    pub fn set_cpu(&mut self, cpu: usize) {
        if let Some(a) = &mut self.apic {
            a.set_cpu(cpu);
        }
    }

    /// The application processors a STARTUP IPI started since the last call (the driver runs each from `entry` in real mode).
    pub fn take_ap_starts(&mut self) -> Vec<crate::apic_platform::ApStart> {
        self.apic.as_mut().map(|a| a.take_starts()).unwrap_or_default()
    }

    /// The APIC platform (diagnostics and tests).
    pub fn apic(&self) -> Option<&ApicPlatform> {
        self.apic.as_ref()
    }

    /// Whether an access to `gpa` belongs to an APIC page: the driver then fetches the instruction bytes at RIP and passes them with [`Vmm::set_insn`] BEFORE the exit is handled.
    pub fn is_mmio(&self, gpa: u64) -> bool {
        (self.apic.is_some() && ApicPlatform::contains(gpa)) || self.pci.as_ref().is_some_and(|p| p.borrow_mut().mmio_contains(gpa))
    }

    /// The (up to 16) instruction bytes at the guest RIP for the next MMIO exit.
    pub fn set_insn(&mut self, bytes: &[u8]) {
        self.insn.clear();
        self.insn.extend_from_slice(&bytes[..bytes.len().min(16)]);
    }

    /// Diagnostics for a stuck tick: (the tick in flight, the vector IRQ0 would use now, per CPU (TPR, in service, requested)).
    pub fn pit_diag(&self) -> (Option<u8>, Option<u8>, Vec<(u32, Option<u8>, Option<u8>)>) {
        let cpus = self.apic.as_ref().map(|a| (0..a.cpu_count()).filter_map(|c| a.lapic_of(c).map(|l| l.debug_state())).collect()).unwrap_or_default();
        (self.pit_inflight, self.irq0_vector(), cpus)
    }

    /// (edges produced, ticks raised, dropped while masked, dropped over the bound) of the reinjecting PIT.
    pub fn pit_stats(&self) -> (u64, u64, u64, u64) {
        self.pit_stats
    }

    /// Whether a CPU that just executed HLT may be PARKED (not entered again until an interrupt is pending for it). It may not when an interrupt is already pending, and (with `guard`) not when one was taken
    /// out of the controller and queued on its kernel VCPU but NOT yet delivered to a VM entry (`Inject::Window`: the guest could not take it yet): nothing would ever enter the CPU to deliver it. `guard = false`
    /// is the PLANT (the defect of run 26: the machine idled for ever).
    pub fn may_park(interrupt_pending: bool, queued_undelivered: bool, guard: bool) -> bool {
        !interrupt_pending && (!queued_undelivered || !guard)
    }

    /// Whether a HLT exit ends the run ("nothing can ever wake the guest"). EXTRACTED from the one-CPU scene (F27a class (b)): the tick was taken out of the controller and queued on the kernel VCPU while the guest had
    /// IF=0, the guest then ran `sti; hlt` (the STI shadow blocks the window exit for exactly that HLT), so the HLT exit arrives FIRST with the interrupt queued but undelivered. The controller (`wake_possible`) sees
    /// the vector IN SERVICE and nothing deliverable, yet the vector is one entry from delivery: the run must not end. A HLT with IF=0 always ends it.
    pub fn hlt_ends_run(if_set: bool, queued_undelivered: bool, wake_possible: bool) -> bool {
        !if_set || (!wake_possible && !queued_undelivered)
    }

    /// Virtual nanoseconds one VM exit costs the guest. EXTRACTED from the one-CPU scene's step (it charged 1 us for EVERY exit, whatever its reason): a VMX-preemption-timer exit (basic reason 52) means the guest
    /// ran a whole slice of `ticks << rate` TSC cycles without exiting, and that time must pass for it, or a guest that spins with interrupts enabled never sees a timer edge and the machine stands still.
    pub fn exit_credit_ns(reason: u32, ticks: u32, rate: u32, tsc_khz: u64) -> u64 {
        const FLAT: u64 = 1_000;
        if reason != 52 || ticks == 0 || tsc_khz == 0 {
            return FLAT;
        }
        // cycles = ticks << rate (rate is IA32_VMX_MISC[4:0], at most 31); ns = cycles * 1e6 / kHz
        let cycles = u128::from(ticks) << rate.min(31);
        let ns = cycles.saturating_mul(1_000_000) / u128::from(tsc_khz);
        u64::try_from(ns).unwrap_or(u64::MAX).max(FLAT)
    }

    /// **F27a lost-interrupt audit: was the vector the last VM entry injected into this CPU LOST?** The decision, as pure code over three facts the driver reads at the CPU's next exit: `in_service` = the
    /// vector is still in the local APIC's ISR (taken by the CPU when it was queued, never retired by an EOI); `exit_if` = the guest exited with RFLAGS.IF = 1; `exit_during_delivery` = the exit's
    /// IDT-vectoring information is valid (the hardware itself says the delivery was interrupted; that case is re-queued by name and is NOT a loss by this rule).
    ///
    /// Why the rule holds: an interrupt handler entered through an interrupt gate runs with IF clear until its EOI, and the EOI (an APIC write, always an exit here) clears the ISR bit. So a guest that
    /// exits with IF = 1 while the vector is still in service never ran that handler: the entry did not deliver what it was given. STATED LIMIT: a guest that re-enables interrupts inside a handler BEFORE
    /// its EOI (not Linux, whose handlers run with interrupts disabled) would be told the vector twice; the count the scene prints makes every such re-queue visible.
    /// The two-CPU Linux scene saw this loss about one run in twenty (evidence 20261105T115750Z: vector 0x30 queued after a preemption exit, handed to the entry, the BSP's next exit was its idle HLT
    /// with 0x30 still in service, no EOI in between). PLANT `plant_smp_drop_injection` (synthyrion_hal) produces it on demand; `guard = false` is the pre-fix behaviour (never re-queue).
    pub fn injection_lost(in_service: bool, exit_if: bool, exit_during_delivery: bool, guard: bool) -> bool {
        guard && in_service && exit_if && !exit_during_delivery
    }

    /// **F27A-CLOSE (2026-11-17): when does a SUSPECT vector become a re-queue?** A vector the audit finds in service at an exit with IF = 1 (see `injection_lost`) is only a SUSPECT: measured on VM200 (main
    /// fe008e8ab, evidence r5nr1..12) a guest may run the whole handler and return to IF = 1 BEFORE its EOI (the per-vector counters of those runs end `accepted 1, taken 1, EOI'd 1`; with the re-queue
    /// switched off 12 of 12 runs still reached LINUX-SCENE-OK), so re-queueing at once delivers a second copy of a vector the guest already took. A vector that was really lost never gets its EOI
    /// and shows itself the moment the guest has nothing else to do: a HLT at IF = 1 (the 2026-11-05 failure, both CPUs parked with 0x30 in service), or, for a guest that stays busy, the exits that pass
    /// without the EOI (`horizon`). So: re-queue at a HLT, or once `waited_exits` has reached the horizon; otherwise keep watching.
    pub fn injection_must_requeue(waited_exits: u64, exit_is_hlt: bool, horizon: u64) -> bool {
        exit_is_hlt || waited_exits >= horizon
    }

    /// Diagnostics for an end of run at a HLT ("nothing can wake it"): the PIT's channel 0, whether IRQ0 reaches a CPU (I/O APIC route / PIC mask), the I/O APIC pin 2 entry and the LAPIC timer.
    pub fn hlt_diag(&self) -> alloc::string::String {
        let pit = self.timer.as_ref().map(|t| t.pit.borrow().debug_ch0());
        let imr0 = self.timer.as_ref().map(|t| t.pic.borrow().imr(0));
        let route = self.apic.as_ref().map(|a| (a.routes_isa(0), a.ioapic.entry(2)));
        let lapic = self.apic.as_ref().and_then(|a| a.lapic.next_timer_ns());
        let lstate = self.apic.as_ref().map(|a| (a.lapic.debug_state(), a.lapic.enabled(), a.lapic.vector_stats()));
        alloc::format!("pit ch0 (armed, gate, fired, periodic, ns to edge) {pit:?}; pic imr0 {imr0:x?}; ioapic (routes irq0, pin2 entry) {route:x?}; lapic timer ns {lapic:?}; lapic (tpr, in service, requested) {:x?} enabled/vector stats {:x?}", lstate.as_ref().map(|l| l.0), lstate.as_ref().map(|l| (l.1, l.2.clone())))
    }

    /// Ticks of the PIT's reinject backlog (diagnostics).
    pub fn pit_backlog_len(&self) -> u64 {
        self.pit_backlog
    }

    /// Let `ns` virtual nanoseconds pass: the timer's channel 0 edges become IRQ0 on the controller. The driver calls this for exits the VMM does not handle itself.
    pub fn advance_time(&mut self, ns: u64) {
        self.virt_ns = self.virt_ns.saturating_add(ns); // a clock, not a permission or range path
        let edges = match &self.timer {
            Some(t) => {
                let mut pit = t.pit.borrow_mut();
                pit.advance(ns);
                pit.take_irq0()
            }
            None => 0,
        };
        if self.pit_reinject {
            self.pit_stats.0 += edges;
            self.pit_stats.3 += (self.pit_backlog + edges).saturating_sub(1_000);
            self.pit_backlog = (self.pit_backlog + edges).min(1_000); // a bounded catch-up: a guest that masks the timer for long does not get an unbounded burst
            if self.plant == Plant::PitDropsCoalesced {
                self.pit_backlog = if self.pit_inflight.is_some() { 0 } else { self.pit_backlog.min(1) };
            }
            self.pump_pit();
        } else if edges > 0 {
            self.raise_irq(0);
        }
        if let Some(a) = &mut self.apic {
            a.advance_all(ns);
        }
    }

    /// Nanoseconds until the next thing that can raise an interrupt on its own (the 8254's IRQ0 edge, if it reaches a controller, or a local APIC timer), or `None` when nothing ever will. An SMP driver
    /// calls this when EVERY CPU is halted: virtual time then jumps to that edge.
    pub fn ns_to_next_event(&self) -> Option<u64> {
        let pit_next = match &self.timer {
            Some(t) => {
                let reaches = match &self.apic {
                    Some(a) if a.routes_isa(0) => true,
                    _ => t.pic.borrow().imr(0) & 1 == 0,
                };
                if reaches { t.pit.borrow().ns_to_next_irq0() } else { None }
            }
            None => None,
        };
        let lapic_next = self.apic.as_ref().and_then(|a| a.next_timer_ns_any());
        match (pit_next, lapic_next) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        }
    }

    /// A HLT: with interrupts enabled and a timer that will fire, virtual time jumps to the next IRQ0 edge and the guest is resumed (the driver then injects the vector).
    /// Returns `true` when the guest should be resumed, `false` when this is the end of the guest (nothing can ever wake it).
    fn wake_from_hlt(&mut self, ctx: &ExitCtx) -> bool {
        const IF: u64 = 1 << 9;
        if ctx.rflags & IF == 0 && self.plant != Plant::HltIgnoresIf {
            return false;
        }
        if self.peek_interrupt().is_some() {
            return true;
        }
        // the next thing that can raise an interrupt: the 8254's IRQ0 (if it reaches a controller that will pass it on) or the local APIC timer
        let pit_next = match &self.timer {
            Some(t) => {
                let reaches = match &self.apic {
                    Some(a) if a.routes_isa(0) => true,
                    _ => t.pic.borrow().imr(0) & 1 == 0,
                };
                if reaches { t.pit.borrow().ns_to_next_irq0() } else { None }
            }
            None => None,
        };
        let lapic_next = self.apic.as_ref().and_then(|a| a.lapic.next_timer_ns());
        let next = match (pit_next, lapic_next) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        match next {
            Some(ns) => {
                self.advance_time(ns.max(1));
                self.peek_interrupt().is_some()
            }
            None => false,
        }
    }

    /// An access to an APIC page: decode the instruction the driver supplied, do the load or store against the device model, and skip the instruction by its decoded length.
    fn handle_mmio(&mut self, gpa: u64, ctx: &mut ExitCtx) -> Verdict {
        use crate::x86dec::decode;
        self.mmio_accesses = self.mmio_accesses.saturating_add(1); // a diagnostic counter
        let Ok(acc) = decode(&self.insn) else { return Verdict::Stop(StopReason::BadMmio(gpa)) };
        // a PCI memory BAR (the MSI-X table page) or an APIC page
        let pci = self.pci.clone().filter(|p| p.borrow_mut().mmio_contains(gpa));
        if acc.write {
            let Some(v) = acc.store_value(&ctx.regs) else { return Verdict::Stop(StopReason::BadMmio(gpa)) };
            if let Some(p) = &pci {
                p.borrow_mut().mmio_write(gpa, acc.size, v as u32);
            } else if let Some(a) = &mut self.apic {
                a.write(gpa, acc.size, v);
            } else {
                return Verdict::Stop(StopReason::BadMmio(gpa));
            }
        } else {
            let v = if let Some(p) = &pci {
                u64::from(p.borrow_mut().mmio_read(gpa, acc.size))
            } else if let Some(a) = &mut self.apic {
                a.read(gpa, acc.size)
            } else {
                return Verdict::Stop(StopReason::BadMmio(gpa));
            };
            if !acc.load_into(&mut ctx.regs, v) {
                return Verdict::Stop(StopReason::BadMmio(gpa));
            }
        }
        let len = if self.plant == Plant::MmioUsesExitLength { u64::from(ctx.instr_len) } else { u64::from(acc.len) };
        match ctx.rip.checked_add(len) {
            Some(r) => {
                ctx.rip = r;
                Verdict::Resume
            }
            None => Verdict::Stop(StopReason::RipOverflow),
        }
    }

    fn in_ram(&self, gpa: u64) -> bool {
        gpa.checked_sub(self.ram_base).is_some_and(|off| off < self.ram_len)
    }

    /// Skip the emulated instruction. `None` when RIP would overflow.
    fn advance(&self, ctx: &mut ExitCtx) -> Option<()> {
        if self.plant != Plant::NoRipAdvance {
            ctx.rip = ctx.rip.checked_add(u64::from(ctx.instr_len))?;
        }
        Some(())
    }

    /// Handle one exit.
    pub fn handle(&mut self, exit: GuestExit, ctx: &mut ExitCtx) -> Verdict {
        self.exits += 1;
        self.advance_time(self.ns_per_exit);
        match exit {
            GuestExit::Cpuid => {
                let mut r = cpuid_for(self.cpu, ctx.regs.rax as u32, ctx.regs.rcx as u32);
                if self.virtual_tsc && self.plant != Plant::CpuidNoTscLeaves {
                    if let Some(t) = tsc_leaf(ctx.regs.rax as u32, r) {
                        r = t;
                    }
                }
                if self.plant == Plant::CpuidLeaksHost && ctx.regs.rax as u32 == 7 {
                    r = [0x219c_43a9, 0xFFFF_FFFF, 0, 0];
                }
                if self.apic.is_some() && ctx.regs.rax as u32 == 1 && self.cpu == CpuModel::Generic64 {
                    r[3] |= 1 << 9; // the on-chip local APIC is present
                    if self.plant != Plant::CpuidIdIsZero {
                        let id = self.apic.as_ref().map_or(0, |a| a.cpu() as u32 & 0xFF);
                        r[1] = (r[1] & 0x00FF_FFFF) | (id << 24); // the initial APIC id of the CPU that asked (BSP = 0, AP n = n)
                    }
                }
                ctx.regs.rax = u64::from(r[0]);
                ctx.regs.rbx = u64::from(r[1]);
                ctx.regs.rcx = u64::from(r[2]);
                ctx.regs.rdx = u64::from(r[3]);
                match self.advance(ctx) {
                    Some(()) => Verdict::Resume,
                    None => Verdict::Stop(StopReason::RipOverflow),
                }
            }
            GuestExit::Io { qualification } => {
                let Some(q) = decode_io_qualification(qualification) else { return Verdict::Stop(StopReason::BadIoQualification) };
                if (q.string || q.rep) && self.plant != Plant::StringIoAccepted {
                    return Verdict::Stop(StopReason::StringIo);
                }
                if q.is_in {
                    let mut v = self.bus.read(q.port, q.size);
                    if self.plant == Plant::UnclaimedReadsZero && self.bus.unclaimed_reads > 0 {
                        v = 0;
                    }
                    // merge by operand size: 1 and 2 bytes keep the upper bits of RAX, 4 bytes zero-extends (SDM Vol.1 3.4.1.1)
                    ctx.regs.rax = match q.size {
                        1 => (ctx.regs.rax & !0xFF) | u64::from(v & 0xFF),
                        2 => (ctx.regs.rax & !0xFFFF) | u64::from(v & 0xFFFF),
                        _ => u64::from(v),
                    };
                } else {
                    // the chipset reset control register shares its port with the PCI config-address register: a BYTE write is the reset control (as on real chipsets), never the address
                    if q.port == crate::acpi::RESET_CONTROL_PORT && q.size == 1 && self.reset_req.is_some() {
                        if crate::acpi::reset_control_is_reset(ctx.regs.rax as u8, self.reset_plant) {
                            if let Some(f) = &self.reset_req {
                                f.set(true);
                            }
                        }
                    } else {
                        self.bus.write(q.port, q.size, ctx.regs.rax as u32);
                    }
                    if self.powered_off() {
                        return Verdict::Halted;
                    }
                    if self.reset_requested() {
                        return Verdict::Stop(StopReason::GuestReset);
                    }
                }
                match self.advance(ctx) {
                    Some(()) => Verdict::Resume,
                    None => Verdict::Stop(StopReason::RipOverflow),
                }
            }
            GuestExit::EptViolation { gpa, .. } if self.is_mmio(gpa) => self.handle_mmio(gpa, ctx),
            GuestExit::EptViolation { gpa, .. } => {
                if self.in_ram(gpa) || self.plant == Plant::WildGpaMaps {
                    Verdict::MapPage { gpa: gpa & !0xFFF }
                } else {
                    Verdict::Stop(StopReason::WildGpa(gpa))
                }
            }
            GuestExit::Msr { write } => {
                let index = ctx.regs.rcx as u32;
                if write {
                    let value = (ctx.regs.rdx << 32) | (ctx.regs.rax & 0xFFFF_FFFF);
                    if !self.msrs.contains_key(&index) {
                        self.note_unknown_msr(index);
                    }
                    self.msrs.insert(index, value);
                } else {
                    let v = match self.msrs.get(&index) {
                        Some(v) if self.plant != Plant::MsrReadsZero => *v,
                        Some(_) => 0,
                        None => {
                            self.unknown_msr_reads += 1;
                            self.note_unknown_msr(index);
                            0
                        }
                    };
                    ctx.regs.rax = v & 0xFFFF_FFFF;
                    ctx.regs.rdx = v >> 32;
                }
                match self.advance(ctx) {
                    Some(()) => Verdict::Resume,
                    None => Verdict::Stop(StopReason::RipOverflow),
                }
            }
            GuestExit::Hlt => {
                if self.wake_from_hlt(ctx) {
                    match self.advance(ctx) {
                        Some(()) => Verdict::Resume,
                        None => Verdict::Stop(StopReason::RipOverflow),
                    }
                } else {
                    Verdict::Halted
                }
            }
            GuestExit::Other { reason } => Verdict::Stop(StopReason::UnhandledExit(reason)),
        }
    }
}

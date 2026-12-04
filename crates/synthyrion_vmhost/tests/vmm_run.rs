// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U1 evidence (HOST tests): the VMM's exit dispatch and run loop against a SCRIPTED guest -- a tiny interpreter that raises the exits a real guest raises (CPUID, port
//! I/O, an EPT violation on first touch of a page, HLT). This is not a CPU: it proves the VMM's verdicts, not VT-x. The same loop is driven by the kernel's VCPU object in
//! the boot_uefi scene (VM evidence, nested VT-x, separate).

use synthyrion_vmhost::bus::{BusError, PortBus, PortDevice};
use synthyrion_vmhost::mem::{FlatRam, GuestMemory};
use synthyrion_vmhost::run::{run, PageHost, RunEnd, Vcpu};
use synthyrion_vmhost::uart::{Uart16550, COM1, COM1_PORTS};
use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, Plant, StopReason, Vmm};
use hypervisor::runloop::GuestRegs;
use std::collections::BTreeSet;
use std::sync::{Arc, Mutex};

const RAM_BASE: u64 = 0x10_0000;
const RAM_LEN: u64 = 0x10_0000;

/// A UART shared with the test so the output can be read back after the run.
struct SharedUart(Arc<Mutex<Uart16550>>);

impl PortDevice for SharedUart {
    fn port_read(&mut self, port: u16, size: u8) -> u32 {
        self.0.lock().unwrap().port_read(port, size)
    }
    fn port_write(&mut self, port: u16, size: u8, value: u32) {
        self.0.lock().unwrap().port_write(port, size, value)
    }
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Mov(u64),
    Cpuid(u32),
    OutAl(u16),
    InAl(u16),
    InEax(u16),
    /// A touch of guest-physical `gpa`: raises an EPT violation until the page is mapped.
    Touch(u64),
    /// OUTSB-like string I/O.
    StringOut(u16),
    Jump0,
    Hlt,
}

struct Mini {
    prog: Vec<Op>,
    mapped: BTreeSet<u64>,
    frames: usize,
}

impl Mini {
    fn new(prog: Vec<Op>) -> Mini {
        Mini { prog, mapped: BTreeSet::new(), frames: 16 }
    }
}

fn io_qual(port: u16, size_enc: u64, is_in: bool, string: bool) -> u64 {
    size_enc | (u64::from(is_in) << 3) | (u64::from(string) << 4) | (u64::from(port) << 16)
}

impl PageHost for Mini {
    fn map_page(&mut self, gpa: u64) -> bool {
        if self.frames == 0 {
            return false;
        }
        self.frames -= 1;
        self.mapped.insert(gpa);
        true
    }
}

impl Vcpu for Mini {
    /// `ctx.rip` is the program counter (one op per RIP unit of 2 bytes: instr_len = 2, so rip = 2 * index).
    fn enter(&mut self, ctx: &ExitCtx) -> Option<(GuestExit, ExitCtx)> {
        let mut c = *ctx;
        loop {
            let idx = usize::try_from(c.rip / 2).ok()?;
            let op = *self.prog.get(idx)?;
            c.instr_len = 2;
            match op {
                Op::Mov(v) => {
                    c.regs.rax = v;
                    c.rip += 2;
                }
                Op::Cpuid(leaf) => {
                    c.regs.rax = u64::from(leaf);
                    c.regs.rcx = 0;
                    return Some((GuestExit::Cpuid, c));
                }
                Op::OutAl(p) => return Some((GuestExit::Io { qualification: io_qual(p, 0, false, false) }, c)),
                Op::InAl(p) => return Some((GuestExit::Io { qualification: io_qual(p, 0, true, false) }, c)),
                Op::InEax(p) => return Some((GuestExit::Io { qualification: io_qual(p, 3, true, false) }, c)),
                Op::StringOut(p) => return Some((GuestExit::Io { qualification: io_qual(p, 0, false, true) }, c)),
                Op::Touch(gpa) => {
                    if self.mapped.contains(&(gpa & !0xFFF)) {
                        c.rip += 2;
                    } else {
                        return Some((GuestExit::EptViolation { gpa, write: true }, c));
                    }
                }
                Op::Jump0 => c.rip = 0,
                Op::Hlt => return Some((GuestExit::Hlt, c)),
            }
        }
    }
}

fn make(plant: Plant) -> (Vmm, Arc<Mutex<Uart16550>>) {
    let uart = Arc::new(Mutex::new(Uart16550::new(COM1)));
    let mut bus = PortBus::new();
    bus.register(COM1, COM1_PORTS, Box::new(SharedUart(uart.clone()))).unwrap();
    (Vmm::new(bus, RAM_BASE, RAM_LEN).with_plant(plant), uart)
}

fn start() -> ExitCtx {
    ExitCtx { regs: GuestRegs::default(), rip: 0, instr_len: 0, rflags: 0x202 }
}

/// The scenario a correct VMM passes: every line is a property the guest observes or the host reads. Returns the first property that fails.
fn scenario(plant: Plant) -> Result<(), String> {
    let (mut vmm, uart) = make(plant);
    let mut prog = vec![Op::Cpuid(0x4000_0000), Op::Mov(0x1111_2222_3333_4444), Op::InAl(0x3FD)];
    for b in *b"HI\n" {
        prog.push(Op::Mov(u64::from(b)));
        prog.push(Op::OutAl(0x3F8));
    }
    prog.extend([Op::Mov(0xAABB_CCDD_EEFF_0011), Op::InAl(0x1234), Op::Cpuid(7), Op::Touch(RAM_BASE + 0x2008), Op::Hlt]);
    let (end, ctx) = run(&mut vmm, &mut Mini::new(prog), start(), 1000);
    if end != RunEnd::Halted {
        return Err(format!("the guest did not halt cleanly: {end:?}"));
    }
    let out = uart.lock().unwrap().take_output();
    if out != b"HI\n" {
        return Err(format!("serial output {out:?}"));
    }
    // CPUID leaf 7 is a leaf the policy never gives: all zeroes, never a host value
    if ctx.regs.rbx != 0 {
        return Err(format!("CPUID leaf 7 leaked a host value: ebx={:#x}", ctx.regs.rbx));
    }
    // the last IN was from an unclaimed port: AL is all ones, and the CPUID that followed zeroed RAX
    if vmm.bus.unclaimed_reads != 1 {
        return Err(format!("unclaimed reads counted {}", vmm.bus.unclaimed_reads));
    }
    Ok(())
}

#[test]
fn a_correct_vmm_passes_the_scenario() {
    assert_eq!(scenario(Plant::None), Ok(()));
}

#[test]
fn the_guest_sees_the_hypervisor_signature_and_the_serial_line_status() {
    let (mut vmm, _u) = make(Plant::None);
    let prog = vec![Op::Cpuid(0x4000_0000), Op::Hlt];
    let (end, ctx) = run(&mut vmm, &mut Mini::new(prog), start(), 10);
    assert_eq!(end, RunEnd::Halted);
    assert_eq!((ctx.regs.rbx as u32).to_le_bytes(), *b"SYNT");
    assert_eq!(ctx.rip, 2, "CPUID was skipped, HLT was not");
    // LSR: THR empty + transmitter empty (0x60), merged into AL only, upper bits of RAX kept
    let (mut vmm, _u) = make(Plant::None);
    let (end, ctx) = run(&mut vmm, &mut Mini::new(vec![Op::Mov(0xDEAD_BEEF_0000_0000), Op::InAl(0x3FD), Op::Hlt]), start(), 10);
    assert_eq!(end, RunEnd::Halted);
    assert_eq!(ctx.regs.rax, 0xDEAD_BEEF_0000_0060);
}

#[test]
fn an_in_from_an_unclaimed_port_reads_all_ones_by_size_and_a_4_byte_in_zero_extends() {
    let (mut vmm, _u) = make(Plant::None);
    let (end, ctx) = run(&mut vmm, &mut Mini::new(vec![Op::Mov(0x1234_5678_9ABC_DE00), Op::InAl(0x9999), Op::Hlt]), start(), 10);
    assert_eq!((end, ctx.regs.rax), (RunEnd::Halted, 0x1234_5678_9ABC_DEFF));
    let (mut vmm, _u) = make(Plant::None);
    let (end, ctx) = run(&mut vmm, &mut Mini::new(vec![Op::Mov(0x1234_5678_9ABC_DE00), Op::InEax(0x9999), Op::Hlt]), start(), 10);
    assert_eq!((end, ctx.regs.rax), (RunEnd::Halted, 0xFFFF_FFFF));
}

#[test]
fn a_page_in_ram_is_mapped_on_first_touch_and_a_wild_address_stops_the_guest() {
    let (mut vmm, _u) = make(Plant::None);
    let (end, _) = run(&mut vmm, &mut Mini::new(vec![Op::Touch(RAM_BASE + 0x5008), Op::Touch(RAM_BASE + 0x5010), Op::Hlt]), start(), 10);
    assert_eq!(end, RunEnd::Halted);
    assert_eq!(vmm.exits, 2, "one violation (mapped), then the retry and the second touch of the same page did not exit, then HLT");
    let (mut vmm, _u) = make(Plant::None);
    let wild = RAM_BASE + RAM_LEN + 0x1000;
    let (end, _) = run(&mut vmm, &mut Mini::new(vec![Op::Touch(wild), Op::Hlt]), start(), 10);
    assert_eq!(end, RunEnd::Stopped(StopReason::WildGpa(wild)));
    // below RAM too
    let (mut vmm, _u) = make(Plant::None);
    let (end, _) = run(&mut vmm, &mut Mini::new(vec![Op::Touch(0x10), Op::Hlt]), start(), 10);
    assert_eq!(end, RunEnd::Stopped(StopReason::WildGpa(0x10)));
}

#[test]
fn string_io_is_refused_and_an_exhausted_frame_pool_stops_the_guest() {
    let (mut vmm, _u) = make(Plant::None);
    let (end, _) = run(&mut vmm, &mut Mini::new(vec![Op::StringOut(0x3F8), Op::Hlt]), start(), 10);
    assert_eq!(end, RunEnd::Stopped(StopReason::StringIo));
    let (mut vmm, _u) = make(Plant::None);
    let mut g = Mini::new(vec![Op::Touch(RAM_BASE), Op::Hlt]);
    g.frames = 0;
    let (end, _) = run(&mut vmm, &mut g, start(), 10);
    assert_eq!(end, RunEnd::OutOfFrames);
}

#[test]
fn a_runaway_guest_is_stopped_by_the_exit_limit_and_a_dead_vcpu_by_entry_failure() {
    let (mut vmm, _u) = make(Plant::None);
    let (end, _) = run(&mut vmm, &mut Mini::new(vec![Op::Cpuid(0), Op::Jump0]), start(), 50);
    assert_eq!(end, RunEnd::ExitLimit);
    assert_eq!(vmm.exits, 50);
    let (mut vmm, _u) = make(Plant::None);
    let (end, _) = run(&mut vmm, &mut Mini::new(vec![]), start(), 10);
    assert_eq!(end, RunEnd::EntryFailed);
}

#[test]
fn rip_overflow_is_refused_not_wrapped() {
    let (mut vmm, _u) = make(Plant::None);
    let mut ctx = ExitCtx { regs: GuestRegs::default(), rip: u64::MAX - 1, instr_len: 2, rflags: 0x202 };
    assert_eq!(vmm.handle(GuestExit::Cpuid, &mut ctx), synthyrion_vmhost::vmm::Verdict::Stop(StopReason::RipOverflow));
}

#[test]
fn a_reserved_io_qualification_and_an_unhandled_exit_reason_are_refused() {
    let (mut vmm, _u) = make(Plant::None);
    let mut ctx = start();
    ctx.instr_len = 2;
    // size encoding 2 is undefined (SDM Table 27-5); bit 40 is reserved
    assert_eq!(vmm.handle(GuestExit::Io { qualification: 2 }, &mut ctx), synthyrion_vmhost::vmm::Verdict::Stop(StopReason::BadIoQualification));
    assert_eq!(vmm.handle(GuestExit::Io { qualification: 1 << 40 }, &mut ctx), synthyrion_vmhost::vmm::Verdict::Stop(StopReason::BadIoQualification));
    assert_eq!(vmm.handle(GuestExit::Other { reason: 48 }, &mut ctx), synthyrion_vmhost::vmm::Verdict::Stop(StopReason::UnhandledExit(48)));
}

#[test]
fn the_port_bus_refuses_an_overlap_an_empty_range_and_a_range_past_the_top() {
    let mut bus = PortBus::new();
    bus.register(COM1, COM1_PORTS, Box::new(Uart16550::new(COM1))).unwrap();
    assert_eq!(bus.register(COM1 + 7, 2, Box::new(Uart16550::new(COM1 + 7))).err(), Some(BusError::Overlap));
    assert_eq!(bus.register(0x100, 0, Box::new(Uart16550::new(0x100))).err(), Some(BusError::BadRange));
    assert_eq!(bus.register(0xFFFF, 2, Box::new(Uart16550::new(0xFFFF))).err(), Some(BusError::BadRange));
    bus.register(0x2F8, COM1_PORTS, Box::new(Uart16550::new(0x2F8))).unwrap();
}

#[test]
fn the_uart_divisor_latch_scratch_and_receive_paths() {
    let mut u = Uart16550::new(COM1);
    u.port_write(COM1 + 3, 1, 0x83); // DLAB on, 8N1
    u.port_write(COM1, 1, 0x34);
    u.port_write(COM1 + 1, 1, 0x12);
    assert_eq!((u.port_read(COM1, 1), u.port_read(COM1 + 1, 1)), (0x34, 0x12), "the divisor latch, not THR/IER");
    assert!(u.output().is_empty(), "a write to the latch is not transmitted data");
    u.port_write(COM1 + 3, 1, 0x03); // DLAB off
    u.port_write(COM1 + 7, 1, 0xA5);
    assert_eq!(u.port_read(COM1 + 7, 1), 0xA5);
    assert_eq!(u.port_read(COM1 + 5, 1) & 1, 0, "no data ready");
    u.push_input(b'k');
    assert_eq!(u.port_read(COM1 + 5, 1) & 1, 1, "data ready");
    assert_eq!(u.port_read(COM1, 1), u32::from(b'k'));
    assert_eq!(u.port_read(COM1 + 5, 1) & 1, 0);
    assert_eq!(u.port_read(COM1 + 2, 1), 1, "IIR: no interrupt pending");
}

#[test]
fn guest_ram_refuses_what_is_outside_it_and_what_overflows() {
    let mut m = FlatRam::new(RAM_BASE, 0x1000);
    assert!(m.write(RAM_BASE + 0xFF8, &[1; 8]).is_ok());
    assert!(m.write(RAM_BASE + 0xFF9, &[1; 8]).is_err(), "one byte past the end");
    assert!(m.write(RAM_BASE - 1, &[1]).is_err(), "below the base");
    assert!(m.write(u64::MAX, &[1; 2]).is_err(), "address overflow");
    let mut b = [0u8; 8];
    assert!(m.read(RAM_BASE + 0xFF8, &mut b).is_ok() && b == [1; 8]);
}

/// PLANTS: each broken VMM must be convicted by the scenario (or its named test), so the scenario is known to be able to fail.
#[test]
fn plants_are_convicted() {
    for (plant, why) in [
        (Plant::NoRipAdvance, "the guest re-executes the emulated instruction and never halts"),
        (Plant::CpuidLeaksHost, "CPUID leaf 7 leaks a host value"),
        (Plant::UnclaimedReadsZero, "an unclaimed read does not return all ones"),
        (Plant::WildGpaMaps, "a wild guest address is backed with a page"),
        (Plant::StringIoAccepted, "string I/O is accepted"),
    ] {
        let r = match plant {
            Plant::WildGpaMaps => {
                let (mut v, _u) = make(plant);
                let wild = RAM_BASE + RAM_LEN + 0x1000;
                match run(&mut v, &mut Mini::new(vec![Op::Touch(wild), Op::Hlt]), start(), 10).0 {
                    RunEnd::Stopped(StopReason::WildGpa(_)) => Ok(()),
                    other => Err(format!("{other:?}")),
                }
            }
            Plant::UnclaimedReadsZero => {
                let (mut v, _u) = make(plant);
                match run(&mut v, &mut Mini::new(vec![Op::Mov(0), Op::InAl(0x9999), Op::Hlt]), start(), 10) {
                    (RunEnd::Halted, c) if c.regs.rax == 0xFF => Ok(()),
                    other => Err(format!("{other:?}")),
                }
            }
            Plant::StringIoAccepted => {
                let (mut v, _u) = make(plant);
                match run(&mut v, &mut Mini::new(vec![Op::StringOut(0x3F8), Op::Hlt]), start(), 10).0 {
                    RunEnd::Stopped(StopReason::StringIo) => Ok(()),
                    other => Err(format!("{other:?}")),
                }
            }
            _ => scenario(plant),
        };
        assert!(r.is_err(), "PLANT {plant:?} ({why}) was NOT convicted");
    }
}

/// MSRs: a write is read back (EDX:EAX <-> the 64-bit value), EFER reads as long-mode-active, an unknown MSR reads 0 and is named (a write to one is named too), and the instruction is skipped.
#[test]
fn rdmsr_and_wrmsr_round_trip_and_unknown_msrs_are_named() {
    use synthyrion_vmhost::vmm::{Verdict, MSR_EFER};
    let (mut vmm, _u) = make(Plant::None);
    let mut ctx = ExitCtx { regs: GuestRegs::default(), rip: 0x1000, instr_len: 2, rflags: 0x202 };
    ctx.regs.rcx = 0x277; // IA32_PAT
    ctx.regs.rdx = 0x0007_0406;
    ctx.regs.rax = 0x0007_0406;
    assert_eq!(vmm.handle(GuestExit::Msr { write: true }, &mut ctx), Verdict::Resume);
    assert_eq!(ctx.rip, 0x1002);
    ctx.regs.rax = 0;
    ctx.regs.rdx = 0;
    assert_eq!(vmm.handle(GuestExit::Msr { write: false }, &mut ctx), Verdict::Resume);
    assert_eq!((ctx.regs.rdx, ctx.regs.rax), (0x0007_0406, 0x0007_0406));
    ctx.regs.rcx = u64::from(MSR_EFER);
    vmm.handle(GuestExit::Msr { write: false }, &mut ctx);
    assert_eq!(ctx.regs.rax & 0x501, 0x501, "EFER: SCE, LME, LMA");
    ctx.regs.rcx = 0xDEAD;
    vmm.handle(GuestExit::Msr { write: false }, &mut ctx);
    assert_eq!((ctx.regs.rax, ctx.regs.rdx, vmm.unknown_msr_reads, vmm.unknown_msrs.clone()), (0, 0, 1, vec![0x277, 0xDEAD]));
    // PLANT: a VMM whose RDMSR always reads 0 is convicted by the round trip above
    let (mut bad, _u) = make(Plant::MsrReadsZero);
    let mut c = ExitCtx { regs: GuestRegs::default(), rip: 0, instr_len: 2, rflags: 0x202 };
    c.regs.rcx = 0x277;
    c.regs.rax = 0x1234;
    bad.handle(GuestExit::Msr { write: true }, &mut c);
    c.regs.rax = 0;
    bad.handle(GuestExit::Msr { write: false }, &mut c);
    assert_ne!(c.regs.rax, 0x1234, "the planted VMM loses the value the guest wrote");
}

/// The generic 64-bit CPU an OS runs on: long mode, NX, SYSCALL and the paging features, no APIC and no VMX, the hypervisor signature; unlisted leaves read zero.
#[test]
fn the_generic_64bit_cpu_model_tells_a_guest_what_an_os_needs_and_nothing_else() {
    use synthyrion_vmhost::vmm::{cpuid_for, CpuModel};
    let m = CpuModel::Generic64;
    let l0 = cpuid_for(m, 0, 0);
    assert_eq!([l0[1].to_le_bytes(), l0[3].to_le_bytes(), l0[2].to_le_bytes()].concat(), b"GenuineIntel");
    let l1 = cpuid_for(m, 1, 0);
    for bit in [0, 3, 4, 5, 6, 8, 13, 15, 16, 24, 25, 26] {
        assert!(l1[3] & (1 << bit) != 0, "CPUID.1:EDX bit {bit}");
    }
    assert_eq!(l1[3] & (1 << 9), 0, "no local APIC (the guest must not touch an APIC page nobody serves)");
    assert_eq!(l1[2] & (1 << 5), 0, "no VMX");
    assert_ne!(l1[2] & (1 << 31), 0, "the hypervisor bit");
    let e1 = cpuid_for(m, 0x8000_0001, 0);
    assert!(e1[3] & (1 << 29) != 0 && e1[3] & (1 << 20) != 0 && e1[3] & (1 << 11) != 0, "long mode, NX, SYSCALL");
    assert_eq!(cpuid_for(m, 7, 0), [0; 4]);
    assert_eq!(cpuid_for(m, 0x1234_5678, 0), [0; 4]);
    assert_eq!(cpuid_for(CpuModel::Minimal, 1, 0), hypervisor::runloop::cpuid_policy(1, 0), "the minimal policy is unchanged");
    // a VMM built with the model answers CPUID with it
    let (v, _u) = make(Plant::None);
    let mut vmm = v.with_cpu(CpuModel::Generic64);
    let mut ctx = ExitCtx { regs: GuestRegs { rax: 0x8000_0001, ..GuestRegs::default() }, rip: 0, instr_len: 2, rflags: 0x202 };
    vmm.handle(GuestExit::Cpuid, &mut ctx);
    assert_eq!(ctx.regs.rdx as u32, e1[3]);
}

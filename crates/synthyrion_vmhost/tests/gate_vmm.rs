// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U8 unit 3a evidence (HOST tests): the user-level VMM drives a guest through the REAL kernel gate and nothing else. `GateVcpu` holds only cptrs; every kernel interaction is one
//! `Kernel::kernel_gate` call (selectors 35, 37, 75-78, 129, 132), the VMM's records live in its own scratch memory, and the unmodified `run::run` loop with `Vmm` serves a scripted guest:
//! CPUID, two port writes to the UART, an unmapped guest page backed by a frame the VMM holds (guest W+X through the named right), and a HLT with interrupts off that ends the run.
//! The "arch layer" is scripted by the harness (it enters the VCPU and reports each scripted exit exactly as `synthyrion_hal` would). HOST strength: no ring 3 and no VT-x here.
//! Plants (`plants_convict`): the adapter never writes the registers back; it answers every fault with "stop"; it maps guest pages without execute.

#![allow(deprecated)]

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_vmhost::bus::{PortBus, PortDevice};
use synthyrion_vmhost::gatevmm::{GateFailure, GateVcpu, GuestRam, Plant, Slots, Sys};
use synthyrion_vmhost::mem::GuestMemory;
use synthyrion_vmhost::run::{run, RunEnd};
use synthyrion_vmhost::uart::{Uart16550, COM1, COM1_PORTS};
use synthyrion_vmhost::vmm::{ExitCtx, Vmm};
use hypervisor::runloop::GuestRegs;
use microkernel::{ExitInfo, GateCall, Kernel, RetypeKind, UserMem, VcpuPoll, VcpuRegs};
use std::collections::VecDeque;
use std::sync::{Arc, Mutex};

struct Mem {
    base: u64,
    bytes: Vec<u8>,
}
impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base) else { return false };
        match self.bytes.get(off as usize..(off as usize).saturating_add(out.len())) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base) else { return false };
        match self.bytes.get_mut(off as usize..(off as usize).saturating_add(data.len())) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

const D: u64 = 4;
const S_VCPU: u64 = 4;
const S_EPT: u64 = 5;
const S_EP: u64 = 6;
const S_FRAME0: u64 = 7; // frames in slots 7, 8, 9
const SCRATCH: u64 = 0x1800;
const S_TASK: u64 = 3; // the VMM's Task capability for its own address space
const RAM_VA: u64 = 0x6000_0000; // where the VMM views the guest's RAM
const RAM_BYTES: usize = 0x4000;

/// One scripted exit: the exit and the value of RAX the "guest" has at it.
struct Step {
    exit: ExitInfo,
    rax: u64,
    rflags: u64,
}

fn io_out(port: u16, byte: u8) -> Step {
    Step { exit: ExitInfo { reason: 30, qualification: u64::from(port) << 16, instr_len: 1, ..ExitInfo::default() }, rax: u64::from(byte), rflags: 0x202 }
}

fn script() -> VecDeque<Step> {
    VecDeque::from(vec![
        Step { exit: ExitInfo { reason: 10, instr_len: 2, ..ExitInfo::default() }, rax: 0, rflags: 0x202 },
        io_out(0x3F8, b'H'),
        io_out(0x3F8, b'i'),
        // a write to an unmapped guest page: the VMM must back it
        Step { exit: ExitInfo { reason: 48, qualification: hypervisor::EPTQ_ACCESS_WRITE, gpa: 0x5000, instr_len: 3, ..ExitInfo::default() }, rax: 0, rflags: 0x202 },
        // the final HLT with interrupts off
        Step { exit: ExitInfo { reason: 12, instr_len: 1, ..ExitInfo::default() }, rax: 0, rflags: 0x002 },
    ])
}

struct Harness {
    k: Kernel,
    vmm_task: u64,
    mem: Mem,
    vid: u64,
    vcpu: synthyrion_capauth::SealedCap,
    script: VecDeque<Step>,
    ept: synthyrion_capauth::SealedCap,
    frames: Vec<synthyrion_capauth::SealedCap>,
    /// The guest RAM as the VMM's own memory sees it (addresses from `RAM_VA`).
    ram: Vec<u8>,
}

impl Harness {
    /// The scripted arch layer: if the VCPU is runnable, enter it and report the next scripted exit.
    fn pump(&mut self) {
        // the arch layer observes the answered fault: Waiting -> Runnable (or Stopped when the VMM answered with a non-zero word)
        if self.k.vcpu_poll(self.vid) != VcpuPoll::Runnable {
            return;
        }
        let Some(e) = self.k.vcpu_enter(self.vid) else { return };
        let Some(step) = self.script.pop_front() else { return };
        let mut regs: VcpuRegs = e.regs;
        regs.gp[0] = step.rax;
        regs.rflags = step.rflags;
        let mut exit = step.exit;
        exit.rip = regs.rip;
        let _ = self.k.vcpu_exited(self.vid, exit, regs);
    }
}

impl Sys for Harness {
    fn call(&mut self, selector: u64, cptr: u64, depth: u64, args: [u64; 4]) -> (u64, u64) {
        let t = self.vmm_task;
        let r = self.k.kernel_gate(t, GateCall { selector, cptr, depth, args }, &mut self.mem);
        // the guest runs on the arch layer's schedule: after the VMM started it or answered a fault, the next exit arrives
        if (selector == 78 || selector == 35) && r.status == 0 {
            self.pump();
        }
        (r.status, r.value)
    }
    fn put(&mut self, addr: u64, bytes: &[u8]) -> bool {
        if let Some(off) = addr.checked_sub(RAM_VA) {
            let off = off as usize;
            return match self.ram.get_mut(off..off.saturating_add(bytes.len())) {
                Some(s) => {
                    s.copy_from_slice(bytes);
                    true
                }
                None => false,
            };
        }
        self.mem.write(addr, bytes)
    }
    fn get(&self, addr: u64, out: &mut [u8]) -> bool {
        if let Some(off) = addr.checked_sub(RAM_VA) {
            let off = off as usize;
            return match self.ram.get(off..off.saturating_add(out.len())) {
                Some(s) => {
                    out.copy_from_slice(s);
                    true
                }
                None => false,
            };
        }
        self.mem.read(addr, out)
    }
}

fn harness(frames: usize) -> (Harness, Vec<u64>) {
    let mut k = Kernel::with_secret(*b"synt.vmhost.gate.vmm.host.test.1synt.vmhost.gate.vmm.host.test.1");
    let sp = k.sealed_spawn_cap(Rights::WRITE);
    let vmm_task = k.spawn_authorized(&sp, true, 1).expect("a parked task for the VMM");
    let guest_task = k.spawn();
    let win = |p: u64| microkernel::Window { partition: p, ticks: 1 };
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_partition_schedule_sealed(&sched, vec![win(0x1000), win(0xA000_0000)]), synthyrion_abi::SysResult::Ok(2));
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    assert_eq!(k.place_authorized(&sb, vmm_task, 0xA000_0000), Ok(true));
    let ut = k.create_root_untyped(64).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).expect("root cnode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let hv = k.sealed_hv_cap(Rights::WRITE.union(Rights::GRANT));
    let ept = k.ept_create_guest(&hv).expect("a guest-RAM EPT");
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(guest_task, Rights::WRITE), &k.sealed_endpoint_cap(vmm_task, Rights::WRITE)), synthyrion_abi::SysResult::Ok(0));
    let vcpu = k.vcpu_create(&hv, &ept, &k.sealed_task_cap(guest_task, Rights::WRITE)).expect("a vcpu");
    let vid = vcpu.object();
    k.vcpu_set_regs(&vcpu, VcpuRegs { rip: 0x1000, rsp: 0x8000, rflags: 2, gp: [0; 15] }).expect("regs");
    let rw = Rights::READ.union(Rights::WRITE);
    k.cnode_install_initial(&auth, &root, S_VCPU as usize, ObjKind::Task, vid, rw, 0).expect("vcpu slot");
    k.cnode_install_initial(&auth, &root, S_EPT as usize, ObjKind::Memory, ept.object(), rw.union(Rights::MAP).union(Rights::GRANT).union(Rights::EXECUTE), 0).expect("ept slot");
    k.cnode_install_initial(&auth, &root, S_EP as usize, ObjKind::Endpoint, vmm_task, rw, 0).expect("endpoint slot");
    k.cnode_install_initial(&auth, &root, S_TASK as usize, ObjKind::Task, vmm_task, rw.union(Rights::GRANT), 0).expect("task slot");
    // an anchor page so the VMM's address space exists
    let anchor = k.retype(&ut, RetypeKind::Frame, 1).expect("anchor").remove(0);
    assert_eq!(k.map_frame(vmm_task, &anchor, 0x7FFF_0000, true, false, None), Ok(()));
    let mut cptrs = Vec::new();
    let mut sealed = Vec::new();
    for i in 0..frames {
        let f = k.retype(&ut, RetypeKind::Frame, 1).expect("frame").remove(0);
        let slot = S_FRAME0 + i as u64;
        k.cnode_install_initial(&auth, &root, slot as usize, ObjKind::Memory, f.object(), rw.union(Rights::MAP), 0).expect("frame slot");
        cptrs.push(slot);
        sealed.push(f);
    }
    assert_eq!(k.set_task_cspace(&auth, vmm_task, &root), Ok(()));
    (Harness { k, vmm_task, mem: Mem { base: 0x1000, bytes: vec![0; 4096] }, vid, vcpu, script: script(), ept, frames: sealed, ram: vec![0; RAM_BYTES] }, cptrs)
}

struct SharedUart(Arc<Mutex<Uart16550>>);
impl PortDevice for SharedUart {
    fn port_read(&mut self, port: u16, size: u8) -> u32 {
        self.0.lock().unwrap().port_read(port, size)
    }
    fn port_write(&mut self, port: u16, size: u8, value: u32) {
        self.0.lock().unwrap().port_write(port, size, value)
    }
}

fn vmm() -> (Vmm, Arc<Mutex<Uart16550>>) {
    let uart = Arc::new(Mutex::new(Uart16550::new(COM1)));
    let mut bus = PortBus::new();
    bus.register(COM1, COM1_PORTS, Box::new(SharedUart(uart.clone()))).unwrap();
    (Vmm::new(bus, 0, 0x100_0000), uart)
}

/// Run the whole scenario; returns (how the run ended, the UART output, the failure the adapter recorded, pages mapped, the harness for inspection).
fn scenario(plant: Plant, frames: usize) -> (RunEnd, Vec<u8>, Option<GateFailure>, u64, Harness) {
    let (h, cptrs) = harness(frames);
    let slots = Slots { depth: D, vcpu: S_VCPU, ept: S_EPT, endpoint: S_EP };
    let mut gate = GateVcpu::new(h, slots, SCRATCH, cptrs).with_plant(plant);
    let (mut vmm, uart) = vmm();
    let start = ExitCtx { regs: GuestRegs::default(), rip: 0x1000, instr_len: 0, rflags: 2 };
    let (end, _) = run(&mut vmm, &mut gate, start, 100);
    let out = uart.lock().unwrap().output().to_vec();
    let (fail, mapped) = (gate.failure, gate.pages_mapped);
    let h = std::mem::replace(gate.sys_mut(), harness(0).0);
    (end, out, fail, mapped, h)
}

#[test]
fn the_unmodified_run_loop_drives_a_guest_through_the_kernel_gate_alone() {
    let (end, out, fail, mapped, h) = scenario(Plant::None, 8);
    assert_eq!(end, RunEnd::Halted, "failure: {fail:?}");
    assert_eq!(out, b"Hi", "the two port writes reached the UART in order");
    assert_eq!(mapped, 1, "exactly one page was backed");
    // the page the VMM backed is in the guest's EPT, writable AND executable (the named right on the EPT capability)
    assert!(h.k.ept_access(&h.ept, 0x5000, hypervisor::Access::Write).is_ok());
    assert!(h.k.ept_access(&h.ept, 0x5000, hypervisor::Access::Execute).is_ok());
    // what the VMM computed reached the VCPU: RIP advanced over CPUID (2), and two OUTs (1 each); the EPT violation re-executes its instruction and the HLT ends the run without advancing
    assert_eq!(h.k.vcpu_regs(&h.vcpu).expect("regs").rip, 0x1004, "the register image was written back");
    // the VMM never touched the guest page's neighbour
    assert!(h.k.ept_access(&h.ept, 0x6000, hypervisor::Access::Read).is_err());
}

#[test]
fn a_vmm_without_frames_cannot_back_a_page_and_the_run_ends_by_name() {
    let (end, _, _, mapped, _) = scenario(Plant::None, 0);
    assert_eq!(end, RunEnd::OutOfFrames);
    assert_eq!(mapped, 0);
}

#[test]
fn a_gate_refusal_ends_the_run_and_is_recorded_with_its_selector_and_status() {
    // a VMM whose endpoint slot names nothing: the receive is refused (LOOKUP), the adapter stops and says why
    let (h, cptrs) = harness(1);
    let slots = Slots { depth: D, vcpu: S_VCPU, ept: S_EPT, endpoint: 13 };
    let mut gate = GateVcpu::new(h, slots, SCRATCH, cptrs);
    let (mut vmm, _) = vmm();
    let start = ExitCtx { regs: GuestRegs::default(), rip: 0x1000, instr_len: 0, rflags: 2 };
    let (end, _) = run(&mut vmm, &mut gate, start, 100);
    assert_eq!(end, RunEnd::EntryFailed);
    assert!(matches!(gate.failure, Some(GateFailure::Call { selector: 37, status }) if status != 0));
}

#[test]
fn plants_convict() {
    // SkipSetRegs: the registers the VMM computed are lost; the CPUID answer never reaches the guest, which the harness sees as RAX still being the scripted 0 AND the
    // adapter stopping short of the UART output because every later step was fed the stale image -- here: the output is not "Hi" or the run does not halt cleanly
    let (_, _, _, _, h) = scenario(Plant::SkipSetRegs, 8);
    assert_ne!(h.k.vcpu_regs(&h.vcpu).expect("regs").rip, 0x1004, "SkipSetRegs must be convicted: the clean test's RIP assertion fails");
    // ReplyStops: the first fault is answered with "stop"
    let (end, out, ..) = scenario(Plant::ReplyStops, 8);
    assert!(!(end == RunEnd::Halted && out == b"Hi"), "ReplyStops must be convicted");
    // NoExecPerm: the page is mapped without execute, the execute access in the clean test fails
    let (end, _, _, _, h) = scenario(Plant::NoExecPerm, 8);
    assert_eq!(end, RunEnd::Halted);
    assert!(h.k.ept_access(&h.ept, 0x5000, hypervisor::Access::Execute).is_err(), "the planted adapter maps without execute: the clean test's execute assertion convicts it");
}

/// **3b: the VMM gives the guest RAM frames and keeps a view of the very same frames, with gate calls alone.** `map_ram` maps each frame into the VMM's own space (row 87) and into the guest's EPT
/// (row 132, W+X by the named right); the guest's address translates to the frame's host address; `GuestRam` reads and writes guest memory at `va_base + gpa` and refuses every range outside it.
#[test]
fn map_ram_gives_the_guest_the_frames_the_vmm_views_and_guest_ram_is_bounded() {
    let (h, cptrs) = harness(3);
    let slots = Slots { depth: D, vcpu: S_VCPU, ept: S_EPT, endpoint: S_EP };
    let mut gate = GateVcpu::new(h, slots, SCRATCH, cptrs.clone());
    for (i, f) in cptrs.iter().enumerate() {
        let off = 0x1000 * i as u64;
        assert!(gate.map_ram(*f, off, RAM_VA + off, S_TASK), "frame {i}: failure {:?}", gate.failure);
    }
    // the guest's pages are the frames the VMM holds
    for (i, f) in gate.sys().frames.iter().enumerate() {
        let host = gate.sys().k.retyped_frame_phys(f).expect("frame phys");
        assert_eq!(gate.sys().k.ept_access(&gate.sys().ept, 0x1000 * i as u64 + 0x10, hypervisor::Access::Execute), Ok(host + 0x10), "guest page {i} is frame {i}, executable (W+X by the named right)");
    }
    // the VMM's view: stores through GuestRam, loads back, and the bounds
    let len = 0x3000u64;
    let mut ram = GuestRam::new(gate.sys_mut(), RAM_VA, len);
    ram.write(0x10, b"hello").expect("a write inside");
    ram.write(0x2FFB, b"edge!").expect("a write ending exactly at the end");
    let mut b = [0u8; 5];
    ram.read(0x10, &mut b).expect("a read");
    assert_eq!(&b, b"hello");
    assert!(ram.write(0x2FFC, b"edge!").is_err(), "one byte past the end");
    assert!(ram.read(u64::MAX - 2, &mut b).is_err(), "an address that overflows when the length is added");
    assert!(ram.read(len, &mut b).is_err(), "starting at the end");
}

/// **All or nothing.** The guest page is already mapped, so the EPT half is refused; the VMM's own mapping of the frame is taken back (row 92), and the same frame can then be mapped at the same
/// VMM address again. Plant `NoRollback` (the VMM keeps a view of a frame the guest does not have) -> RED.
fn rollback_scenario(plant: Plant) -> Result<(), String> {
    let (h, cptrs) = harness(2);
    let slots = Slots { depth: D, vcpu: S_VCPU, ept: S_EPT, endpoint: S_EP };
    let mut gate = GateVcpu::new(h, slots, SCRATCH, cptrs.clone()).with_plant(plant);
    if !gate.map_ram(cptrs[0], 0x0, RAM_VA, S_TASK) {
        return Err("first mapping refused".into());
    }
    // frame 1 at the same guest address: the EPT half is ALREADY_MAPPED
    if gate.map_ram(cptrs[1], 0x0, RAM_VA + 0x1000, S_TASK) {
        return Err("a second frame at an occupied guest page was accepted".into());
    }
    // the VMM's mapping of frame 1 must be gone: mapping it again at the same VMM address works
    if !gate.map_ram(cptrs[1], 0x1000, RAM_VA + 0x1000, S_TASK) {
        return Err("the refused mapping left the VMM's view of the frame behind".into());
    }
    Ok(())
}

#[test]
fn a_refused_guest_mapping_leaves_no_vmm_view_behind() {
    rollback_scenario(Plant::None).unwrap();
}

#[test]
fn ram_plants_convict() {
    assert!(rollback_scenario(Plant::NoRollback).is_err(), "NoRollback must be convicted");
}

/// **The frame for guest page n is frame n.** The scripted guest faults on a write at 0x5000 (page 5): the page the VMM backs must be the frame it holds for page number 5, not whichever frame was
/// left. Plant `PopOrder` (the last frame) -> RED.
#[test]
fn the_guest_page_is_backed_by_the_frame_of_that_page_number() {
    let (_, _, _, _, h) = scenario(Plant::None, 8);
    let host = h.k.retyped_frame_phys(&h.frames[5]).expect("frame 5 phys");
    assert_eq!(h.k.ept_access(&h.ept, 0x5000, hypervisor::Access::Write), Ok(host), "guest page 5 is frame 5");
    let (_, _, _, _, p) = scenario(Plant::PopOrder, 8);
    let host5 = p.k.retyped_frame_phys(&p.frames[5]).expect("frame 5 phys");
    assert_ne!(p.k.ept_access(&p.ept, 0x5000, hypervisor::Access::Write), Ok(host5), "the planted adapter backed page 5 with another frame: the assertion above convicts it");
}

/// **The delta between the arena's model addresses and real memory is one number, and only for frames in sequence.**
#[test]
fn the_real_minus_model_delta_needs_consecutive_frames() {
    use synthyrion_vmhost::gatevmm::consecutive_delta;
    let model = [0x1000_0000u64, 0x1000_1000, 0x1000_2000];
    assert_eq!(consecutive_delta(&model, 4096, 0x0030_0000, false), Some(0x0030_0000_i128 - 0x1000_0000_i128));
    assert_eq!(consecutive_delta(&[0x1000_0000, 0x1000_2000], 4096, 0x0030_0000, false), None, "a gap");
    assert_eq!(consecutive_delta(&[], 4096, 0x0030_0000, false), None, "nothing");
    assert_eq!(consecutive_delta(&[u64::MAX - 4095, 0], 4096, 0, false), None, "the sequence overflows");
    assert!(consecutive_delta(&[0x1000_0000, 0x1000_2000], 4096, 0x0030_0000, true).is_some(), "the plant knob accepts the gap: the line above convicts it");
}

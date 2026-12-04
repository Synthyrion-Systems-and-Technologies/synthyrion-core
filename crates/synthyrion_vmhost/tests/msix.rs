// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a (b4) HOST tests: MSI-X for the modern virtio-pci functions -- the capability in configuration space, memory BAR 1 with the vector table and the pending-bit array,
//! the virtio vector registers (config and per-queue), the masks (per vector and per function), and the message landing in the local APIC. Driven the way a guest drives it:
//! configuration ports, port I/O to the virtio BAR, and EPT violations on the table page with the faulting instruction supplied (see `tests/apic_mmio.rs`).
//! HOST strength; the Linux-uses-MSI-X run is separate VM evidence. Every property has a PLANT that the same assertion must convict: see `plants_convict`.

mod common;

use synthyrion_vmhost::mem::GuestMemory;
use synthyrion_vmhost::msix::{Msix, MsixPlant, BAR_SIZE, PBA_OFF};
use synthyrion_vmhost::pci::PciPlant;
use synthyrion_vmhost::virtio_console::VirtioConsole;
use synthyrion_vmhost::virtio_modern::{ModernPlant, VirtioPciModern, ISR_OFF, NO_VECTOR};
use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, Verdict};
use common::modern::*;
use common::{qual, Ring, Rig, Shared, BAR, MSIX_BAR};
use hypervisor::runloop::GuestRegs;
use std::cell::RefCell;
use std::rc::Rc;

type Con = Shared<VirtioPciModern<VirtioConsole>>;

const LAPIC: u64 = 0xFEE0_0000;
const NVEC: u16 = 3; // configuration + the console's two queues
const BUF: u64 = 0x2000;
const QVEC: u16 = 0x1A; // queue_msix_vector (BAR 0 offset)
const CFGVEC: u16 = 0x10; // config_msix_vector

fn rig_with(dev: VirtioPciModern<VirtioConsole>, msix: Msix, plant: PciPlant) -> (Rig, Con) {
    let dev = dev.with_msix(NVEC);
    let (ident, caps) = dev.ident(10);
    let dev = Rc::new(RefCell::new(dev));
    (Rig::new_msix(ident, caps, msix, plant, Box::new(dev.clone())), dev)
}

fn rig() -> (Rig, Con) {
    rig_with(VirtioPciModern::new(VirtioConsole::new()), Msix::new(NVEC).unwrap(), PciPlant::None)
}

fn ctx(rax: u64) -> ExitCtx {
    ExitCtx { regs: GuestRegs { rax, ..GuestRegs::default() }, rip: 0xFFFF_FFFF_8100_0000, instr_len: 0x3F, rflags: 0x200 }
}

/// `mov [mem], eax` (89 06) at `gpa`.
fn store(r: &mut Rig, gpa: u64, val: u32) -> Verdict {
    r.vmm.set_insn(&[0x89, 0x06, 0x90, 0x90]);
    let mut c = ctx(u64::from(val));
    r.vmm.handle(GuestExit::EptViolation { gpa, write: true }, &mut c)
}

/// `mov eax, [mem]` (8B 06) from `gpa`.
fn load(r: &mut Rig, gpa: u64) -> u32 {
    r.vmm.set_insn(&[0x8B, 0x06, 0x90]);
    let mut c = ctx(0);
    assert_eq!(r.vmm.handle(GuestExit::EptViolation { gpa, write: false }, &mut c), Verdict::Resume);
    c.regs.rax as u32
}

fn entry(v: u64) -> u64 {
    u64::from(MSIX_BAR) + 16 * v
}

/// Program table entry `v`: message to the local APIC (destination 0) with `data`; `masked` sets the vector-control mask bit.
fn program(r: &mut Rig, v: u64, data: u32, masked: bool) {
    assert_eq!(store(r, entry(v), LAPIC as u32), Verdict::Resume);
    assert_eq!(store(r, entry(v) + 4, 0), Verdict::Resume);
    assert_eq!(store(r, entry(v) + 8, data), Verdict::Resume);
    assert_eq!(store(r, entry(v) + 12, u32::from(masked)), Verdict::Resume);
}

/// The configuration-space offset of capability `id`, walking the chain from the Capabilities Pointer like a guest.
fn find_cap(r: &mut Rig, id: u8) -> Option<u32> {
    let mut at = r.cfg_read(0x34) & 0xFF;
    for _ in 0..48 {
        if at == 0 {
            return None;
        }
        let dw = r.cfg_read(at & !3);
        if (dw & 0xFF) as u8 == id {
            return Some(at);
        }
        at = (dw >> 8) & 0xFF;
    }
    None
}

/// Enable memory space, software-enable the local APIC and MSI-X (function mask off).
fn enable(r: &mut Rig, cap: u32) {
    r.cfg_write(0x04, 0x0007);
    assert_eq!(store(r, LAPIC + 0xF0, 0x1FF), Verdict::Resume);
    r.cfg_write(cap, 0x8000_0000);
}

/// Assign queue `q` the vector `v` and read it back.
fn assign(r: &mut Rig, q: u32, v: u16) -> u16 {
    r.reg_out(QSEL, 2, q);
    r.reg_out(QVEC, 2, u32::from(v));
    r.reg_in(QVEC, 2) as u16
}

/// Notify queue `q` WITHOUT the rig's own service call, then service once and return how many interrupt lines were raised (and messages sent) by that service.
fn notify_counting(r: &mut Rig, q: u32) -> usize {
    let mut c = ctx(u64::from(q));
    let port = BAR + 0x60 + 4 * q as u16;
    assert_eq!(r.vmm.handle(GuestExit::Io { qualification: qual(port, 2, false) }, &mut c), Verdict::Resume);
    r.vmm.service(&mut r.ram)
}

fn pending_vector(r: &Rig) -> Option<u8> {
    r.vmm.apic().and_then(|a| a.lapic.peek())
}

fn transmit(r: &mut Rig, tx: &mut Ring) {
    r.ram.write(BUF, b"x").unwrap();
    tx.offer(&mut r.ram, &[(BUF, 1, false)]);
    notify(r, 1);
}

// ---- configuration space and the table page ----

#[test]
fn the_msix_capability_is_chained_after_the_virtio_ones_and_describes_the_table_page() {
    let (mut r, _d) = rig();
    assert_ne!(r.cfg_read(0x04) >> 16 & 0x10, 0, "the capability-list status bit");
    let cap = find_cap(&mut r, 0x11).expect("the MSI-X capability is on the chain");
    assert!(cap >= 0x40 + 4 * 16, "after the four 16-byte virtio capabilities (found at {cap:#x})");
    // reachable through the chain AND the virtio ones are still reachable
    assert_eq!(find_cap(&mut r, 0x09).map(|_| ()), Some(()), "the vendor-specific virtio capabilities are still on the chain");
    let ctrl = r.cfg_read(cap) >> 16;
    assert_eq!(ctrl & 0x7FF, u32::from(NVEC - 1), "table size is N-1");
    assert_eq!(ctrl >> 14, 0, "disabled and not function-masked at reset");
    assert_eq!(r.cfg_read(cap + 4), 1, "table at offset 0 of BAR 1");
    assert_eq!(r.cfg_read(cap + 8), PBA_OFF | 1, "pending bits at 0x800 of BAR 1");
    assert_eq!(r.cfg_read(cap) & 0xFF00, 0, "the last capability on the chain");
    // BAR 1: a 4 KiB memory BAR, sized the usual way
    assert_eq!(r.cfg_read(0x14), MSIX_BAR);
    r.cfg_write(0x14, 0xFFFF_FFFF);
    assert_eq!(r.cfg_read(0x14), !(BAR_SIZE - 1), "writing all ones reads back the size mask");
    r.cfg_write(0x14, MSIX_BAR);
    assert_eq!(r.cfg_read(0x14), MSIX_BAR);
}

#[test]
fn the_table_page_is_decoded_only_while_memory_space_is_enabled_and_entries_start_masked() {
    let (mut r, _d) = rig();
    assert!(!r.vmm.is_mmio(u64::from(MSIX_BAR)), "memory space is off at reset: not decoded");
    r.cfg_write(0x04, 0x0003);
    assert!(r.vmm.is_mmio(u64::from(MSIX_BAR)));
    assert!(!r.vmm.is_mmio(u64::from(MSIX_BAR) + u64::from(BAR_SIZE)), "one past the page: not ours");
    for v in 0..u64::from(NVEC) {
        assert_eq!(load(&mut r, entry(v) + 12) & 1, 1, "entry {v} starts masked");
    }
    program(&mut r, 1, 0x41, true);
    assert_eq!(load(&mut r, entry(1)), LAPIC as u32);
    assert_eq!(load(&mut r, entry(1) + 8), 0x41);
    // the pending-bit array is read-only
    assert_eq!(store(&mut r, u64::from(MSIX_BAR) + u64::from(PBA_OFF), 0xFF), Verdict::Resume);
    assert_eq!(load(&mut r, u64::from(MSIX_BAR) + u64::from(PBA_OFF)), 0);
    // past the last entry nothing is stored
    assert_eq!(store(&mut r, entry(u64::from(NVEC)), 0xDEAD), Verdict::Resume);
    assert_eq!(load(&mut r, entry(u64::from(NVEC))), 0);
}

// ---- the virtio vector registers ----

#[test]
fn vectors_are_checked_against_the_table_size_and_read_back() {
    let (mut r, _d) = rig();
    assert_eq!(r.reg_in(CFGVEC, 2), u32::from(NO_VECTOR), "no vector at reset");
    r.reg_out(CFGVEC, 2, 0);
    assert_eq!(r.reg_in(CFGVEC, 2), 0);
    r.reg_out(CFGVEC, 2, u32::from(NVEC));
    assert_eq!(r.reg_in(CFGVEC, 2), u32::from(NO_VECTOR), "a vector past the table is refused (reads back NO_VECTOR)");
    assert_eq!(assign(&mut r, 0, 1), 1);
    assert_eq!(assign(&mut r, 1, 2), 2);
    assert_eq!(assign(&mut r, 1, NVEC), NO_VECTOR, "refused");
    assert_eq!(assign(&mut r, 1, NO_VECTOR), NO_VECTOR, "NO_VECTOR is always accepted");
    // a device reset drops every assignment
    assert_eq!(assign(&mut r, 0, 1), 1);
    r.reg_out(STATUS, 1, 0);
    r.reg_out(QSEL, 2, 0);
    assert_eq!(r.reg_in(QVEC, 2), u32::from(NO_VECTOR));
    assert_eq!(r.reg_in(CFGVEC, 2), u32::from(NO_VECTOR));
}

// ---- delivery ----

#[test]
fn a_queue_interrupt_becomes_a_message_in_the_local_apic_and_not_an_intx_line() {
    let (mut r, d) = rig();
    let cap = find_cap(&mut r, 0x11).unwrap();
    enable(&mut r, cap);
    program(&mut r, 1, 0x41, false);
    let (mut q, _) = bring_up(&mut r, ALL);
    assert_eq!(assign(&mut r, 1, 1), 1);
    transmit(&mut r, &mut q[1]);
    assert_eq!(q[1].used_idx(&r.ram), 1);
    assert_eq!(pending_vector(&r), Some(0x41), "the message reached the local APIC");
    assert_eq!(r.reg_in(ISR_OFF as u16, 1), 0, "with a vector assigned the ISR is not used");
    assert_eq!(r.vmm.apic().unwrap().msi_delivered, 1);
    assert_eq!(d.borrow().interrupts_suppressed, 0);
    // a queue with NO vector assigned still uses the ISR / INTx
    let mut rx = q.remove(0);
    d.borrow_mut().backend_mut().push_input(b"y");
    rx.offer(&mut r.ram, &[(0x3000, 4, true)]);
    notify(&mut r, 0);
    assert_eq!(rx.used_idx(&r.ram), 1);
    assert_ne!(r.reg_in(ISR_OFF as u16, 1), 0, "queue 0 has no vector: the ISR bit is set");
}

#[test]
fn a_masked_vector_waits_in_the_pending_bits_and_goes_out_when_unmasked() {
    let (mut r, _d) = rig();
    let cap = find_cap(&mut r, 0x11).unwrap();
    enable(&mut r, cap);
    program(&mut r, 1, 0x42, true); // masked
    let (mut q, _) = bring_up(&mut r, ALL);
    assign(&mut r, 1, 1);
    transmit(&mut r, &mut q[1]);
    assert_eq!(pending_vector(&r), None, "masked: nothing delivered");
    assert_eq!(load(&mut r, u64::from(MSIX_BAR) + u64::from(PBA_OFF)), 1 << 1, "vector 1's pending bit");
    // unmask through the table: the next service delivers it and clears the bit
    assert_eq!(store(&mut r, entry(1) + 12, 0), Verdict::Resume);
    r.vmm.service(&mut r.ram);
    assert_eq!(pending_vector(&r), Some(0x42));
    assert_eq!(load(&mut r, u64::from(MSIX_BAR) + u64::from(PBA_OFF)), 0, "the pending bit clears");
    assert_eq!(r.vmm.apic().unwrap().msi_delivered, 1, "delivered once, not twice");
}

#[test]
fn the_function_mask_holds_every_vector_and_releases_them_together() {
    let (mut r, _d) = rig();
    let cap = find_cap(&mut r, 0x11).unwrap();
    enable(&mut r, cap);
    program(&mut r, 1, 0x43, false);
    let (mut q, _) = bring_up(&mut r, ALL);
    assign(&mut r, 1, 1);
    r.cfg_write(cap, 0xC000_0000); // enable + function mask
    transmit(&mut r, &mut q[1]);
    assert_eq!(pending_vector(&r), None, "function-masked: nothing delivered");
    r.cfg_write(cap, 0x8000_0000); // function mask off
    r.vmm.service(&mut r.ram);
    assert_eq!(pending_vector(&r), Some(0x43));
}

#[test]
fn a_message_outside_the_interrupt_window_is_refused_and_counted() {
    let (mut r, _d) = rig();
    let cap = find_cap(&mut r, 0x11).unwrap();
    enable(&mut r, cap);
    assert_eq!(store(&mut r, entry(1), 0x1000_0000), Verdict::Resume); // a write to RAM, not to the interrupt window
    assert_eq!(store(&mut r, entry(1) + 8, 0x44), Verdict::Resume);
    assert_eq!(store(&mut r, entry(1) + 12, 0), Verdict::Resume);
    let (mut q, _) = bring_up(&mut r, ALL);
    assign(&mut r, 1, 1);
    transmit(&mut r, &mut q[1]);
    assert_eq!(pending_vector(&r), None);
    assert_eq!(r.vmm.apic().unwrap().msi_refused, 1);
    assert_eq!(r.vmm.apic().unwrap().msi_delivered, 0);
}

#[test]
fn with_msix_enabled_the_intx_line_is_off_and_without_it_the_line_works() {
    // a device whose vectors are ignored sets the ISR, so its INTx level rises: with MSI-X enabled the host must not raise the line, with MSI-X off it must
    for (enable_msix, lines) in [(true, 0usize), (false, 1usize)] {
        let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::MsixVectorsIgnored), Msix::new(NVEC).unwrap(), PciPlant::None);
        let cap = find_cap(&mut r, 0x11).unwrap();
        if enable_msix {
            enable(&mut r, cap);
        }
        let (mut q, _) = bring_up(&mut r, ALL);
        assign(&mut r, 1, 1);
        r.ram.write(BUF, b"x").unwrap();
        q[1].offer(&mut r.ram, &[(BUF, 1, false)]);
        assert_eq!(notify_counting(&mut r, 1), lines, "MSI-X enabled = {enable_msix}");
    }
}

// ---- plants ----

#[test]
fn plants_convict() {
    // a masked vector is delivered
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioConsole::new()), Msix::new(NVEC).unwrap().with_plant(MsixPlant::MaskIgnored), PciPlant::None);
    let cap = find_cap(&mut r, 0x11).unwrap();
    enable(&mut r, cap);
    program(&mut r, 1, 0x42, true);
    let (mut q, _) = bring_up(&mut r, ALL);
    assign(&mut r, 1, 1);
    transmit(&mut r, &mut q[1]);
    assert_eq!(pending_vector(&r), Some(0x42), "MaskIgnored must deliver a masked vector");

    // the function mask is ignored
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioConsole::new()), Msix::new(NVEC).unwrap().with_plant(MsixPlant::FunctionMaskIgnored), PciPlant::None);
    let cap = find_cap(&mut r, 0x11).unwrap();
    enable(&mut r, cap);
    program(&mut r, 1, 0x43, false);
    let (mut q, _) = bring_up(&mut r, ALL);
    assign(&mut r, 1, 1);
    r.cfg_write(cap, 0xC000_0000);
    transmit(&mut r, &mut q[1]);
    assert_eq!(pending_vector(&r), Some(0x43), "FunctionMaskIgnored must deliver under the function mask");

    // a held vector is forgotten
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioConsole::new()), Msix::new(NVEC).unwrap().with_plant(MsixPlant::PendingNotKept), PciPlant::None);
    let cap = find_cap(&mut r, 0x11).unwrap();
    enable(&mut r, cap);
    program(&mut r, 1, 0x42, true);
    let (mut q, _) = bring_up(&mut r, ALL);
    assign(&mut r, 1, 1);
    transmit(&mut r, &mut q[1]);
    assert_eq!(store(&mut r, entry(1) + 12, 0), Verdict::Resume);
    r.vmm.service(&mut r.ram);
    assert_eq!(pending_vector(&r), None, "PendingNotKept must lose the held interrupt");

    // entries start unmasked
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioConsole::new()), Msix::new(NVEC).unwrap().with_plant(MsixPlant::EntriesStartUnmasked), PciPlant::None);
    r.cfg_write(0x04, 0x0003);
    assert_eq!(load(&mut r, entry(0) + 12) & 1, 0, "EntriesStartUnmasked must show an unmasked entry at reset");

    // a vector past the table aliases an entry
    let mut m = Msix::new(NVEC).unwrap().with_plant(MsixPlant::NoVectorBound);
    m.cap_write(0, 0xFFFF_FFFF, 0x8000_0000);
    m.bar_write(0, 4, LAPIC as u32);
    m.bar_write(8, 4, 0x45);
    m.bar_write(12, 4, 0);
    assert!(m.fire(NVEC).is_some(), "NoVectorBound must send a message for a vector past the table");
    let mut m = Msix::new(NVEC).unwrap();
    m.cap_write(0, 0xFFFF_FFFF, 0x8000_0000);
    assert!(m.fire(NVEC).is_none(), "the honest table refuses it");

    // the memory BAR is decoded with memory space disabled
    let (r, _d) = rig_with(VirtioPciModern::new(VirtioConsole::new()), Msix::new(NVEC).unwrap(), PciPlant::MmioIgnoresMemoryEnable);
    assert!(r.vmm.is_mmio(u64::from(MSIX_BAR)), "MmioIgnoresMemoryEnable must decode the page with memory space off");

    // the INTx line stays up under MSI-X: a device whose vectors are ignored sets the ISR; the honest host keeps the line off, the planted one raises it
    for (plant, raised) in [(PciPlant::None, 0usize), (PciPlant::IntxNotDisabled, 1usize)] {
        let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::MsixVectorsIgnored), Msix::new(NVEC).unwrap(), plant);
        let cap = find_cap(&mut r, 0x11).unwrap();
        enable(&mut r, cap);
        let (mut q, _) = bring_up(&mut r, ALL);
        assign(&mut r, 1, 1);
        r.ram.write(BUF, b"x").unwrap();
        q[1].offer(&mut r.ram, &[(BUF, 1, false)]);
        assert_eq!(notify_counting(&mut r, 1), raised, "{plant:?}: lines raised under MSI-X");
    }

    // a vector past the table is accepted by the virtio registers
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::MsixVectorUnchecked), Msix::new(NVEC).unwrap(), PciPlant::None);
    assert_ne!(assign(&mut r, 1, NVEC), NO_VECTOR, "MsixVectorUnchecked must accept a vector past the table");

    // the assigned vectors are ignored: the interrupt goes through the ISR although a vector is assigned
    let (mut r, _d) = rig_with(VirtioPciModern::new(VirtioConsole::new()).with_plant(ModernPlant::MsixVectorsIgnored), Msix::new(NVEC).unwrap(), PciPlant::None);
    let cap = find_cap(&mut r, 0x11).unwrap();
    enable(&mut r, cap);
    program(&mut r, 1, 0x41, false);
    let (mut q, _) = bring_up(&mut r, ALL);
    assign(&mut r, 1, 1);
    transmit(&mut r, &mut q[1]);
    assert_eq!(pending_vector(&r), None, "MsixVectorsIgnored must send no message");
    assert_ne!(r.reg_in(ISR_OFF as u16, 1), 0, "and set the ISR instead");
}

#[test]
fn the_evidence_that_the_guest_enabled_msix_survives_the_guest_disabling_it_again() {
    let mut m = Msix::new(2).unwrap();
    assert!(!m.ever_enabled());
    m.cap_write(0, 0xFFFF_FFFF, 0x8000_0000);
    assert!(m.enabled() && m.ever_enabled());
    m.cap_write(0, 0xFFFF_FFFF, 0x0000_0000); // the guest disables MSI-X at shutdown
    assert!(!m.enabled(), "disabled");
    assert!(m.ever_enabled(), "but the scene can still see that it was used");
}

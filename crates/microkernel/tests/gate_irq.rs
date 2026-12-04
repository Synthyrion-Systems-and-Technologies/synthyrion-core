// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DISPATCH-1 (F18 on the gate): `irq_handler_get` (114), `irq_handler_set_notification` (115), `irq_handler_ack` (116), `irq_handler_clear` (117) and `irq_control_revoke` (118) through
//! `Kernel::kernel_gate`, every capability named by a pointer in the CALLER'S OWN CSpace. The root task of a booted kernel holds the IRQControl capability (a boot device naming
//! `IRQ_CONTROL_OBJECT`), exactly as it does on the image. Each test names the plant (a cargo feature, never shipped) that turns it RED:
//! `cargo test -p microkernel --test gate_irq --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::gate_st as st;
use microkernel::{BootDevice, GateCall, Kernel, UserMem, IRQ_CONTROL_OBJECT, MAX_IRQ_LINES};

/// No row here reads or writes the caller's memory.
struct NoMem;

impl UserMem for NoMem {
    fn read(&self, _addr: u64, _out: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, _addr: u64, _data: &[u8]) -> bool {
        false
    }
}

const D: u64 = 6; // the root CNode has 1 << 6 slots
const S_CNODE: u64 = 2; // the root CNode capability (boot slot 2)
const S_UNTYPED: u64 = 5; // the first untyped capability
const S_CONTROL: u64 = 6; // the IRQControl capability: the first slot after the untypeds
const WRITE: u64 = Rights::WRITE.bits() as u64;

struct World {
    k: Kernel,
    root: u64,
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.irq.000001synt.microkernel.gate.irq.000001");
    let rt = k.boot_root_task(&[16], &[BootDevice { object: IRQ_CONTROL_OBJECT, rights: Rights::WRITE }], D as u8).expect("boot");
    assert_eq!(rt.info.first_free, 7, "one untyped (slot 5), the control (slot 6), then free slots from 7");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()), "the root task runs in its own CSpace");
    World { root: rt.info.root_task, k }
}

fn g(w: &mut World, sel: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    gd(w, sel, cptr, D, args)
}

fn gd(w: &mut World, sel: u64, cptr: u64, depth: u64, args: [u64; 4]) -> (u64, u64) {
    let root = w.root;
    let r = w.k.kernel_gate(root, GateCall { selector: sel, cptr, depth, args }, &mut NoMem);
    (r.status, r.value)
}

/// A fresh notification in slot `at` (retype from the boot untyped) and a WRITE-only copy badged `badge` in slot `at + 1`: the signal capability a handler is bound to.
fn notification_with_signal(w: &mut World, at: u64, badge: u64) -> u64 {
    assert_eq!(g(w, 48, S_UNTYPED, [synthyrion_abi::def::RETYPE_KIND_NOTIFICATION_FLAG, 1, S_CNODE, at]), (st::OK, 1));
    assert_eq!(g(w, 62, at + 1, [at, WRITE, badge, 0]).0, st::OK);
    let root = w.root;
    w.k.cs_lookup(root, at, D as u8).ok().flatten().expect("the notification slot").object
}

/// **The control issues one handler per line, and a refusal issues nothing.** `irq_handler_get` through the control installs the handler in the named EMPTY slot; the same line twice, a
/// line out of range, an occupied destination, a handler used as the control and an unresolvable control are each refused with their own status, and after all of them the line is still free.
/// Planted fault `plant_gate_irq_args_swapped` (the arm reads the destination as the line and the line as the destination) -> RED.
#[test]
fn the_control_issues_one_handler_per_line_and_a_refusal_issues_nothing() {
    let mut w = world();
    assert_eq!(g(&mut w, 114, S_CONTROL, [5, 8, 0, 0]), (st::OK, 0), "a handler for line 5 in slot 8");
    assert_eq!(g(&mut w, 114, S_CONTROL, [5, 9, 0, 0]).0, st::INVALID, "one live handler per line");
    assert_eq!(g(&mut w, 114, S_CONTROL, [MAX_IRQ_LINES, 9, 0, 0]).0, st::INVALID, "a line out of range");
    assert_eq!(g(&mut w, 114, S_CONTROL, [7, 8, 0, 0]).0, st::ALREADY_MAPPED, "the destination slot is occupied");
    assert_eq!(g(&mut w, 114, 8, [7, 9, 0, 0]).0, st::DENIED, "a handler is not the control");
    assert_eq!(g(&mut w, 114, 20, [7, 9, 0, 0]).0, st::LOOKUP, "an empty slot names no control");
    assert_eq!(gd(&mut w, 114, S_CONTROL, 0, [7, 9, 0, 0]).0, st::INVALID, "depth 0");
    assert_eq!(gd(&mut w, 114, S_CONTROL, 65, [7, 9, 0, 0]).0, st::INVALID, "depth 65");
    assert_eq!(g(&mut w, 114, S_CONTROL, [7, 9, 0, 0]), (st::OK, 0), "none of the refusals issued line 7");
}

/// **An empty or unresolvable slot is LOOKUP on every handler row, a wrong kind or a missing right is DENIED** (the same refusals every other row gives). Slot 20 is empty; slot 10 is a notification
/// (wrong kind for a handler); slot 13 is a READ-only copy of the handler (no WRITE); slot 14 is an empty signal slot.
/// Planted fault `plant_gate_irq_empty_is_denied` (the arms skip the lookup, so the kernel entries' DENIED shows through) -> RED.
#[test]
fn an_empty_slot_is_lookup_and_a_wrong_kind_or_missing_right_is_denied() {
    let mut w = world();
    assert_eq!(g(&mut w, 114, S_CONTROL, [5, 8, 0, 0]).0, st::OK);
    let _ = notification_with_signal(&mut w, 10, 1);
    let read = u64::from(Rights::READ.bits());
    assert_eq!(g(&mut w, 61, 13, [8, read, 0, 0]).0, st::OK, "a READ-only copy of the handler in slot 13 (cnode_copy: a badge means nothing on a Device capability)");
    for (name, sel) in [("irq_handler_set_notification", 102u64), ("irq_handler_ack", 116), ("irq_handler_clear", 117)] {
        assert_eq!(g(&mut w, sel, 20, [11, 0, 0, 0]).0, st::LOOKUP, "{name}: an empty handler slot");
        assert_eq!(g(&mut w, sel, 10, [11, 0, 0, 0]).0, st::DENIED, "{name}: a notification is not a handler");
        assert_eq!(g(&mut w, sel, 13, [11, 0, 0, 0]).0, st::DENIED, "{name}: a handler without WRITE");
        assert_eq!(gd(&mut w, sel, 8, 0, [11, 0, 0, 0]).0, st::INVALID, "{name}: depth 0");
    }
    assert_eq!(g(&mut w, 115, 8, [14, 0, 0, 0]).0, st::LOOKUP, "irq_handler_set_notification: an empty signal slot");
    assert_eq!(g(&mut w, 118, 20, [5, 0, 0, 0]).0, st::LOOKUP, "irq_control_revoke: an empty control slot");
    assert_eq!(g(&mut w, 118, 10, [5, 0, 0, 0]).0, st::DENIED, "irq_control_revoke: a notification is not the control");
    assert_eq!(g(&mut w, 118, 13, [5, 0, 0, 0]).0, st::DENIED, "irq_control_revoke: a handler is not the control");
    assert_eq!(g(&mut w, 116, 8, [0; 4]).0, st::OK, "none of the refusals disturbed the handler");
}

/// **A bound line signals its notification, is masked until acknowledged, and clear detaches.** Bind line 5 to a WRITE capability badged 1; an interrupt signals the notification with that badge
/// and masks the line; a second one before the ack is not delivered; `irq_handler_ack` lets the next through (the binding is still there); a second bind is INVALID; `irq_handler_clear` removes
/// the binding, and a second clear is INVALID. The control cannot ack, clear or bind (it is not a handler).
/// Planted fault `plant_gate_irq_ack_is_clear` (the ack arm clears the binding) -> RED.
#[test]
fn a_bound_line_signals_is_masked_until_acked_and_clear_detaches() {
    let mut w = world();
    assert_eq!(g(&mut w, 114, S_CONTROL, [5, 8, 0, 0]).0, st::OK);
    let n = notification_with_signal(&mut w, 10, 1);
    assert_eq!(g(&mut w, 115, S_CONTROL, [11, 0, 0, 0]).0, st::DENIED, "the control is not a handler");
    assert_eq!(g(&mut w, 115, 8, [S_CONTROL, 0, 0, 0]).0, st::DENIED, "the control is not a signal capability");
    assert_eq!(g(&mut w, 115, 8, [11, 0, 0, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 115, 8, [11, 0, 0, 0]).0, st::INVALID, "one binding per line");

    assert!(w.k.irq_fired(5), "the first interrupt is delivered");
    assert_eq!(w.k.notification_word(n), Some(1), "with the bound badge");
    assert!(w.k.irq_masked(5));
    assert!(!w.k.irq_fired(5), "a second one before the ack is not delivered");
    assert_eq!(g(&mut w, 116, S_CONTROL, [0; 4]).0, st::DENIED, "the control cannot ack");
    assert_eq!(g(&mut w, 116, 8, [0; 4]), (st::OK, 0));
    assert!(!w.k.irq_masked(5));
    assert!(w.k.irq_fired(5), "after the ack the line delivers again: the binding is still there");

    assert_eq!(g(&mut w, 117, S_CONTROL, [0; 4]).0, st::DENIED, "the control cannot clear");
    assert_eq!(g(&mut w, 117, 8, [0; 4]), (st::OK, 0));
    assert_eq!(g(&mut w, 117, 8, [0; 4]).0, st::INVALID, "nothing left to clear");
    assert!(!w.k.irq_fired(5), "cleared: the line signals nothing");
    assert_eq!(g(&mut w, 115, 8, [11, 0, 0, 0]).0, st::OK, "and can be bound again");
}

/// **Revoke removes the handler: every capability of the old generation is dead, and the line is issuable again.** `irq_control_revoke` (the control only) on line 5 returns OK; the old handler
/// answers INVALID to ack, clear and bind; a second revoke (no live handler) is INVALID; a handler cannot revoke; a new handler for the line is a later generation.
/// Planted fault `plant_gate_irq_revoke_wrong_line` (the arm revokes the line after the named one) -> RED.
#[test]
fn revoke_kills_the_old_handler_and_frees_the_line() {
    let mut w = world();
    assert_eq!(g(&mut w, 114, S_CONTROL, [5, 8, 0, 0]).0, st::OK);
    let _ = notification_with_signal(&mut w, 10, 1);
    assert_eq!(g(&mut w, 115, 8, [11, 0, 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 118, 8, [5, 0, 0, 0]).0, st::DENIED, "a handler is not the control");
    assert_eq!(g(&mut w, 118, S_CONTROL, [5, 0, 0, 0]), (st::OK, 0));
    assert!(!w.k.irq_fired(5), "the binding went with the handler");
    assert_eq!(g(&mut w, 116, 8, [0; 4]).0, st::INVALID, "the old handler: ack");
    assert_eq!(g(&mut w, 117, 8, [0; 4]).0, st::INVALID, "the old handler: clear");
    assert_eq!(g(&mut w, 115, 8, [11, 0, 0, 0]).0, st::INVALID, "the old handler: bind");
    assert_eq!(g(&mut w, 118, S_CONTROL, [5, 0, 0, 0]).0, st::INVALID, "no live handler for the line any more");
    assert_eq!(g(&mut w, 118, S_CONTROL, [MAX_IRQ_LINES, 0, 0, 0]).0, st::INVALID, "a line out of range");
    assert_eq!(g(&mut w, 114, S_CONTROL, [5, 12, 0, 0]).0, st::OK, "the line can be issued again");
    assert_eq!(g(&mut w, 116, 8, [0; 4]).0, st::INVALID, "and the old capability still does not alias the new handler");
    assert_eq!(g(&mut w, 116, 12, [0; 4]).0, st::OK, "the new one works");
}

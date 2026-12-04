// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-09-08, lane RC.
#![forbid(unsafe_code)]

//! `drv_mouse::i8042` against a **software 8042** that behaves the way the real one does.
//!
//! # Why a model controller and not a mock
//!
//! A mock returns whatever the test wants and therefore proves whatever the test wants. What is
//! interesting about an 8042 is that almost every wrong sequence still succeeds — the keyboard ACKs a
//! command meant for the mouse with the same `0xFA`, `0xF6` silently undoes `0xF4`, a stale status
//! read labels a mouse byte as a keyboard byte — so the only useful oracle is a controller that gets
//! those *specific* things right and lets the sequencer be wrong in front of it.
//!
//! So [`Fake8042`] below is the mechanism, not a recording:
//!
//! - one output buffer with a SOURCE TAG per byte; `read_data` consumes the byte and the tag with it,
//!   which is what makes "read `0x60` before `0x64`" observably lose the AUX bit;
//! - a byte written to `0x60` goes to the KEYBOARD unless `0xD4` was the immediately preceding
//!   command — and the fake keyboard ACKs it, exactly like the real one, so nothing but the AUX bit
//!   can tell the two apart;
//! - the aux device tracks `reporting` and `SET_DEFAULTS` clears it, so an `F4`/`F6` swap produces a
//!   flawless conversation and no packets;
//! - `AUX_CLOCK_OFF` in the config byte gags the device, the way firmware leaves it.
//!
//! Every negative test below drives the sequence WRONG on purpose and requires the model to notice.
//! `crates/synthyrion_desktop/mutation_check.py` then breaks `src/i8042.rs` itself and requires these tests
//! to fail by name — the positive control for this file being able to convict at all.

use drv_mouse::i8042::{self, cmd, config, dev, status, Error, Port, Source};
use drv_mouse::{Mouse, MouseEvent};

const SPINS: u32 = 10_000;

/// What the fake last saw written to `0x60`, i.e. who the next data byte is addressed to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DataTarget {
    Keyboard,
    Aux,
    ConfigByte,
}

struct Fake8042 {
    /// (source, byte) pairs, oldest first.
    out: Vec<(Source, u8)>,
    config: u8,
    aux_port_on: bool,
    kbd_port_on: bool,
    /// The aux device's data-reporting flag — the thing `0xF4` sets and `0xF6` clears.
    reporting: bool,
    target: DataTarget,
    /// Every controller command and data write, in order, for the ordering assertions.
    log: Vec<String>,
    /// Bytes the KEYBOARD was asked to execute. A device command that lost its `0xD4` lands here.
    kbd_saw: Vec<u8>,
}

impl Fake8042 {
    /// Powered up the way firmware leaves it: aux clock gagged, translation on, a stale byte pending.
    fn new() -> Self {
        Fake8042 {
            out: vec![(Source::Kbd, 0x00)], // the stale byte `flush` exists to eat
            config: config::AUX_CLOCK_OFF | config::KBD_TRANSLATE | config::KBD_INT,
            aux_port_on: false,
            kbd_port_on: false,
            reporting: false,
            target: DataTarget::Keyboard,
            log: Vec::new(),
            kbd_saw: Vec::new(),
        }
    }

    /// The host moves the physical mouse. Bytes appear only if the port is on, the clock is running
    /// and the device is reporting — all three, the way the hardware behaves.
    fn move_mouse(&mut self, dx: i16, dy_screen: i16, left: bool) {
        if !self.aux_port_on || self.config & config::AUX_CLOCK_OFF != 0 || !self.reporting {
            return;
        }
        let wdy = -dy_screen; // the wire is up-positive
        let mut flags = 0x08u8;
        if left {
            flags |= 0x01;
        }
        if dx < 0 {
            flags |= 0x10;
        }
        if wdy < 0 {
            flags |= 0x20;
        }
        for b in [flags, (dx & 0xFF) as u8, (wdy & 0xFF) as u8] {
            self.out.push((Source::Aux, b));
        }
    }

    /// The host presses a key. Same buffer, KEYBOARD tag — the thing the AUX bit distinguishes.
    fn press_key(&mut self, scancode: u8) {
        if self.kbd_port_on {
            self.out.push((Source::Kbd, scancode));
        }
    }
}

impl Port for Fake8042 {
    fn read_status(&mut self) -> u8 {
        let mut st = 0u8;
        if let Some((src, _)) = self.out.first() {
            st |= status::OBF;
            if *src == Source::Aux {
                st |= status::AUX;
            }
        }
        // IBF is never left set: this controller consumes each write immediately, which is the
        // FRIENDLIER of the two behaviours and therefore the one that cannot manufacture a pass.
        st
    }

    fn read_data(&mut self) -> u8 {
        if self.out.is_empty() {
            return 0x00;
        }
        self.out.remove(0).1
    }

    fn write_data(&mut self, value: u8) {
        self.log.push(format!("data 0x{:02X}", value));
        match core::mem::replace(&mut self.target, DataTarget::Keyboard) {
            DataTarget::ConfigByte => self.config = value,
            DataTarget::Aux => match value {
                dev::SET_DEFAULTS => {
                    // Setting defaults turns reporting OFF. This is the trap `F4`-before-`F6` falls in.
                    self.reporting = false;
                    self.out.push((Source::Aux, dev::ACK));
                }
                dev::ENABLE_REPORTING => {
                    self.reporting = true;
                    self.out.push((Source::Aux, dev::ACK));
                }
                _ => self.out.push((Source::Aux, 0xFE)), // resend/NAK
            },
            DataTarget::Keyboard => {
                // THE POINT: the keyboard ACKs too. Nothing but the AUX bit distinguishes this from
                // a successful mouse command.
                self.kbd_saw.push(value);
                self.out.push((Source::Kbd, dev::ACK));
            }
        }
    }

    fn write_command(&mut self, value: u8) {
        self.log.push(format!("cmd 0x{:02X}", value));
        self.target = DataTarget::Keyboard;
        match value {
            cmd::READ_CONFIG => self.out.push((Source::Kbd, self.config)),
            cmd::WRITE_CONFIG => self.target = DataTarget::ConfigByte,
            cmd::WRITE_AUX => self.target = DataTarget::Aux,
            cmd::ENABLE_AUX => self.aux_port_on = true,
            cmd::DISABLE_AUX => self.aux_port_on = false,
            cmd::ENABLE_KBD => self.kbd_port_on = true,
            cmd::DISABLE_KBD => self.kbd_port_on = false,
            _ => {}
        }
    }
}

// ── the positive control: the sequence works, and works for the stated reasons ────────────────────

#[test]
fn init_aux_leaves_the_device_reporting_with_the_clock_running_and_interrupts_off() {
    let mut c = Fake8042::new();
    let init = i8042::init_aux(&mut c, SPINS).expect("bring-up");

    assert_eq!(init.flushed, 1, "the byte firmware left behind was discarded, not decoded");
    assert_ne!(init.config_before & config::AUX_CLOCK_OFF, 0, "firmware had the aux clock gagged");
    assert_eq!(init.config_after & config::AUX_CLOCK_OFF, 0, "the clock is running now");
    assert_eq!(init.config_after & config::AUX_INT, 0, "polled: IRQ12 stays masked");
    assert_eq!(init.config_after & config::KBD_INT, 0, "polled: IRQ1 stays masked");
    assert_eq!(c.config, init.config_after, "the config byte we wrote is the one the controller holds");
    assert!(c.aux_port_on && c.kbd_port_on, "both ports are back on");
    assert!(c.reporting, "the device is reporting — otherwise no packet can ever arrive");
    assert!(c.kbd_saw.is_empty(), "no device command leaked to the keyboard");
}

#[test]
fn the_conversation_happens_in_the_order_the_hardware_requires() {
    let mut c = Fake8042::new();
    i8042::init_aux(&mut c, SPINS).expect("bring-up");
    let log = c.log.join(" | ");

    let ports_off = log.find("cmd 0xAD").expect("keyboard port disabled");
    let read_cfg = log.find("cmd 0x20").expect("config read");
    let write_cfg = log.find("cmd 0x60").expect("config write");
    let aux_on = log.find("cmd 0xA8").expect("aux port enabled");
    let defaults = log.find("data 0xF6").expect("set defaults");
    let reporting = log.find("data 0xF4").expect("enable reporting");
    let kbd_on = log.rfind("cmd 0xAE").expect("keyboard port re-enabled");

    assert!(ports_off < read_cfg, "the ports go quiet before the config byte is read");
    assert!(read_cfg < write_cfg, "the config byte is MODIFIED, not invented");
    assert!(write_cfg < aux_on, "the clock is ungagged before the port is opened");
    assert!(aux_on < defaults, "no device command before the port exists");
    assert!(defaults < reporting, "SET_DEFAULTS clears reporting; ENABLE must come AFTER it");
    assert!(reporting < kbd_on, "the mouse is up before the keyboard is let back in");

    // Every device command is immediately preceded by 0xD4 — checked structurally, not by eye.
    for (i, entry) in c.log.iter().enumerate() {
        if entry == "data 0xF6" || entry == "data 0xF4" {
            assert_eq!(c.log[i - 1], "cmd 0xD4", "{} was not addressed to the aux device", entry);
        }
    }
}

#[test]
fn a_moved_mouse_arrives_as_aux_bytes_and_decodes_through_the_same_decoder() {
    let mut c = Fake8042::new();
    i8042::init_aux(&mut c, SPINS).expect("bring-up");
    c.move_mouse(-7, 5, true);

    let mut mouse = Mouse::new();
    let mut got = None;
    for _ in 0..16 {
        match i8042::poll(&mut c) {
            None => break,
            Some((Source::Aux, b)) => got = mouse.process(b).or(got),
            Some((Source::Kbd, b)) => panic!("a mouse byte 0x{:02X} was labelled KEYBOARD", b),
        }
    }
    assert_eq!(
        got,
        Some(MouseEvent { dx: -7, dy: 5, left: true, right: false, middle: false }),
        "the controller's bytes, through drv_mouse's own decoder, are the motion the host produced"
    );
}

#[test]
fn keyboard_and_mouse_share_one_buffer_and_poll_keeps_them_apart() {
    let mut c = Fake8042::new();
    i8042::init_aux(&mut c, SPINS).expect("bring-up");
    c.press_key(0x1E); // 'a' make, set 1
    c.move_mouse(3, 0, false);
    c.press_key(0x9E); // 'a' break

    let drained: Vec<(Source, u8)> = core::iter::from_fn(|| i8042::poll(&mut c)).collect();
    assert_eq!(
        drained,
        vec![
            (Source::Kbd, 0x1E),
            (Source::Aux, 0x08),
            (Source::Aux, 0x03),
            (Source::Aux, 0x00),
            (Source::Kbd, 0x9E),
        ],
        "one output buffer, interleaved, and every byte carries the device that produced it"
    );
}

// ── the negative controls: each wrong sequence, and what makes it detectable ──────────────────────

#[test]
fn without_enable_reporting_the_device_stays_silent_however_correct_everything_else_is() {
    let mut c = Fake8042::new();
    // Everything init_aux does, except the last device command.
    c.write_command(cmd::DISABLE_KBD);
    c.write_command(cmd::DISABLE_AUX);
    i8042::flush(&mut c, SPINS);
    c.write_command(cmd::WRITE_CONFIG);
    c.write_data(0);
    c.write_command(cmd::ENABLE_AUX);
    i8042::aux_command(&mut c, dev::SET_DEFAULTS, SPINS).expect("defaults ACK");
    c.write_command(cmd::ENABLE_KBD);

    assert!(c.aux_port_on, "the port is open");
    assert_eq!(c.config & config::AUX_CLOCK_OFF, 0, "the clock is running");
    c.move_mouse(50, 50, false);
    assert_eq!(i8042::poll(&mut c), None, "a perfect bring-up minus 0xF4 produces NO packets");
}

#[test]
fn set_defaults_after_enable_reporting_undoes_it_and_every_ack_still_arrives() {
    let mut c = Fake8042::new();
    i8042::flush(&mut c, SPINS); // the byte firmware left behind, or it is mistaken for a reply
    c.write_command(cmd::WRITE_CONFIG);
    c.write_data(0);
    c.write_command(cmd::ENABLE_AUX);
    // The swap. Both succeed. Both ACK. The mouse is mute.
    i8042::aux_command(&mut c, dev::ENABLE_REPORTING, SPINS).expect("F4 ACKs");
    i8042::aux_command(&mut c, dev::SET_DEFAULTS, SPINS).expect("F6 ACKs too");
    c.move_mouse(10, 10, false);
    assert_eq!(i8042::poll(&mut c), None, "F4 then F6 is a flawless conversation with no mouse");
}

#[test]
fn a_device_command_without_the_d4_prefix_is_executed_by_the_keyboard_and_acked_by_it() {
    let mut c = Fake8042::new();
    i8042::flush(&mut c, SPINS);
    c.write_command(cmd::ENABLE_AUX);
    c.write_command(cmd::ENABLE_KBD);
    c.write_command(cmd::WRITE_CONFIG);
    c.write_data(0);
    // 0xF4 straight to 0x60 — no 0xD4.
    c.write_data(dev::ENABLE_REPORTING);

    assert_eq!(c.kbd_saw, vec![dev::ENABLE_REPORTING], "the KEYBOARD executed the mouse's command");
    assert!(!c.reporting, "…and the mouse never heard it");
    let (src, byte) = i8042::poll(&mut c).expect("something answered");
    assert_eq!(byte, dev::ACK, "the reply is a perfectly good ACK");
    assert_eq!(src, Source::Kbd, "ONLY the AUX bit reveals which device sent it");
}

#[test]
fn aux_command_refuses_an_ack_that_came_from_the_keyboard() {
    // The same mistake, made through the sequencer: a Port whose WRITE_AUX does nothing.
    struct NoRouting(Fake8042);
    impl Port for NoRouting {
        fn read_status(&mut self) -> u8 {
            self.0.read_status()
        }
        fn read_data(&mut self) -> u8 {
            self.0.read_data()
        }
        fn write_data(&mut self, v: u8) {
            self.0.write_data(v)
        }
        fn write_command(&mut self, v: u8) {
            if v != cmd::WRITE_AUX {
                self.0.write_command(v)
            }
        }
    }
    let mut c = NoRouting(Fake8042::new());
    i8042::flush(&mut c, SPINS);
    c.write_command(cmd::ENABLE_AUX);
    assert_eq!(
        i8042::aux_command(&mut c, dev::ENABLE_REPORTING, SPINS),
        Err(Error::AckFromWrongDevice(dev::ACK)),
        "an ACK is not success — an ACK FROM THE AUX DEVICE is"
    );
}

#[test]
fn a_gagged_aux_clock_is_enough_on_its_own_to_produce_a_silent_mouse() {
    let mut c = Fake8042::new();
    i8042::init_aux(&mut c, SPINS).expect("bring-up");
    c.move_mouse(4, 4, false);
    assert!(i8042::poll(&mut c).is_some(), "the positive control: packets flow after a real bring-up");
    i8042::flush(&mut c, SPINS);

    c.config |= config::AUX_CLOCK_OFF; // firmware's default, restored
    c.move_mouse(4, 4, false);
    assert_eq!(i8042::poll(&mut c), None, "the clock bit alone silences a fully enabled device");
}

#[test]
fn reading_the_data_port_before_the_status_port_loses_the_aux_bit() {
    // Not hypothetical: this is `poll` with its two lines swapped, and it is a mutation the harness
    // requires to be convicted. Written out here so the MECHANISM is on the record, not just the rule.
    let mut c = Fake8042::new();
    i8042::init_aux(&mut c, SPINS).expect("bring-up");
    c.move_mouse(9, 0, false);

    let byte_first = c.read_data(); // the mouse's flags byte…
    let st_after = c.read_status(); // …and the status of whatever is left behind it
    assert_eq!(byte_first, 0x08, "a genuine mouse byte");
    assert_eq!(st_after & status::AUX, status::AUX, "here the NEXT byte happens to be aux too");

    // Drain to the last aux byte, then repeat: now the buffer empties and the AUX bit reads ZERO
    // while the byte in hand was the mouse's. A wrong-order `poll` routes it to the keyboard.
    let _ = c.read_data();
    let last = c.read_data();
    let st = c.read_status();
    assert_eq!(last, 0x00, "the third byte of the packet");
    assert_eq!(st & status::OBF, 0, "the buffer is empty…");
    assert_eq!(st & status::AUX, 0, "…so the AUX bit is gone, and the byte in hand is a mouse byte");
}

#[test]
fn every_wait_is_bounded_so_a_missing_controller_is_a_named_error_not_a_hang() {
    /// A dead port: status always zero (nothing ever arrives), writes vanish.
    struct Dead;
    impl Port for Dead {
        fn read_status(&mut self) -> u8 {
            0
        }
        fn read_data(&mut self) -> u8 {
            0xFF
        }
        fn write_data(&mut self, _: u8) {}
        fn write_command(&mut self, _: u8) {}
    }
    assert_eq!(i8042::init_aux(&mut Dead, 64), Err(Error::NoResponse), "no config byte ever came back");

    /// A wedged controller: IBF never clears, so nothing may be written.
    struct Wedged;
    impl Port for Wedged {
        fn read_status(&mut self) -> u8 {
            status::IBF
        }
        fn read_data(&mut self) -> u8 {
            0xFF
        }
        fn write_data(&mut self, _: u8) {}
        fn write_command(&mut self, _: u8) {}
    }
    assert_eq!(i8042::init_aux(&mut Wedged, 64), Err(Error::InputNeverDrained));
    assert_eq!(i8042::flush(&mut Wedged, 64), 0, "flush is bounded too");
    assert_eq!(i8042::poll(&mut Wedged), None, "IBF alone is not a readable byte");
}

// ── OS-GUI-1: IRQ-mode bring-up (the legacy-firmware kernel's byte source) ────────────────────────────

#[test]
fn init_aux_irq_ends_with_both_interrupt_enables_set_and_the_device_still_reporting() {
    let mut c = Fake8042::new();
    let init = i8042::init_aux_irq(&mut c, SPINS).expect("bring-up");
    assert_ne!(c.config & config::AUX_INT, 0, "IRQ12 is enabled in the controller");
    assert_ne!(c.config & config::KBD_INT, 0, "IRQ1 is enabled again (init_aux had cleared it)");
    assert_eq!(c.config & config::AUX_CLOCK_OFF, 0, "the aux clock is still running");
    assert_eq!(init.config_after, c.config, "the reported byte is the one the controller holds");
    assert!(c.reporting && c.aux_port_on && c.kbd_port_on);
    assert!(c.kbd_saw.is_empty(), "no device command leaked to the keyboard");
}

#[test]
fn init_aux_irq_sets_the_interrupt_bits_only_after_the_device_is_reporting() {
    let mut c = Fake8042::new();
    i8042::init_aux_irq(&mut c, SPINS).expect("bring-up");
    let log = c.log.join(" | ");
    let reporting = log.find("data 0xF4").expect("enable reporting");
    let last_write_cfg = log.rfind("cmd 0x60").expect("final config write");
    assert!(reporting < last_write_cfg, "interrupts go on LAST: a half-configured mouse must not raise IRQ12");
}

#[test]
fn init_aux_irq_fails_the_way_init_aux_does_when_nothing_answers() {
    struct Dead;
    impl Port for Dead {
        fn read_status(&mut self) -> u8 { 0x02 } // IBF forever
        fn read_data(&mut self) -> u8 { 0 }
        fn write_data(&mut self, _: u8) {}
        fn write_command(&mut self, _: u8) {}
    }
    assert_eq!(i8042::init_aux_irq(&mut Dead, 50), Err(Error::InputNeverDrained));
}

// ── OS-GUI-1: USB boot-protocol mouse reports decode to the same event ────────────────────────────

#[test]
fn usb_boot_report_decodes_buttons_and_signed_deltas() {
    use drv_mouse::usb;
    assert_eq!(
        usb::decode(&[0b101, 0xFB, 0x05]),
        Some(MouseEvent { dx: -5, dy: 5, left: true, right: false, middle: true }),
        "0xFB is -5; USB Y is already down-positive"
    );
    assert_eq!(usb::decode(&[0, 127, 0x80]), Some(MouseEvent { dx: 127, dy: -128, ..Default::default() }));
    assert_eq!(usb::decode(&[0, 0, 0, 0xFF]).unwrap().dx, 0, "a wheel byte does not leak into motion");
    assert_eq!(usb::decode(&[1, 2]), None, "a truncated report is not an event");
    assert_eq!(usb::decode(&[]), None);
}

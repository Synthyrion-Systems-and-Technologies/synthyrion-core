// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The Intel 8042 keyboard-controller **sequencer** — the byte SOURCE the decoder was always missing.
//!
//! `drv_mouse`'s [`Mouse`](crate::Mouse) turns three bytes into a [`MouseEvent`](crate::MouseEvent).
//! It has never said where those three bytes come from. Until this module the only answer in the tree
//! was `boot_uefi::gfx::ps2_packet` — a function that BUILDS a wire-format packet in the guest and
//! hands it straight to the decoder. The routing that follows was real; the bytes were not. This is
//! the half that was missing: the controller conversation that makes a real PS/2 mouse hand over real
//! packets.
//!
//! # Why the port access is not here
//!
//! Everything below is expressed against a [`Port`] — four operations, no addresses, no `unsafe`. The
//! two `in`/`out` instructions live in `synthyrion_hal::I8042PortIo`, the same shape `synthyrion_hal` already uses
//! for `drv_net` (`VirtioPortIo`), `synthyrion_pci` and `synthyrion_tpm`: **the protocol is a safe crate, the HAL
//! supplies its transport.** That is what lets the ordering below be driven, byte for byte, by a
//! software 8042 in `tests/i8042_proofs.rs` on the host — and it is why a mutation to the ordering
//! can be convicted by a `cargo test` that takes a second, as well as by a QEMU boot that takes forty.
//!
//! # The ordering is the content
//!
//! An 8042 is two registers on three ports' worth of meaning, and almost every way of getting it wrong
//! still *looks* like it worked:
//!
//! - `0x64` read is STATUS, `0x64` written is a COMMAND — one port, two registers.
//! - a byte written to `0x60` goes to the KEYBOARD unless the command `0xD4` immediately precedes it.
//!   Forget the `0xD4` and `0xF4` ("enable reporting") is delivered to the keyboard, which answers
//!   `0xFA` — the same ACK the mouse would have sent. **The failure acknowledges itself.**
//! - `0xF6` (set defaults) DISABLES reporting as part of setting defaults, so `0xF4` must come after
//!   it. Swap them and every register is correct, every ACK arrives, and no packet is ever produced.
//! - the AUX bit (`0x20`) in STATUS says whether the byte in the output buffer came from the mouse or
//!   the keyboard, and it is only meaningful for the byte currently there. Read `0x60` first and the
//!   status you read afterwards describes a different byte, or nothing.
//!
//! Each of those is a mutation in `crates/synthyrion_desktop/mutation_check.py`, and each has to be
//! convicted by name.
//!
//! # Bounded, always
//!
//! Every wait here takes a spin budget and returns an error when it runs out. A missing device, a
//! controller that never clears its input buffer, or a QEMU machine built without an i8042 must come
//! back as a named failure on the serial line, not as a kernel that hangs and a gate that reports a
//! five-minute timeout it cannot explain.

/// Status register (`0x64` read) bits.
pub mod status {
    /// Output buffer full: there is a byte at `0x60` for us to read.
    pub const OBF: u8 = 0x01;
    /// Input buffer full: the controller has not yet consumed what we last wrote. Writing anyway
    /// overwrites a byte the controller was going to act on.
    pub const IBF: u8 = 0x02;
    /// The byte in the output buffer came from the **auxiliary** device (the mouse), not the keyboard.
    pub const AUX: u8 = 0x20;
}

/// Controller commands, written to `0x64`.
pub mod cmd {
    /// Read the controller configuration byte (answered at `0x60`).
    pub const READ_CONFIG: u8 = 0x20;
    /// Write the controller configuration byte (the next `0x60` write is the value).
    pub const WRITE_CONFIG: u8 = 0x60;
    /// Disable the auxiliary (mouse) port.
    pub const DISABLE_AUX: u8 = 0xA7;
    /// Enable the auxiliary (mouse) port.
    pub const ENABLE_AUX: u8 = 0xA8;
    /// Disable the keyboard port.
    pub const DISABLE_KBD: u8 = 0xAD;
    /// Enable the keyboard port.
    pub const ENABLE_KBD: u8 = 0xAE;
    /// Route the NEXT byte written to `0x60` to the auxiliary device instead of the keyboard.
    pub const WRITE_AUX: u8 = 0xD4;
}

/// Configuration-byte bits (the value behind [`cmd::READ_CONFIG`] / [`cmd::WRITE_CONFIG`]).
pub mod config {
    /// Raise IRQ1 when the keyboard has a byte.
    pub const KBD_INT: u8 = 0x01;
    /// Raise IRQ12 when the mouse has a byte.
    pub const AUX_INT: u8 = 0x02;
    /// The keyboard clock is disabled (the port is off).
    pub const KBD_CLOCK_OFF: u8 = 0x10;
    /// The auxiliary clock is disabled — **the mouse cannot produce a byte while this is set**, which
    /// is how firmware leaves it, and clearing it is the single most load-bearing bit here.
    pub const AUX_CLOCK_OFF: u8 = 0x20;
    /// Translate keyboard set-2 scancodes to set 1 on the way out.
    pub const KBD_TRANSLATE: u8 = 0x40;
}

/// Device commands, sent to the mouse (each preceded by [`cmd::WRITE_AUX`]).
pub mod dev {
    /// Set defaults — sample rate 100, resolution 4 counts/mm, scaling 1:1, **reporting DISABLED**.
    pub const SET_DEFAULTS: u8 = 0xF6;
    /// Enable data reporting. Must come AFTER [`SET_DEFAULTS`], which turns it off again.
    pub const ENABLE_REPORTING: u8 = 0xF4;
    /// The acknowledgement every accepted device command answers with.
    pub const ACK: u8 = 0xFA;
}

/// The four port operations an 8042 needs. Implemented by `synthyrion_hal::I8042PortIo` against the real
/// `in`/`out` instructions, and by a software controller in this crate's tests.
///
/// `read_status` and `read_data` are distinct operations rather than one `read(port)` on purpose: a
/// `Port` cannot be asked to read a port that is not one of the controller's two, so a mutation of the
/// PORT NUMBER has exactly one place to live (the HAL impl) and cannot be hidden in the protocol.
pub trait Port {
    /// Read the status register (`0x64`). Has no effect on the output buffer.
    fn read_status(&mut self) -> u8;
    /// Read the output buffer (`0x60`). **Consumes the byte** and clears [`status::OBF`].
    fn read_data(&mut self) -> u8;
    /// Write the data port (`0x60`) — a keyboard command, a config value, or (after
    /// [`cmd::WRITE_AUX`]) a mouse command.
    fn write_data(&mut self, value: u8);
    /// Write the command port (`0x64`).
    fn write_command(&mut self, value: u8);
}

/// Which device the byte in the output buffer came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    /// The auxiliary device — the mouse. [`status::AUX`] was set.
    Aux,
    /// The keyboard.
    Kbd,
}

/// Everything that can go wrong bringing the aux device up, named so a serial line says which step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The controller never cleared [`status::IBF`]: it is not consuming what we write.
    InputNeverDrained,
    /// The controller never set [`status::OBF`]: nothing answered.
    NoResponse,
    /// A device command was answered by something other than [`dev::ACK`]. Carries the byte.
    NotAcknowledged(u8),
    /// The ACK arrived, but the controller said it came from the KEYBOARD. That is the missing-`0xD4`
    /// signature exactly: the command went to the wrong device and the wrong device agreed to it.
    AckFromWrongDevice(u8),
}

/// What [`init_aux`] found and left behind, for a caller to report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Init {
    /// The configuration byte as the firmware left it.
    pub config_before: u8,
    /// The configuration byte we wrote: polled operation, aux clock running.
    pub config_after: u8,
    /// Bytes discarded from the output buffer before the conversation started.
    pub flushed: u32,
}

/// Spin until [`status::IBF`] clears, so the byte we are about to write is not thrown away.
fn wait_writable<P: Port>(p: &mut P, spins: u32) -> Result<(), Error> {
    for _ in 0..spins {
        if p.read_status() & status::IBF == 0 {
            return Ok(());
        }
    }
    Err(Error::InputNeverDrained)
}

/// Spin until [`status::OBF`] sets, then return the status **and** the byte, in that order.
///
/// The two come back together because they have to be read in this order and callers keep getting it
/// wrong: [`read_data`](Port::read_data) consumes the byte and clears the AUX bit with it, so a status
/// read afterwards describes the NEXT byte or an empty buffer. Returning the pair is the only way to
/// make the correct order the only reachable one.
fn wait_readable<P: Port>(p: &mut P, spins: u32) -> Result<(u8, u8), Error> {
    for _ in 0..spins {
        let st = p.read_status();
        if st & status::OBF != 0 {
            return Ok((st, p.read_data()));
        }
    }
    Err(Error::NoResponse)
}

/// Write one controller command to `0x64`, waiting for the controller to be ready first.
fn command<P: Port>(p: &mut P, value: u8, spins: u32) -> Result<(), Error> {
    wait_writable(p, spins)?;
    p.write_command(value);
    Ok(())
}

/// Send one command to the MOUSE and require its acknowledgement.
///
/// The `0xD4` is not decoration and it is not optional: without it the byte at `0x60` is delivered to
/// the KEYBOARD, which answers `0xFA` too. That is why the AUX bit of the status that accompanied the
/// ACK is checked here — an ACK from the keyboard is [`Error::AckFromWrongDevice`], not success.
pub fn aux_command<P: Port>(p: &mut P, value: u8, spins: u32) -> Result<(), Error> {
    command(p, cmd::WRITE_AUX, spins)?;
    wait_writable(p, spins)?;
    p.write_data(value);
    let (st, byte) = wait_readable(p, spins)?;
    if byte != dev::ACK {
        return Err(Error::NotAcknowledged(byte));
    }
    if st & status::AUX == 0 {
        return Err(Error::AckFromWrongDevice(byte));
    }
    Ok(())
}

/// Discard whatever the firmware left in the output buffer. Bounded; returns how many bytes went.
pub fn flush<P: Port>(p: &mut P, spins: u32) -> u32 {
    let mut n = 0;
    for _ in 0..spins {
        if p.read_status() & status::OBF == 0 {
            break;
        }
        let _ = p.read_data();
        n += 1;
    }
    n
}

/// Bring the auxiliary (mouse) device up for **polled** operation, and leave it reporting.
///
/// The order below is the whole function; every line of it is a mutation in `mutation_check.py`:
///
/// 1. both ports off, output buffer flushed — so nothing the firmware queued is mistaken for a reply;
/// 2. read the config byte, clear [`config::AUX_CLOCK_OFF`] (the mouse cannot speak while it is set)
///    and clear both interrupt-enable bits (we poll; an IRQ12 with no handler is a triple fault);
/// 3. write the config back, then [`cmd::ENABLE_AUX`];
/// 4. [`dev::SET_DEFAULTS`] then [`dev::ENABLE_REPORTING`] — **in that order**, because the first
///    turns the second's effect off;
/// 5. the keyboard port back on, so `poll` can see key bytes too.
///
/// Interrupts stay off deliberately. This runs after `ExitBootServices` in an image with no IDT entry
/// for IRQ12; enabling the interrupt the device is perfectly capable of raising would replace a
/// working poll loop with a machine that dies the first time the mouse moves.
pub fn init_aux<P: Port>(p: &mut P, spins: u32) -> Result<Init, Error> {
    command(p, cmd::DISABLE_KBD, spins)?;
    command(p, cmd::DISABLE_AUX, spins)?;
    let flushed = flush(p, spins);

    command(p, cmd::READ_CONFIG, spins)?;
    let (_st, config_before) = wait_readable(p, spins)?;
    let config_after = (config_before & !config::AUX_CLOCK_OFF & !config::KBD_CLOCK_OFF)
        & !config::AUX_INT
        & !config::KBD_INT;
    command(p, cmd::WRITE_CONFIG, spins)?;
    wait_writable(p, spins)?;
    p.write_data(config_after);

    command(p, cmd::ENABLE_AUX, spins)?;
    aux_command(p, dev::SET_DEFAULTS, spins)?;
    aux_command(p, dev::ENABLE_REPORTING, spins)?;
    command(p, cmd::ENABLE_KBD, spins)?;

    Ok(Init { config_before, config_after, flushed })
}

/// Try to switch the mouse into IntelliMouse mode (a wheel): disable reporting, send the "magic knock" of sample rates 200, 100, 80, then
/// read the device ID, and turn reporting back on. Returns the ID the device answered with; **3 means the wheel is on** and packets are now
/// four bytes (tell [`crate::Mouse::set_wheel`]), 0 means a plain 3-byte mouse. Call after [`init_aux`].
pub fn enable_wheel<P: Port>(p: &mut P, spins: u32) -> Result<u8, Error> {
    aux_command(p, 0xF5, spins)?; // disable reporting while the conversation runs
    for rate in [200u8, 100, 80] {
        aux_command(p, 0xF3, spins)?; // set sample rate...
        aux_command(p, rate, spins)?; // ...to this (the argument is ACKed like a command)
    }
    aux_command(p, 0xF2, spins)?; // get device ID
    let (_st, id) = wait_readable(p, spins)?;
    aux_command(p, dev::ENABLE_REPORTING, spins)?;
    Ok(id)
}

/// One non-blocking poll of the controller: `None` if the output buffer is empty.
///
/// **The status read comes first and the AUX bit is taken from it.** See [`wait_readable`] — this is
/// the same rule and the same reason, and it is the one a mutation can flip without changing a single
/// port number: read `0x60` first and every mouse byte is labelled a keyboard byte.
pub fn poll<P: Port>(p: &mut P) -> Option<(Source, u8)> {
    let st = p.read_status();
    if st & status::OBF == 0 {
        return None;
    }
    let src = if st & status::AUX != 0 { Source::Aux } else { Source::Kbd };
    Some((src, p.read_data()))
}

/// Bring the aux device up exactly as [`init_aux`] does, then **turn both interrupt-enable bits on**
/// so the byte source is IRQ1 / IRQ12 instead of a poll loop (OS-GUI-1, 2026-10-01).
///
/// `init_aux` clears `KBD_INT` and `AUX_INT` on purpose: the UEFI session image has no IDT entry for
/// IRQ12 and polls. The legacy-firmware kernel is the opposite -- it has live interrupts, its keyboard is
/// already IRQ1-driven, and a desktop loop that sleeps in `hlt` must be woken by the mouse. This
/// composes the one existing, mutation-checked sequence and adds a read-modify-write of the
/// configuration byte, rather than a second copy of the conversation.
///
/// The caller owns installing the IRQ12 gate and unmasking the PIC lines BEFORE calling this: the
/// controller starts raising IRQ12 the moment the bit is set, and an interrupt with no handler is a
/// fault. Returns the same [`Init`] as `init_aux`, with `config_after` reporting the final byte.
pub fn init_aux_irq<P: Port>(p: &mut P, spins: u32) -> Result<Init, Error> {
    let mut init = init_aux(p, spins)?;
    command(p, cmd::READ_CONFIG, spins)?;
    let (_st, cfg) = wait_readable(p, spins)?;
    let want = cfg | config::AUX_INT | config::KBD_INT;
    command(p, cmd::WRITE_CONFIG, spins)?;
    wait_writable(p, spins)?;
    p.write_data(want);
    init.config_after = want;
    Ok(init)
}

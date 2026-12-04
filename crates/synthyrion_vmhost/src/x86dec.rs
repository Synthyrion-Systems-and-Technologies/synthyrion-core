// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A minimal x86-64 decoder for the instructions an OS uses to touch a memory-mapped device register (F27a U7b-1). A guest access to an MMIO page is an EPT violation that
//! carries the faulting guest-physical address but NOT the instruction, so the VMM reads the instruction bytes at the guest RIP and decodes just enough to know: read or write, the
//! operand size, which general register is the source or destination, an immediate if any, and the instruction length (to advance RIP).
//!
//! Written from the Intel SDM Vol.2 (opcode map, ModRM / SIB / displacement encoding, REX, operand-size prefix) -- facts, not ported source. It accepts ONLY these forms and REFUSES
//! everything else by name (a guest doing something exotic to a device register is stopped, not guessed at):
//! `88 /r` `89 /r` (MOV r/m, r), `8A /r` `8B /r` (MOV r, r/m), `C6 /0` `C7 /0` (MOV r/m, imm), `0F B6` `0F B7` (MOVZX r, r/m), with the 66 / 67 / segment prefixes and REX.
//! A ModRM with mod = 3 (register-to-register) is refused: it touches no memory, so it cannot be the faulting instruction.

use hypervisor::runloop::GuestRegs;

/// A defect to plant (a deliberately broken decoder, so a named test can be shown to convict it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// REX.R is ignored: r8..r15 as the register operand decode as rax..rdi.
    IgnoreRexR,
    /// A SIB with no base (disp32) is not counted: the instruction length comes out 4 short and RIP lands inside it.
    NoSibDisp32,
    /// `MOV qword [m], imm32` is not sign-extended.
    ImmNotSignExtended,
    /// A 32-bit load keeps the register's upper half instead of zero-extending.
    LoadKeepsUpper32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// Fewer bytes than the instruction needs.
    Truncated,
    /// An opcode this decoder does not handle.
    Unsupported(u8),
    /// ModRM.mod = 3: no memory operand.
    NotMemory,
    /// The register operand is RSP (GuestRegs does not carry it), or an instruction with a memory operand in a form not handled.
    BadRegister,
}

/// What a decoded device access does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MmioAccess {
    /// `true`: the instruction stores to the device; `false`: it loads from it.
    pub write: bool,
    /// Bytes moved: 1, 2, 4 or 8.
    pub size: u8,
    /// General register number 0..=15 in x86 encoding order (RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8..R15). Unused when `imm` is set.
    pub reg: u8,
    /// A byte register 4..=7 without REX means AH, CH, DH, BH.
    pub high_byte: bool,
    /// The immediate a `MOV r/m, imm` stores (already sign-extended to the operand size).
    pub imm: Option<u64>,
    /// Loads zero-extend (MOVZX, and every load into a 32-bit register); the destination register width in bytes (2, 4 or 8) a load writes.
    pub dest_width: u8,
    /// Instruction length in bytes.
    pub len: u8,
}

fn get(b: &[u8], i: usize) -> Result<u8, DecodeError> {
    b.get(i).copied().ok_or(DecodeError::Truncated)
}

/// Decode the instruction at the start of `bytes`.
pub fn decode(bytes: &[u8]) -> Result<MmioAccess, DecodeError> {
    decode_with(bytes, Plant::None)
}

/// [`decode`] with a planted defect (tests only).
pub fn decode_with(bytes: &[u8], plant: Plant) -> Result<MmioAccess, DecodeError> {
    let mut i = 0usize;
    let mut opsize16 = false;
    // legacy prefixes: operand size, address size, segment overrides (REP/LOCK are refused as unsupported opcodes below)
    loop {
        match get(bytes, i)? {
            0x66 => opsize16 = true,
            0x67 | 0x2E | 0x36 | 0x3E | 0x26 | 0x64 | 0x65 => {}
            _ => break,
        }
        i += 1;
    }
    let mut rex = 0u8;
    let b = get(bytes, i)?;
    if (0x40..=0x4F).contains(&b) {
        rex = b;
        i += 1;
    }
    let (w, r, _x, bx) = (rex & 8 != 0, rex & 4 != 0, rex & 2 != 0, rex & 1 != 0);
    let _ = bx;
    let op = get(bytes, i)?;
    i += 1;
    // (write, size, has_imm, zero_extend_from)
    let (write, size, imm_form, movzx) = match op {
        0x88 => (true, 1u8, false, false),
        0x89 => (true, if w { 8 } else if opsize16 { 2 } else { 4 }, false, false),
        0x8A => (false, 1, false, false),
        0x8B => (false, if w { 8 } else if opsize16 { 2 } else { 4 }, false, false),
        0xC6 => (true, 1, true, false),
        0xC7 => (true, if w { 8 } else if opsize16 { 2 } else { 4 }, true, false),
        0x0F => {
            let op2 = get(bytes, i)?;
            i += 1;
            match op2 {
                0xB6 => (false, 1, false, true),
                0xB7 => (false, 2, false, true),
                other => return Err(DecodeError::Unsupported(other)),
            }
        }
        other => return Err(DecodeError::Unsupported(other)),
    };
    let modrm = get(bytes, i)?;
    i += 1;
    let (md, regf, rm) = (modrm >> 6, (modrm >> 3) & 7, modrm & 7);
    if md == 3 {
        return Err(DecodeError::NotMemory);
    }
    if imm_form && regf != 0 {
        return Err(DecodeError::Unsupported(op)); // C6/C7 are MOV only for /0
    }
    // SIB, then displacement
    let mut disp = 0usize;
    if rm == 4 {
        let sib = get(bytes, i)?;
        i += 1;
        if md == 0 && (sib & 7) == 5 && plant != Plant::NoSibDisp32 {
            disp = 4;
        }
    } else if md == 0 && rm == 5 {
        disp = 4; // RIP-relative
    }
    disp = match md {
        1 => 1,
        2 => 4,
        _ => disp,
    };
    if bytes.len() < i + disp {
        return Err(DecodeError::Truncated);
    }
    i += disp;
    let mut imm = None;
    if imm_form {
        let n = match size {
            1 => 1,
            2 => 2,
            _ => 4,
        };
        if bytes.len() < i + n {
            return Err(DecodeError::Truncated);
        }
        let mut v = 0u64;
        for k in 0..n {
            v |= u64::from(bytes[i + k]) << (8 * k);
        }
        // sign-extend to the operand size (imm32 -> 64 for REX.W)
        if size == 8 && plant != Plant::ImmNotSignExtended {
            v = i64::from(v as u32 as i32) as u64;
        }
        imm = Some(v);
        i += n;
    }
    let reg = regf | if r && plant != Plant::IgnoreRexR { 8 } else { 0 };
    if !imm_form && reg == 4 {
        return Err(DecodeError::BadRegister);
    }
    let high_byte = size == 1 && !imm_form && rex == 0 && (4..=7).contains(&reg);
    let high_byte_reg = if high_byte { reg - 4 } else { reg };
    if i > 15 {
        return Err(DecodeError::Truncated);
    }
    let dest_width = if movzx { if w { 8 } else if opsize16 { 2 } else { 4 } } else { size };
    Ok(MmioAccess { write, size, reg: high_byte_reg, high_byte, imm, dest_width, len: i as u8 })
}

fn slot(regs: &mut GuestRegs, n: u8) -> Option<&mut u64> {
    Some(match n {
        0 => &mut regs.rax,
        1 => &mut regs.rcx,
        2 => &mut regs.rdx,
        3 => &mut regs.rbx,
        5 => &mut regs.rbp,
        6 => &mut regs.rsi,
        7 => &mut regs.rdi,
        8 => &mut regs.r8,
        9 => &mut regs.r9,
        10 => &mut regs.r10,
        11 => &mut regs.r11,
        12 => &mut regs.r12,
        13 => &mut regs.r13,
        14 => &mut regs.r14,
        15 => &mut regs.r15,
        _ => return None,
    })
}

fn mask(size: u8) -> u64 {
    match size {
        1 => 0xFF,
        2 => 0xFFFF,
        4 => 0xFFFF_FFFF,
        _ => u64::MAX,
    }
}

impl MmioAccess {
    /// The value a store writes to the device (immediate or register), masked to the operand size. `None`: the register is not one `GuestRegs` carries.
    pub fn store_value(&self, regs: &GuestRegs) -> Option<u64> {
        if let Some(v) = self.imm {
            return Some(v & mask(self.size));
        }
        let mut copy = *regs;
        let v = *slot(&mut copy, self.reg)?;
        Some(if self.high_byte { (v >> 8) & 0xFF } else { v & mask(self.size) })
    }

    /// Put the value a load read from the device into the destination register, with x86 semantics: 8- and 16-bit loads keep the register's other bits, 32-bit loads
    /// zero-extend to 64, and MOVZX writes the zero-extended value at the destination width. Returns `false` for a register `GuestRegs` does not carry.
    pub fn load_into(&self, regs: &mut GuestRegs, value: u64) -> bool {
        self.load_into_with(regs, value, Plant::None)
    }

    /// [`MmioAccess::load_into`] with a planted defect (tests only).
    pub fn load_into_with(&self, regs: &mut GuestRegs, value: u64, plant: Plant) -> bool {
        let v = value & mask(self.size);
        let Some(r) = slot(regs, self.reg) else { return false };
        if self.high_byte {
            *r = (*r & !0xFF00) | (v << 8);
            return true;
        }
        *r = match self.dest_width {
            1 => (*r & !0xFF) | v,
            2 => (*r & !0xFFFF) | v,
            4 if plant == Plant::LoadKeepsUpper32 => (*r & !0xFFFF_FFFF) | v,
            _ => v, // 4 zero-extends to 64; 8 is the whole register
        };
        true
    }
}

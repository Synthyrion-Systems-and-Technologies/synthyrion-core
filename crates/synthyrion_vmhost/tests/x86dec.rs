// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U7b-1 evidence (HOST tests): the MMIO instruction decoder, against hand-assembled encodings (Intel SDM Vol.2 opcode map). Every property has a PLANT the same check must
//! convict (`plants_convict`).

use synthyrion_vmhost::x86dec::{decode, decode_with, DecodeError, MmioAccess, Plant};
use hypervisor::runloop::GuestRegs;

fn d(b: &[u8]) -> MmioAccess {
    decode(b).unwrap_or_else(|e| panic!("{b:02x?}: {e:?}"))
}

/// (bytes, write, size, reg, imm, len) for the forms a kernel's readl/writel and the APIC accessors compile to.
#[allow(clippy::type_complexity)]
fn cases() -> Vec<(Vec<u8>, bool, u8, u8, Option<u64>, u8)> {
    vec![
        (vec![0x89, 0x06], true, 4, 0, None, 2),                                  // mov [rsi], eax
        (vec![0x8B, 0x04, 0x25, 0x00, 0x00, 0xE0, 0xFE], false, 4, 0, None, 7),   // mov eax, [0xfee00000]  (SIB, no base, disp32)
        (vec![0x89, 0x87, 0xF0, 0x00, 0x00, 0x00], true, 4, 0, None, 6),          // mov [rdi+0xf0], eax  (disp32)
        (vec![0x89, 0x47, 0x10], true, 4, 0, None, 3),                            // mov [rdi+0x10], eax  (disp8)
        (vec![0x44, 0x89, 0x07], true, 4, 8, None, 3),                            // mov [rdi], r8d  (REX.R)
        (vec![0x41, 0x8B, 0x00], false, 4, 0, None, 3),                           // mov eax, [r8]  (REX.B changes the base, not the register)
        (vec![0xC7, 0x00, 0xFF, 0x00, 0x00, 0x00], true, 4, 0, Some(0xFF), 6),    // mov dword [rax], 0xff
        (vec![0x48, 0xC7, 0x00, 0xFF, 0xFF, 0xFF, 0xFF], true, 8, 0, Some(u64::MAX), 7), // mov qword [rax], -1  (sign-extended)
        (vec![0x66, 0x89, 0x07], true, 2, 0, None, 3),                            // mov [rdi], ax
        (vec![0xC6, 0x07, 0x41], true, 1, 0, Some(0x41), 3),                      // mov byte [rdi], 0x41
        (vec![0x8A, 0x07], false, 1, 0, None, 2),                                 // mov al, [rdi]
        (vec![0x8B, 0x05, 0x10, 0x00, 0x00, 0x00], false, 4, 0, None, 6),         // mov eax, [rip+0x10]
        (vec![0x0F, 0xB6, 0x07], false, 1, 0, None, 3),                           // movzx eax, byte [rdi]
        (vec![0x48, 0x8B, 0x0C, 0xC7], false, 8, 1, None, 4),                     // mov rcx, [rdi+rax*8]  (SIB with index)
        (vec![0x2E, 0x8B, 0x07], false, 4, 0, None, 3),                           // cs mov eax, [rdi]  (segment prefix counted in the length)
    ]
}

fn check(p: Plant) -> Result<(), String> {
    for (bytes, write, size, reg, imm, len) in cases() {
        let a = decode_with(&bytes, p).map_err(|e| format!("{bytes:02x?}: {e:?}"))?;
        if (a.write, a.size, a.reg, a.imm, a.len) != (write, size, reg, imm, len) {
            return Err(format!("{bytes:02x?}: got write={} size={} reg={} imm={:?} len={}", a.write, a.size, a.reg, a.imm, a.len));
        }
    }
    // loads: x86 register semantics
    let mut regs = GuestRegs { rax: 0xAAAA_BBBB_CCCC_DDDD, ..GuestRegs::default() };
    let load32 = decode_with(&[0x8B, 0x07], p).map_err(|e| format!("{e:?}"))?; // mov eax, [rdi]
    load32.load_into_with(&mut regs, 0x1234_5678, p);
    if regs.rax != 0x1234_5678 {
        return Err(format!("a 32-bit load must zero-extend, rax = {:#x}", regs.rax));
    }
    Ok(())
}

#[test]
fn every_device_access_form_decodes_to_its_meaning() {
    check(Plant::None).unwrap();
}

#[test]
fn loads_and_stores_follow_x86_register_semantics() {
    let mut regs = GuestRegs { rax: 0xAAAA_BBBB_CCCC_DDDD, rdx: 0x1122_3344_5566_7788, ..GuestRegs::default() };
    // 8-bit load keeps the rest of the register
    let a = d(&[0x8A, 0x07]);
    assert!(a.load_into(&mut regs, 0x5A));
    assert_eq!(regs.rax, 0xAAAA_BBBB_CCCC_DD5A);
    // 16-bit load keeps the upper 48 bits
    let a = d(&[0x66, 0x8B, 0x07]);
    assert!(a.load_into(&mut regs, 0xBEEF));
    assert_eq!(regs.rax, 0xAAAA_BBBB_CCCC_BEEF);
    // 32-bit load zero-extends
    let a = d(&[0x8B, 0x07]);
    assert!(a.load_into(&mut regs, 0xDEAD_BEEF));
    assert_eq!(regs.rax, 0xDEAD_BEEF);
    // movzx writes the zero-extended byte
    let a = d(&[0x0F, 0xB6, 0x07]);
    assert!(a.load_into(&mut regs, 0x1_FF));
    assert_eq!(regs.rax, 0xFF);
    // a store reads the register at the operand size; AH/DH are the high byte
    regs.rdx = 0x1122_3344_5566_7788;
    assert_eq!(d(&[0x89, 0x16]).store_value(&regs), Some(0x5566_7788));
    assert_eq!(d(&[0x88, 0x37]).store_value(&regs), Some(0x77)); // mov [rdi], dh (reg field 6 = DH, no REX)
    assert_eq!(d(&[0x40, 0x88, 0x37]).reg, 6); // with a REX prefix the same encoding is SIL
}

#[test]
fn refusals_are_named() {
    assert_eq!(decode(&[0x89, 0xC0]), Err(DecodeError::NotMemory)); // mov eax, eax
    assert_eq!(decode(&[0xF3, 0xA5]), Err(DecodeError::Unsupported(0xF3))); // rep movsd
    assert_eq!(decode(&[0x8B, 0x24, 0x25, 0, 0, 0, 0]), Err(DecodeError::BadRegister)); // mov esp, [0]
    assert_eq!(decode(&[0x8B]), Err(DecodeError::Truncated));
    assert_eq!(decode(&[0x8B, 0x05, 0x10]), Err(DecodeError::Truncated)); // disp32 cut short
    assert_eq!(decode(&[0xC7, 0x08, 0, 0, 0, 0]), Err(DecodeError::Unsupported(0xC7))); // C7 /1 is not MOV
    assert_eq!(decode(&[0x0F, 0xAF, 0x07]), Err(DecodeError::Unsupported(0xAF))); // imul
}

#[test]
fn plants_convict() {
    for p in [Plant::IgnoreRexR, Plant::NoSibDisp32, Plant::ImmNotSignExtended, Plant::LoadKeepsUpper32] {
        assert!(check(p).is_err(), "plant {p:?} must be convicted by the decode check");
    }
}

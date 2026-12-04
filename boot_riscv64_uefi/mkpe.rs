// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! mkpe: wrap the RISC-V UEFI loader ELF in a PE32+ image (machine 0x5064, subsystem EFI application), because LLVM has no RISC-V COFF writer.
//!
//! Usage: `mkpe <loader.elf> <out.efi>` (compile with `rustc -O mkpe.rs`; std host tool, no dependencies, first-party).
//!
//! The ELF is linked at base 0 starting at 0x1000 (link.ld), so an ELF address IS the image RVA, and the PE uses file alignment = section alignment = 4 KiB, so a section's file
//! offset IS its RVA: the file is the header page followed by the memory image. Facts: the Microsoft PE/COFF specification (DOS header, PE signature, COFF header, PE32+ optional
//! header, section table, base-relocation directory) and the UEFI specification (machine type 0x5064 for RISC-V 64, subsystem 10 for an application); the ELF64 gABI for the input.
//!
//! WHY IT REFUSES. The image carries NO real relocation fix-ups (the `.reloc` section holds one empty block, which the UEFI loader accepts and which makes the image relocatable in
//! form), so it is only correct if its code is position independent. The linker was run with `--emit-relocs`; this tool walks every RELA record that targets a loaded section
//! and exits non-zero, naming the section and offset, on any ABSOLUTE relocation (R_RISCV_32/64, HI20/LO12_I/LO12_S). A PC-relative one is fine: the linker already resolved it.
use std::{env, fs, process};

fn u16at(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}
fn u32at(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}
fn u64at(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}
fn put16(v: &mut Vec<u8>, x: u16) {
    v.extend_from_slice(&x.to_le_bytes());
}
fn put32(v: &mut Vec<u8>, x: u32) {
    v.extend_from_slice(&x.to_le_bytes());
}
fn put64(v: &mut Vec<u8>, x: u64) {
    v.extend_from_slice(&x.to_le_bytes());
}
fn fail(msg: &str) -> ! {
    eprintln!("mkpe: {msg}");
    process::exit(1);
}

const PAGE: u64 = 0x1000;
fn up(x: u64) -> u64 {
    (x + PAGE - 1) & !(PAGE - 1)
}

struct Sect {
    name: String,
    rva: u64,
    size: u64,
    flags: u64,
    typ: u32,
    off: usize,
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        fail("usage: mkpe <loader.elf> <out.efi>");
    }
    let elf = fs::read(&args[1]).unwrap_or_else(|e| fail(&format!("cannot read {}: {e}", args[1])));
    if elf.len() < 64 || &elf[0..4] != b"\x7fELF" || elf[4] != 2 || elf[5] != 1 {
        fail("not a little-endian ELF64");
    }
    if u16at(&elf, 18) != 243 {
        fail("not a RISC-V ELF (e_machine != 243)");
    }
    let entry = u64at(&elf, 24);
    let shoff = u64at(&elf, 40) as usize;
    let shentsize = u16at(&elf, 58) as usize;
    let shnum = u16at(&elf, 60) as usize;
    let shstrndx = u16at(&elf, 62) as usize;
    let sh = |i: usize| shoff + i * shentsize;
    let stroff = u64at(&elf, sh(shstrndx) + 24) as usize;
    let name_of = |i: usize| -> String {
        let n = u32at(&elf, sh(i)) as usize;
        let s = &elf[stroff + n..];
        String::from_utf8_lossy(&s[..s.iter().position(|&c| c == 0).unwrap_or(0)]).to_string()
    };
    let mut loaded: Vec<(usize, Sect)> = Vec::new();
    for i in 0..shnum {
        let flags = u64at(&elf, sh(i) + 8);
        let addr = u64at(&elf, sh(i) + 16);
        let typ = u32at(&elf, sh(i) + 4);
        if flags & 2 != 0 && addr != 0 {
            loaded.push((i, Sect { name: name_of(i), rva: addr, size: u64at(&elf, sh(i) + 32), flags, typ, off: u64at(&elf, sh(i) + 24) as usize }));
        }
    }
    if loaded.is_empty() {
        fail("no loaded sections");
    }
    // 1. the position-independence check: no absolute relocation may target a loaded section
    let mut abs = 0usize;
    for i in 0..shnum {
        if u32at(&elf, sh(i) + 4) != 4 {
            continue; // not SHT_RELA
        }
        let target = u32at(&elf, sh(i) + 44) as usize;
        let Some((_, t)) = loaded.iter().find(|(ix, _)| *ix == target) else { continue };
        let (off, size) = (u64at(&elf, sh(i) + 24) as usize, u64at(&elf, sh(i) + 32) as usize);
        for k in 0..size / 24 {
            let r_off = u64at(&elf, off + k * 24);
            let ty = (u64at(&elf, off + k * 24 + 8) & 0xffff_ffff) as u32;
            if matches!(ty, 1 | 2 | 26 | 27 | 28) {
                eprintln!("mkpe: ABSOLUTE relocation type {ty} in {} at {:#x}: the image would only run at its link address", t.name, r_off);
                abs += 1;
            }
        }
    }
    if abs > 0 {
        fail(&format!("{abs} absolute relocation(s): refusing to write a PE that only works at one address"));
    }
    // 2. the section table: one PE section per loaded ELF section, then .reloc
    let mut secs: Vec<&Sect> = loaded.iter().map(|(_, s)| s).collect();
    secs.sort_by_key(|s| s.rva);
    if secs[0].rva < PAGE {
        fail("a section starts below 0x1000: the first page is the PE header");
    }
    let last_end = secs.iter().map(|s| up(s.rva + s.size)).max().unwrap();
    let reloc_rva = last_end;
    let size_of_image = reloc_rva + PAGE;
    let nsec = secs.len() + 1;
    let (mut size_code, mut size_idata) = (0u64, 0u64);
    for s in &secs {
        if s.flags & 4 != 0 {
            size_code += up(s.size);
        } else {
            size_idata += up(s.size);
        }
    }
    let base_of_code = secs.iter().filter(|s| s.flags & 4 != 0).map(|s| s.rva).min().unwrap_or(PAGE);
    if entry < base_of_code {
        fail("the entry point is below the code section");
    }

    let mut h: Vec<u8> = Vec::new();
    // DOS header: "MZ", e_lfanew at 0x3c = 0x40
    h.extend_from_slice(b"MZ");
    h.resize(0x3c, 0);
    put32(&mut h, 0x40);
    // PE signature + COFF header
    h.extend_from_slice(b"PE\0\0");
    put16(&mut h, 0x5064); // Machine: RISCV64
    put16(&mut h, nsec as u16);
    put32(&mut h, 0); // TimeDateStamp
    put32(&mut h, 0); // PointerToSymbolTable
    put32(&mut h, 0); // NumberOfSymbols
    put16(&mut h, 0xF0); // SizeOfOptionalHeader (PE32+: 112 + 16 data directories x 8)
    put16(&mut h, 0x0206); // EXECUTABLE_IMAGE | LINE_NUMS_STRIPPED | DEBUG_STRIPPED (NOT RELOCS_STRIPPED)
    // PE32+ optional header
    put16(&mut h, 0x20b);
    h.push(0);
    h.push(0); // linker version
    put32(&mut h, size_code as u32);
    put32(&mut h, size_idata as u32);
    put32(&mut h, 0); // SizeOfUninitializedData
    put32(&mut h, entry as u32);
    put32(&mut h, base_of_code as u32);
    put64(&mut h, 0); // ImageBase
    put32(&mut h, PAGE as u32); // SectionAlignment
    put32(&mut h, PAGE as u32); // FileAlignment
    for _ in 0..6 {
        put16(&mut h, 0); // OS, image, subsystem versions
    }
    put32(&mut h, 0); // Win32VersionValue
    put32(&mut h, size_of_image as u32);
    put32(&mut h, PAGE as u32); // SizeOfHeaders
    put32(&mut h, 0); // CheckSum
    put16(&mut h, 10); // Subsystem: EFI application
    put16(&mut h, 0); // DllCharacteristics
    for _ in 0..4 {
        put64(&mut h, 0); // stack and heap reserve/commit
    }
    put32(&mut h, 0); // LoaderFlags
    put32(&mut h, 16); // NumberOfRvaAndSizes
    for d in 0..16 {
        if d == 5 {
            put32(&mut h, reloc_rva as u32);
            put32(&mut h, 8);
        } else {
            put64(&mut h, 0);
        }
    }
    // section table
    let mut sec_hdr = |name: &str, rva: u64, vsize: u64, raw: u64, chars: u32| {
        let mut n = [0u8; 8];
        n[..name.len().min(8)].copy_from_slice(&name.as_bytes()[..name.len().min(8)]);
        h.extend_from_slice(&n);
        put32(&mut h, vsize as u32);
        put32(&mut h, rva as u32);
        put32(&mut h, raw as u32);
        put32(&mut h, rva as u32); // PointerToRawData = RVA
        put32(&mut h, 0);
        put32(&mut h, 0);
        put16(&mut h, 0);
        put16(&mut h, 0);
        put32(&mut h, chars);
    };
    for s in &secs {
        let chars = if s.flags & 4 != 0 {
            0x6000_0020 // CODE | EXECUTE | READ
        } else if s.flags & 1 != 0 {
            0xC000_0040 // INITIALIZED_DATA | READ | WRITE
        } else {
            0x4000_0040 // INITIALIZED_DATA | READ
        };
        let nm = if s.flags & 4 != 0 { ".text" } else if s.flags & 1 != 0 { ".data" } else { ".rdata" };
        sec_hdr(nm, s.rva, s.size, up(s.size), chars);
    }
    sec_hdr(".reloc", reloc_rva, 8, PAGE, 0x4200_0040); // INITIALIZED_DATA | DISCARDABLE | READ
    if h.len() as u64 > PAGE {
        fail("the PE header does not fit its page");
    }
    h.resize(PAGE as usize, 0);
    // the memory image
    let mut img = vec![0u8; (size_of_image - PAGE) as usize];
    for s in &secs {
        if s.typ == 8 {
            continue; // NOBITS: zeros
        }
        let dst = (s.rva - PAGE) as usize;
        img[dst..dst + s.size as usize].copy_from_slice(&elf[s.off..s.off + s.size as usize]);
    }
    // the .reloc section: ONE empty block (page RVA 0, block size 8, no entries)
    let r = (reloc_rva - PAGE) as usize;
    img[r + 4..r + 8].copy_from_slice(&8u32.to_le_bytes());
    let mut out = h;
    out.extend_from_slice(&img);
    fs::write(&args[2], &out).unwrap_or_else(|e| fail(&format!("cannot write {}: {e}", args[2])));
    println!("mkpe: wrote {} ({} bytes): machine 0x5064, EFI application, entry RVA {:#x}, {} sections, no absolute relocations", args[2], out.len(), entry, nsec);
}

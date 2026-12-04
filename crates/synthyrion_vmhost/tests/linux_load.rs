// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U2 evidence (HOST tests): the Linux boot-protocol loader against synthetic bzImages (every refusal, every placement, every field of the zero page, the GDT and the identity
//! page tables walked back out of guest memory) and, `--ignored`, against the REAL Ubuntu kernel in `<local>\30_guests\linux`. Host evidence: this proves the layout the guest is
//! handed, not that Linux runs.

use synthyrion_vmhost::linux::{load, parse, ImageInfo, LoadError, Plant, CMDLINE_GPA, GDT_GPA, PML4_GPA, ZERO_PAGE_GPA};
use synthyrion_vmhost::mem::{FlatRam, GuestMemory};

const RAM: u64 = 32 << 20;

fn put16(b: &mut [u8], o: usize, v: u16) {
    b[o..o + 2].copy_from_slice(&v.to_le_bytes());
}
fn put32(b: &mut [u8], o: usize, v: u32) {
    b[o..o + 4].copy_from_slice(&v.to_le_bytes());
}
fn put64(b: &mut [u8], o: usize, v: u64) {
    b[o..o + 8].copy_from_slice(&v.to_le_bytes());
}

/// A synthetic bzImage: `setup_sects` setup sectors, then `kernel_len` bytes of "kernel" (a counting pattern).
fn bzimage(kernel_len: usize) -> Vec<u8> {
    let setup_sects = 4usize;
    let mut b = vec![0u8; (setup_sects + 1) * 512 + kernel_len];
    b[0x1F1] = setup_sects as u8;
    put16(&mut b, 0x1FE, 0xAA55);
    b[0x200] = 0xEB; // jmp short
    b[0x201] = 0x66; // header ends at 0x202 + 0x66
    put32(&mut b, 0x202, 0x5372_6448);
    put16(&mut b, 0x206, 0x020F);
    b[0x211] = 1; // LOADED_HIGH
    put32(&mut b, 0x22C, 0x7FFF_FFFF); // initrd_addr_max
    put32(&mut b, 0x230, 0x20_0000); // kernel_alignment 2 MiB
    b[0x234] = 1; // relocatable
    put16(&mut b, 0x236, 1); // XLF_KERNEL_64
    put32(&mut b, 0x238, 2048); // cmdline_size
    put64(&mut b, 0x258, 0x100_0000); // pref_address 16 MiB
    put32(&mut b, 0x260, 0x40_0000); // init_size 4 MiB
    let off = (setup_sects + 1) * 512;
    for (i, x) in b[off..].iter_mut().enumerate() {
        *x = (i % 251) as u8;
    }
    b
}

fn ram() -> FlatRam {
    let mut r = FlatRam::new(0, RAM as usize);
    // pre-fill with 0xFF so "the loader wrote a zero" is distinguishable from "the loader wrote nothing"
    r.write(0, &vec![0xFF; RAM as usize]).unwrap();
    r
}

fn rd(m: &FlatRam, gpa: u64, n: usize) -> Vec<u8> {
    let mut v = vec![0u8; n];
    m.read(gpa, &mut v).unwrap();
    v
}
fn rd32(m: &FlatRam, gpa: u64) -> u32 {
    u32::from_le_bytes(rd(m, gpa, 4).try_into().unwrap())
}
fn rd64(m: &FlatRam, gpa: u64) -> u64 {
    u64::from_le_bytes(rd(m, gpa, 8).try_into().unwrap())
}

/// Walk the identity tables out of guest memory: the physical address `va` translates to (2 MiB pages), or `None`.
fn walk(m: &FlatRam, cr3: u64, va: u64) -> Option<u64> {
    let pml4e = rd64(m, cr3 + ((va >> 39) & 0x1FF) * 8);
    if pml4e & 1 == 0 {
        return None;
    }
    let pdpte = rd64(m, (pml4e & 0x000F_FFFF_FFFF_F000) + ((va >> 30) & 0x1FF) * 8);
    if pdpte & 1 == 0 {
        return None;
    }
    let pde = rd64(m, (pdpte & 0x000F_FFFF_FFFF_F000) + ((va >> 21) & 0x1FF) * 8);
    if pde & 1 == 0 || pde & 0x80 == 0 {
        return None;
    }
    Some((pde & 0x000F_FFFF_FFE0_0000) + (va & 0x1F_FFFF))
}

/// What a correct loader leaves in memory, checked from the memory alone. Returns the first property that fails.
fn check(plant: Plant) -> Result<(), String> {
    let bz = bzimage(300_000);
    let initrd: Vec<u8> = (0..70_000u32).map(|i| (i * 7) as u8).collect();
    let cmd = b"console=ttyS0 earlyprintk=serial,ttyS0 root=/dev/ram0";
    let mut m = ram();
    let info = parse(&bz).map_err(|e| format!("{e:?}"))?;
    let l = load(&mut m, RAM, &bz, &initrd, cmd, plant).map_err(|e| format!("load refused: {e:?}"))?;
    // the kernel: aligned, byte-identical, and the entry is its 64-bit entry
    if l.kernel_gpa % u64::from(info.kernel_alignment) != 0 {
        return Err(format!("kernel at {:#x} is not {:#x}-aligned", l.kernel_gpa, info.kernel_alignment));
    }
    if rd(&m, l.kernel_gpa, bz.len() - info.kernel_off) != bz[info.kernel_off..] {
        return Err("the protected-mode kernel is not in memory byte for byte".into());
    }
    if l.entry_rip != l.kernel_gpa + 0x200 {
        return Err("the entry is not the 64-bit entry (+0x200)".into());
    }
    // the initramfs: below initrd_addr_max, page-aligned, clear of the kernel, byte-identical, and named in the zero page
    if l.initrd_gpa + l.initrd_len > 0x8000_0000 {
        return Err(format!("the initramfs ends at {:#x}, above initrd_addr_max", l.initrd_gpa + l.initrd_len));
    }
    if l.initrd_gpa & 0xFFF != 0 || l.initrd_gpa < l.kernel_gpa + u64::from(info.init_size) {
        return Err("the initramfs is misaligned or overlaps the kernel's init area".into());
    }
    if rd(&m, l.initrd_gpa, initrd.len()) != initrd {
        return Err("the initramfs is not in memory byte for byte".into());
    }
    // the command line: present and NUL-terminated
    if rd(&m, CMDLINE_GPA, cmd.len()) != cmd || rd(&m, CMDLINE_GPA + cmd.len() as u64, 1) != [0] {
        return Err("the command line is missing or not NUL-terminated".into());
    }
    // the zero page
    let zp = ZERO_PAGE_GPA;
    if l.zero_page != zp || rd32(&m, zp + 0x202) != 0x5372_6448 {
        return Err("the zero page does not carry the setup header".into());
    }
    if rd32(&m, zp + 0x228) != CMDLINE_GPA as u32 || rd32(&m, zp + 0x218) != l.initrd_gpa as u32 || rd32(&m, zp + 0x21C) != initrd.len() as u32 {
        return Err("cmd_line_ptr / ramdisk_image / ramdisk_size are wrong".into());
    }
    if rd(&m, zp + 0x210, 1) != [0xFF] {
        return Err("type_of_loader is not 0xFF".into());
    }
    // the E820 map: two RAM entries, the second ends exactly at the top of RAM
    if rd(&m, zp + 0x1E8, 1) != [2] {
        return Err("e820_entries != 2".into());
    }
    let (a1, s1, t1) = (rd64(&m, zp + 0x2D0 + 20), rd64(&m, zp + 0x2D0 + 28), rd32(&m, zp + 0x2D0 + 36));
    if (a1, a1 + s1, t1) != (0x10_0000, RAM, 1) {
        return Err(format!("the high RAM entry is {a1:#x}+{s1:#x} type {t1}"));
    }
    // the GDT: __BOOT_CS (0x10) is a 64-bit code segment, __BOOT_DS (0x18) a data segment
    if l.gdt_base != GDT_GPA || l.gdt_limit != 31 || rd64(&m, GDT_GPA + 0x10) != 0x00AF_9A00_0000_FFFF || rd64(&m, GDT_GPA + 0x18) != 0x00CF_9200_0000_FFFF {
        return Err("the GDT is wrong".into());
    }
    // the identity map covers every region the guest is told about, and nothing beyond RAM's last GiB
    if l.cr3 != PML4_GPA {
        return Err("cr3".into());
    }
    for va in [0u64, 0x7000, 0x9000, 0x2_0000, l.kernel_gpa, l.kernel_gpa + 0x1234, l.initrd_gpa, l.initrd_gpa + l.initrd_len - 1, RAM - 1] {
        if walk(&m, l.cr3, va) != Some(va) {
            return Err(format!("the identity map does not translate {va:#x} to itself: {:?}", walk(&m, l.cr3, va)));
        }
    }
    if walk(&m, l.cr3, 5 << 30).is_some() {
        return Err("an address 5 GiB up translates".into());
    }
    Ok(())
}

#[test]
fn a_correct_loader_lays_the_guest_out_exactly() {
    assert_eq!(check(Plant::None), Ok(()));
}

#[test]
fn parse_reads_the_header_fields() {
    let i: ImageInfo = parse(&bzimage(10_000)).unwrap();
    assert_eq!((i.version, i.setup_sects, i.kernel_alignment, i.pref_address, i.init_size, i.cmdline_size), (0x020F, 4, 0x20_0000, 0x100_0000, 0x40_0000, 2048));
    assert!(i.relocatable);
    assert_eq!((i.kernel_off, i.kernel_len), (5 * 512, 10_000));
    assert_eq!(i.header_len, 0x202 + 0x66 - 0x1F1);
}

#[test]
fn setup_sects_zero_means_four() {
    let mut b = bzimage(1000);
    b[0x1F1] = 0;
    assert_eq!(parse(&b).unwrap().setup_sects, 4);
}

#[test]
fn every_malformed_image_is_refused_by_name() {
    let good = bzimage(5000);
    let mut b = good.clone();
    b[0x1FE] = 0;
    assert_eq!(parse(&b).err(), Some(LoadError::BadBootFlag));
    let mut b = good.clone();
    b[0x203] = b'X';
    assert_eq!(parse(&b).err(), Some(LoadError::NoHdrS));
    let mut b = good.clone();
    put16(&mut b, 0x206, 0x0204);
    assert_eq!(parse(&b).err(), Some(LoadError::ProtocolTooOld { have: 0x0204, need: 0x020C }));
    let mut b = good.clone();
    put16(&mut b, 0x236, 0);
    assert_eq!(parse(&b).err(), Some(LoadError::No64BitEntry));
    let mut b = good.clone();
    b[0x211] = 0;
    assert_eq!(parse(&b).err(), Some(LoadError::NotLoadedHigh));
    assert_eq!(parse(&good[..0x100]).err(), Some(LoadError::TooShort));
    assert_eq!(parse(&good[..5 * 512]).err(), Some(LoadError::TruncatedKernel));
}

#[test]
fn what_does_not_fit_is_refused_not_wrapped() {
    let bz = bzimage(300_000);
    // RAM that cannot hold the kernel's init area at 16 MiB
    let mut small = FlatRam::new(0, 8 << 20);
    assert_eq!(load(&mut small, 8 << 20, &bz, &[], b"x", Plant::None).err(), Some(LoadError::RamTooSmall));
    // a command line as long as cmdline_size
    let mut m = ram();
    assert_eq!(load(&mut m, RAM, &bz, &[], &vec![b'a'; 2048], Plant::None).err(), Some(LoadError::CmdlineTooLong));
    // an initramfs larger than RAM
    let huge = vec![0u8; (RAM + 1) as usize];
    let mut m = ram();
    assert_eq!(load(&mut m, RAM, &bz, &huge, b"x", Plant::None).err(), Some(LoadError::RamTooSmall));
    // an initramfs that would have to sit above a LOW initrd_addr_max
    let mut low = bzimage(300_000);
    put32(&mut low, 0x22C, 0x180_0000); // initrd_addr_max = 24 MiB - 1 ... kernel init area ends at 20 MiB
    let initrd = vec![1u8; 6 << 20];
    let mut m = ram();
    assert_eq!(load(&mut m, RAM, &low, &initrd, b"x", Plant::None).err(), Some(LoadError::RamTooSmall), "6 MiB below 24 MiB collides with the init area (ends 20 MiB)");
    let initrd = vec![1u8; 30 << 20];
    let mut m = ram();
    assert_eq!(load(&mut m, RAM, &low, &initrd, b"x", Plant::None).err(), Some(LoadError::InitrdAboveMax));
}

#[test]
fn an_unaligned_address_overflow_is_refused() {
    let mut b = bzimage(1000);
    put64(&mut b, 0x258, u64::MAX - 0x1000);
    let mut m = ram();
    assert!(load(&mut m, RAM, &b, &[], b"x", Plant::None).is_err());
}

/// PLANTS: each broken loader must be convicted by `check` (or by its refusal), so the check is known to be able to fail.
#[test]
fn plants_are_convicted() {
    for (plant, why) in [
        (Plant::MisalignKernel, "the kernel is not aligned"),
        (Plant::NoCmdlineNul, "the command line has no NUL"),
    ] {
        assert!(check(plant).is_err(), "PLANT {plant:?} ({why}) was NOT convicted");
    }
    // the initrd ceiling: a ram much larger than initrd_addr_max, kernel low, initrd forced to the top of RAM
    let mut bz = bzimage(300_000);
    put32(&mut bz, 0x22C, 0x0300_0000); // initrd_addr_max 48 MiB
    let big: u64 = 128 << 20;
    let mut m = FlatRam::new(0, big as usize);
    let l = load(&mut m, big, &bz, &[7u8; 5000], b"x", Plant::IgnoreInitrdMax).unwrap();
    assert!(l.initrd_gpa + l.initrd_len > 0x0300_0001, "the planted loader put the initramfs above initrd_addr_max, which is what the real one refuses");
    let mut m = FlatRam::new(0, big as usize);
    let l = load(&mut m, big, &bz, &[7u8; 5000], b"x", Plant::None).unwrap();
    assert!(l.initrd_gpa + l.initrd_len <= 0x0300_0001);
    // init_size: the planted loader accepts a RAM the kernel's init area does not fit
    let mut small = FlatRam::new(0, 18 << 20);
    assert!(load(&mut small, 18 << 20, &bzimage(300_000), &[], b"x", Plant::IgnoreInitSize).is_ok(), "the planted loader accepts it");
    let mut small = FlatRam::new(0, 18 << 20);
    assert_eq!(load(&mut small, 18 << 20, &bzimage(300_000), &[], b"x", Plant::None).err(), Some(LoadError::RamTooSmall));
}

/// The real Ubuntu kernel (run with `-- --ignored`; needs `<local>\30_guests\linux`). Host evidence about the header and the layout only.
#[test]
#[ignore = "needs the downloaded guest kernel in <local>/30_guests/linux (30_guests/linux/README.md)"]
fn the_real_ubuntu_kernel_parses_and_lays_out() {
    let dir = std::env::var("SYNTHYRION_LINUX_GUEST_DIR").unwrap_or_else(|_| "<local>/30_guests/linux".into());
    let bz = std::fs::read(format!("{dir}/vmlinuz-7.0.0-42-generic")).expect("the guest kernel is missing: see 30_guests/linux/README.md");
    let initrd = std::fs::read(format!("{dir}/initramfs-synt-busybox.cpio.gz")).expect("the guest initramfs is missing");
    let i = parse(&bz).expect("the real header parses");
    eprintln!("REAL KERNEL header: {i:#x?}");
    assert!(i.version >= 0x020F && i.relocatable && i.xloadflags & 1 == 1);
    let ram_len: u64 = 512 << 20;
    let mut m = FlatRam::new(0, ram_len as usize);
    let l = load(&mut m, ram_len, &bz, &initrd, b"console=ttyS0 earlyprintk=serial,ttyS0 rdinit=/init", Plant::None).expect("the real kernel lays out in 512 MiB");
    eprintln!("REAL KERNEL layout: {l:#x?}");
    assert_eq!(l.kernel_gpa % u64::from(i.kernel_alignment), 0);
    assert_eq!(rd(&m, l.kernel_gpa, 64), bz[i.kernel_off..i.kernel_off + 64]);
    assert_eq!(rd(&m, l.initrd_gpa, initrd.len()), initrd);
    assert_eq!(walk(&m, l.cr3, l.kernel_gpa + 0x200), Some(l.kernel_gpa + 0x200));
}

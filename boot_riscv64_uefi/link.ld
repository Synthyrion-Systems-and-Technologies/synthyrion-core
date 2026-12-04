/* The RISC-V UEFI loader, linked at base 0 so every address in the ELF is also its RVA in the PE32+ image mkpe.rs builds. The first page is the PE header (file offset = RVA,
   file alignment = section alignment = 4 KiB), so the sections start at 0x1000. Code, read-only data (strings and the embedded kernel) and writable data are separate output
   sections so the PE can mark them execute / read / read-write. The loader keeps no mutable statics except the small memory-map buffer in .data. */
ENTRY(efi_main)
SECTIONS {
    . = 0x1000;
    .text : ALIGN(4096) { *(.text.efi_main) *(.text .text.*) }
    .rodata : ALIGN(4096) { *(.rodata .rodata.*) *(.srodata .srodata.*) *(.rodata.kernel) }
    .data : ALIGN(4096) { *(.data .data.*) *(.sdata .sdata.*) *(.bss .bss.*) *(.sbss .sbss.*) *(COMMON) . = ALIGN(4096); }
    /DISCARD/ : { *(.comment) *(.eh_frame*) *(.note*) }
}

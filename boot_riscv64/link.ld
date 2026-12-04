/* SYNTHYRION OS riscv64 bring-up image. QEMU `virt` puts RAM at 0x8000_0000; OpenSBI (fw_dynamic) occupies the first 2 MiB and jumps to the kernel at 0x8020_0000 in S-mode
   with a0 = hart id and a1 = the device-tree address. Layout facts: QEMU hw/riscv/virt.c memory map (ns16550 0x1000_0000, RAM 0x8000_0000) and the OpenSBI boot convention.
   Every section starts on a 4 KiB boundary (the ALIGN is an OUTPUT SECTION attribute) so the Sv39 page tables can give each its own permissions
   (text read+execute, rodata read-only, data/bss read+write, never both writable and executable). */
ENTRY(_start)
MEMORY { RAM (rwx) : ORIGIN = 0x80200000, LENGTH = 126M }
SECTIONS {
    .text.boot : { KEEP(*(.text.boot)) } > RAM
    .text : { *(.text .text.*) } > RAM
    .rodata : ALIGN(4096) { *(.rodata .rodata.*) *(.srodata .srodata.*) } > RAM
    .data : ALIGN(4096) { *(.data .data.*) *(.sdata .sdata.*) } > RAM
    .bss (NOLOAD) : ALIGN(4096) {
        __bss_start = .;
        *(.sbss .sbss.*) *(.bss .bss.*) *(COMMON)
        . = ALIGN(16);
        __bss_end = .;
    } > RAM
    __text_start = ADDR(.text.boot);
    __text_end = ADDR(.rodata);
    __rodata_start = ADDR(.rodata);
    __rodata_end = ADDR(.data);
    __data_start = ADDR(.data);
    . = ALIGN(4096);
    __data_end = .;
    __stack_bottom = .;
    . += 512K;
    __stack_top = .;
    __heap_start = .;
    . += 32M;
    __heap_end = .;
    __image_size = __bss_end - 0x80200000;
    /DISCARD/ : { *(.comment) *(.eh_frame*) }
}

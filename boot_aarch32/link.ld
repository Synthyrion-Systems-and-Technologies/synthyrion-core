/* SYNTHYRION OS AArch32 bring-up image. The image is run as a RAW BINARY (llvm-objcopy -O binary): QEMU loads a raw kernel at RAM base + 0x10000 and, because it treats it as a Linux-style image, hands the device-tree address in r2 (an ELF gets r2 = 0, measured).
   The ELF-less image is started at its first byte with r0 = 0, r1 = machine id, r2 = the device-tree address.
   Every section starts on a 4 KiB boundary (the ALIGN is an OUTPUT SECTION attribute) so the page tables can give each its own permissions
   (text read+execute, rodata read-only, data/bss/stack read-write no-execute; never both writable and executable). */
ENTRY(_start)
MEMORY { RAM (rwx) : ORIGIN = 0x40010000, LENGTH = 128M }
SECTIONS {
    .text.boot : { KEEP(*(.text.boot)) } > RAM
    .text : { *(.text .text.*) } > RAM
    .rodata : ALIGN(4096) { *(.rodata .rodata.*) } > RAM
    .data : ALIGN(4096) { *(.data .data.*) } > RAM
    .bss (NOLOAD) : ALIGN(4096) {
        __bss_start = .;
        *(.bss .bss.*) *(COMMON)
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
    /* one 16 KiB stack per exception mode (abort, undefined, irq): the exception stubs build their frame on the mode's own banked sp */
    __abt_stack_top = . + 16K;
    . += 16K;
    __und_stack_top = . + 16K;
    . += 16K;
    __irq_stack_top = . + 16K;
    . += 16K;
    __heap_start = .;
    . += 32M;
    __heap_end = .;
    /DISCARD/ : { *(.comment) *(.eh_frame*) *(.ARM.exidx*) *(.ARM.extab*) }
}

/* SYNTHYRION OS aarch64 bring-up image. QEMU `virt` puts RAM at 0x4000_0000; the kernel loads at +512 KiB
   (0x4008_0000), the conventional offset that leaves the first 512 KiB for the device tree QEMU
   places at RAM base. Layout facts: QEMU hw/arm/virt.c memory map (PL011 0x0900_0000, RAM 0x4000_0000).
   B17: every section starts on a 4 KiB boundary (the ALIGN is an OUTPUT SECTION attribute: with a `> RAM` placement a free-standing `. = ALIGN()` does not move the next
   section, which put .data inside the last read-only page and was caught by the first write to it) so the page tables can give each its own permissions
   (text read+execute, rodata read-only, data/bss read+write, never both writable and executable). */
ENTRY(_start)
MEMORY { RAM (rwx) : ORIGIN = 0x40080000, LENGTH = 128M }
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
    /* HEAP-1: the heap region is the `.heap` section (the static `HEAP` in main.rs, 32 MiB + 64 KiB of alignment slack), placed where the old bump arena was: after the stack, outside the image page table. NOLOAD: the Image file does not grow. */
    /* The address is explicit: with only `> RAM` and a `. += 512K` that sits outside any section, lld placed `.heap` AT `__stack_bottom` (measured: the first allocation formatted the heap over the live stack, return addresses became 0, ELR=0), so the section starts at `__stack_top` by name and the ASSERT below makes any future reordering a LINK error. */
    .heap __stack_top (NOLOAD) : {
        __heap_start = .;
        KEEP(*(.heap))
        __heap_end = .;
    } > RAM
    ASSERT(__heap_start >= __stack_top, "the .heap section overlaps the stack")
    __image_size = __bss_end - 0x40080000;
    /DISCARD/ : { *(.comment) *(.eh_frame*) }
}

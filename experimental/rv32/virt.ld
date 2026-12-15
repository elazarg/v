OUTPUT_ARCH(riscv)
ENTRY(_start)

/* QEMU virt loads the ELF into RAM. Keep the entire image in its first 16 KiB. */
MEMORY { ram (rwx) : ORIGIN = 0x80000000, LENGTH = 16K }
SECTIONS {
  .text : { KEEP(*(.text.boot)) *(.text .text.*) } >ram
  .rodata : { *(.rodata .rodata.* .srodata .srodata.*) } >ram
  .data : { *(.data .data.* .sdata .sdata.*) } >ram
  .bss (NOLOAD) : ALIGN(4) {
    __zero_start = .;
    *(.bss .bss.* .sbss .sbss.* COMMON)
    . = ALIGN(4);
    __zero_end = .;
  } >ram
  .stack (NOLOAD) : ALIGN(16) {
    __stack_base = .;
    . += STACK_BYTES;
    __stack_top = .;
  } >ram
}

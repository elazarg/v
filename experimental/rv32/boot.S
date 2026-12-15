.section .text.boot,"ax"
.globl _start
_start:
    bnez a0, .Lpark
    la t0, __zero_start
    la t1, __zero_end
.Lzero:
    bgeu t0, t1, .Lstack
    sw zero, 0(t0)
    addi t0, t0, 4
    j .Lzero
.Lstack:
    la sp, __stack_top
#ifdef AUDIT
    la t0, __stack_base
    li t1, 0xa5a5a5a5
.Lfill:
    sw t1, 0(t0)
    addi t0, t0, 4
    bltu t0, sp, .Lfill
#endif
    call run
.Lpark:
    wfi
    j .Lpark

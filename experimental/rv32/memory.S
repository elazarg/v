/* LLVM can turn a clearing scan into a call even with -ffreestanding.
   This RV32 leaf uses only caller-saved registers and returns the original
   address in a0. The linker discards it when no kernel needs it. */
.section .text.memset,"ax"
.globl memset
.type memset,@function
memset:
    mv t0, a0
    beqz a2, .Ldone
.Lbyte:
    sb a1, 0(t0)
    addi t0, t0, 1
    addi a2, a2, -1
    bnez a2, .Lbyte
.Ldone:
    ret
.size memset, .-memset

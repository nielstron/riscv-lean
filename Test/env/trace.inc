# Shared macros of the tracing test programs. Numbers are the Linux riscv64 values, as in a
# compiled program: system calls (asm-generic/unistd.h), open flags (asm-generic/fcntl.h).
        .option norvc
        .text
        .globl _start
        .macro SYS nr
        li a7, \nr
        ecall
        .endm
# write the 8 little-endian bytes of a0 to stdout; preserves a0, clobbers s11, a1, a2, a7
        .macro TRACE
        mv s11, a0
        sd a0, -8(sp)
        li a0, 1
        addi a1, sp, -8
        li a2, 8
        li a7, 64
        ecall
        mv a0, s11
        .endm
# system call, then TRACE its result
        .macro TSYS nr
        SYS \nr
        TRACE
        .endm
# a0 = AT_FDCWD, a1 = path
        .macro AT path
        li a0, -100
        lla a1, \path
        .endm

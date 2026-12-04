# write(1, 0x5000, 4): the buffer is not mapped, so the run ends with wildAccess.
        .option norvc
        .text
        .globl _start
        .macro SYS nr
        li a7, \nr
        ecall
        .endm
_start:
        li a0, 1
        li a1, 0x5000
        li a2, 4
        SYS 64
        li a0, 0
        SYS 93

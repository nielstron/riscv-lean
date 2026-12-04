# Create "../x": leaves the program's root, so the run is unsupported (openat).
        .option norvc
        .text
        .globl _start
        .macro SYS nr
        li a7, \nr
        ecall
        .endm
_start:
        li a0, -100
        lla a1, s_x
        li a2, 0101
        li a3, 0644
        SYS 56
        li a0, 0
        SYS 93
s_x:    .asciz "../x"

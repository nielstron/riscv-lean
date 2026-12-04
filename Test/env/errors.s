# unlinkat(AT_FDCWD, "nope", 0) fails with ENOENT; exit with the errno (2).
        .option norvc
        .text
        .globl _start
        .macro SYS nr
        li a7, \nr
        ecall
        .endm
_start:
        li a0, -100
        lla a1, s_nope
        li a2, 0
        SYS 35
        neg a0, a0
        SYS 93
s_nope: .asciz "nope"

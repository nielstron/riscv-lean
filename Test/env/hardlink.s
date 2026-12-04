# Print the file "in.txt" of the initial tree, then hard-link it as "copy" and exit 0.
        .option norvc
        .text
        .globl _start
        .macro SYS nr
        li a7, \nr
        ecall
        .endm
_start:
        addi s2, sp, -64
        li a0, -100
        lla a1, s_in
        li a2, 0
        SYS 56
        mv s0, a0
        mv a0, s0
        mv a1, s2
        li a2, 64
        SYS 63
        mv a2, a0
        li a0, 1
        mv a1, s2
        SYS 64
        li a0, -100
        lla a1, s_in
        li a2, -100
        lla a3, s_copy
        li a4, 0
        SYS 37
        SYS 93
s_in:   .asciz "in.txt"
s_copy: .asciz "copy"

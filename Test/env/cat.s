# Copy stdin to stdout in 7-byte reads (a pipe read may return fewer bytes), exit 0.
        .option norvc
        .text
        .globl _start
        .macro SYS nr
        li a7, \nr
        ecall
        .endm
_start:
        addi s2, sp, -64
loop:   li a0, 0
        mv a1, s2
        li a2, 7
        SYS 63
        beqz a0, done
        mv a2, a0
        li a0, 1
        mv a1, s2
        SYS 64
        j loop
done:   li a0, 0
        SYS 93

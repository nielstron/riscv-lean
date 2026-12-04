# mkdir a, b, a/d; rename a/d b/d; mkdir b/d/../x. SibylFS keeps d's old parent (exclusion E1),
# so the last mkdir is unsupported.
        .option norvc
        .text
        .globl _start
        .macro SYS nr
        li a7, \nr
        ecall
        .endm
        .macro MKDIR sym
        li a0, -100
        lla a1, \sym
        li a2, 0755
        SYS 34
        .endm
_start:
        MKDIR s_a
        MKDIR s_b
        MKDIR s_ad
        li a0, -100
        lla a1, s_ad
        li a2, -100
        lla a3, s_bd
        li a4, 0
        SYS 276
        MKDIR s_x
        li a0, 0
        SYS 93
s_a:    .asciz "a"
s_b:    .asciz "b"
s_ad:   .asciz "a/d"
s_bd:   .asciz "b/d"
s_x:    .asciz "b/d/../x"

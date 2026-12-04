# Directory listing, rename, unlink, symlinks, chmod, chdir and hard links.
        .include "trace.inc"
_start:
        addi s2, sp, -1024
        li a0, 0x12             # umask(022)
        TSYS 166
        AT s_a                  # mkdir a
        li a2, 0x1ed
        TSYS 34
        AT s_af1                # create a/f1, a/f2
        li a2, 0x41
        li a3, 0x1a4
        TSYS 56
        TSYS 57
        AT s_af2
        li a2, 0x41
        li a3, 0x1a4
        TSYS 56
        TSYS 57
        lla a0, s_f1            # symlink a/l -> f1
        li a1, -100
        lla a2, s_al
        TSYS 36
        AT s_a                  # open a O_DIRECTORY
        li a2, 0x10000
        TSYS 56
        mv s0, a0
        mv a0, s0               # getdents64 into 512 bytes: 5 records, 120 bytes
        mv a1, s2
        li a2, 512
        TSYS 61
        mv t0, s2               # sum of d_type and name bytes (independent of order)
        add t1, s2, a0
        li t2, 0
1:      bgeu t0, t1, 2f
        lbu t3, 18(t0)
        add t2, t2, t3
        addi t4, t0, 19
3:      lbu t3, 0(t4)
        beqz t3, 4f
        add t2, t2, t3
        addi t4, t4, 1
        j 3b
4:      lhu t3, 16(t0)
        add t0, t0, t3
        j 1b
2:      mv a0, t2
        TRACE
        mv a0, s0               # end of directory: 0
        mv a1, s2
        li a2, 512
        TSYS 61
        mv a0, s0
        TSYS 57
        AT s_af1                # rename a/f1 a/f3
        li a2, -100
        lla a3, s_af3
        li a4, 0
        TSYS 276
        AT s_af2                # unlink a/f2
        li a2, 0
        TSYS 35
        AT s_al                 # readlink a/l: "f1"
        mv a2, s2
        li a3, 64
        TSYS 78
        mv a2, a0
        li a0, 1
        mv a1, s2
        SYS 64
        AT s_af3                # chmod a/f3 0600
        li a2, 0x180
        TSYS 53
        lla a0, s_a             # chdir a
        TSYS 49
        AT s_f3                 # open f3, close
        li a2, 0
        TSYS 56
        TSYS 57
        AT s_l                  # dangling symlink: ENOENT
        li a2, 0
        TSYS 56
        AT s_sub                # mkdir sub 0700
        li a2, 0x1c0
        TSYS 34
        AT s_f3                 # link f3 ../h
        li a2, -100
        lla a3, s_uph
        li a4, 0
        TSYS 37
        li a0, 0
        SYS 93
s_a:    .asciz "a"
s_af1:  .asciz "a/f1"
s_af2:  .asciz "a/f2"
s_af3:  .asciz "a/f3"
s_al:   .asciz "a/l"
s_f1:   .asciz "f1"
s_f3:   .asciz "f3"
s_l:    .asciz "l"
s_sub:  .asciz "sub"
s_uph:  .asciz "../h"

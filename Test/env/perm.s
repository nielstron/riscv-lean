# Permission checks for a non-root user.
        .include "trace.inc"
_start:
        li a0, 0x12             # umask(022)
        TSYS 166
        AT s_p                  # create p, write "x"
        li a2, 0x41
        li a3, 0x1a4
        TSYS 56
        mv s0, a0
        mv a0, s0
        lla a1, s_p
        li a2, 1
        TSYS 64
        mv a0, s0
        TSYS 57
        AT s_p                  # chmod p 0
        li a2, 0
        TSYS 53
        AT s_p                  # open p: EACCES
        li a2, 0
        TSYS 56
        AT s_q                  # mkdir q 0555
        li a2, 0x16d
        TSYS 34
        AT s_qx                 # create q/x: EACCES
        li a2, 0x41
        li a3, 0x1a4
        TSYS 56
        AT s_qy                 # mkdir q/y: EACCES
        li a2, 0x1ed
        TSYS 34
        AT s_q                  # chmod q 0755, create q/x
        li a2, 0x1ed
        TSYS 53
        AT s_qx
        li a2, 0x41
        li a3, 0x1a4
        TSYS 56
        TSYS 57
        AT s_q                  # chmod q 0600: no search permission
        li a2, 0x180
        TSYS 53
        AT s_qx                 # open q/x: EACCES
        li a2, 0
        TSYS 56
        AT s_q                  # chmod q 0755
        li a2, 0x1ed
        TSYS 53
        li a0, 0
        SYS 93
s_p:    .asciz "p"
s_q:    .asciz "q"
s_qx:   .asciz "q/x"
s_qy:   .asciz "q/y"

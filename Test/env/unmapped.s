# A store to a page after munmap: the run ends with wildAccess.
        .include "trace.inc"
_start:
        li a0, 0
        li a1, 4096
        li a2, 3
        li a3, 0x22
        li a4, -1
        li a5, 0
        SYS 222
        mv s1, a0
        li a1, 4096
        SYS 215
        sd zero, 0(s1)
        li a0, 0
        SYS 93

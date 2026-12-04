# ld from 0x5000, which no region maps: the run ends with wildAccess.
        .include "trace.inc"
_start:
        li t0, 0x5000
        ld a0, 0(t0)
        SYS 93

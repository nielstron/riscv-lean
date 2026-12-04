# Jump to the stack, which is not executable: the run ends with wildAccess.
        .include "trace.inc"
_start:
        li t0, 0x00000013       # nop, stored on the stack
        sw t0, -16(sp)
        addi t1, sp, -16
        jr t1

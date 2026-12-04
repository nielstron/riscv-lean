# Store into the program's own code, which is not writable: the run ends with wildAccess.
        .include "trace.inc"
_start:
        auipc t0, 0             # address of this instruction
        sb zero, 0(t0)
        li a0, 0
        SYS 93

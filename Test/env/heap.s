# Memory from brk and mmap is usable; after munmap it is not. Exits with 0 if every value read back
# is the one written (addresses are not traced: they depend on the layout).
        .include "trace.inc"
_start:
        li s3, 0                # error count
        li a0, 0                # brk(0): the current break
        SYS 214
        mv s0, a0
        li t0, 8192             # grow by two pages
        add a0, s0, t0
        SYS 214
        li t0, 0x1122334455667788
        li t1, 4096
        add t1, s0, t1
        sd t0, 8(t1)
        ld t2, 8(t1)
        beq t0, t2, 1f
        addi s3, s3, 1
1:      li a0, 0                # mmap(0, 4096, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)
        li a1, 4096
        li a2, 3
        li a3, 0x22
        li a4, -1
        li a5, 0
        SYS 222
        mv s1, a0
        ld t2, 64(s1)           # fresh anonymous memory reads as zero
        beqz t2, 2f
        addi s3, s3, 1
2:      li t0, 42
        sw t0, 100(s1)
        lw t2, 100(s1)
        beq t0, t2, 3f
        addi s3, s3, 1
3:      mv a0, s1               # munmap
        li a1, 4096
        TSYS 215
        mv a0, s3
        SYS 93

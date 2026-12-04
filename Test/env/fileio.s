# Reads, writes, seeks, holes, truncate, append and fstat on a regular file.
        .include "trace.inc"
_start:
        addi s2, sp, -1024
        li a0, 0x12             # umask(022)
        TSYS 166
        AT s_f                  # create f O_RDWR
        li a2, 0x42
        li a3, 0x1a4
        TSYS 56
        mv s0, a0
        mv a0, s0               # write "hello world": 11
        lla a1, s_hello
        li a2, 11
        TSYS 64
        mv a0, s0               # lseek(0, SEEK_SET): 0
        li a1, 0
        li a2, 0
        TSYS 62
        mv a0, s0               # read 5: "hello"
        mv a1, s2
        li a2, 5
        TSYS 63
        li a0, 1
        mv a1, s2
        li a2, 5
        SYS 64
        mv a0, s0               # pread 5 at 6: "world"
        mv a1, s2
        li a2, 5
        li a3, 6
        TSYS 67
        li a0, 1
        mv a1, s2
        li a2, 5
        SYS 64
        mv a0, s0               # pwrite "XY" at 20: a hole 11..19
        lla a1, s_xy
        li a2, 2
        li a3, 20
        TSYS 68
        mv a0, s0               # lseek(0, SEEK_END): 22
        li a1, 0
        li a2, 2
        TSYS 62
        mv a0, s0               # lseek(100, SEEK_SET): 100
        li a1, 100
        li a2, 0
        TSYS 62
        mv a0, s0               # read past the end: 0
        mv a1, s2
        li a2, 5
        TSYS 63
        mv a0, s0               # lseek(-1, SEEK_SET): EINVAL
        li a1, -1
        li a2, 0
        TSYS 62
        lla a0, s_f             # truncate to 21
        li a1, 21
        TSYS 45
        mv a0, s0               # fstat; print st_mode .. st_rdev, __pad1 and st_size
        mv a1, s2
        TSYS 80
        li a0, 1
        addi a1, s2, 16
        li a2, 40
        SYS 64
        mv a0, s0
        TSYS 57
        AT s_f                  # O_WRONLY|O_APPEND, write "Z" at the end
        li a2, 0x401
        TSYS 56
        mv s0, a0
        mv a0, s0
        lla a1, s_z
        li a2, 1
        TSYS 64
        mv a0, s0
        TSYS 57
        AT s_f                  # O_RDONLY, then write: EBADF
        li a2, 0
        TSYS 56
        mv s0, a0
        mv a0, s0
        lla a1, s_z
        li a2, 1
        TSYS 64
        mv a0, s0               # read all 22 bytes
        mv a1, s2
        li a2, 64
        TSYS 63
        mv a2, a0
        li a0, 1
        mv a1, s2
        SYS 64
        mv a0, s0
        TSYS 57
        li a0, 0
        SYS 93
s_f:     .asciz "f"
s_hello: .ascii "hello world"
s_xy:    .ascii "XY"
s_z:     .ascii "Z"

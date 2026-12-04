# Error returns of the file-system calls; every result is traced to stdout.
        .include "trace.inc"
_start:
        addi s2, sp, -1024
        li a0, 0x12             # umask(022)
        TSYS 166
        AT s_nope               # open missing: ENOENT
        li a2, 0
        TSYS 56
        AT s_d                  # mkdir d
        li a2, 0x1ed
        TSYS 34
        AT s_d                  # mkdir d again: EEXIST
        li a2, 0x1ed
        TSYS 34
        AT s_d                  # open dir O_WRONLY: EISDIR
        li a2, 1
        TSYS 56
        AT s_dx                 # create d/x
        li a2, 0x41
        li a3, 0x1a4
        TSYS 56
        mv s0, a0
        mv a0, s0
        lla a1, s_abc
        li a2, 3
        TSYS 64
        mv a0, s0
        TSYS 57
        AT s_dxy                # open d/x/y: ENOTDIR
        li a2, 0
        TSYS 56
        AT s_d                  # unlink dir: EISDIR
        li a2, 0
        TSYS 35
        AT s_d                  # rmdir non-empty: ENOTEMPTY
        li a2, 0x200
        TSYS 35
        AT s_dx                 # rmdir file: ENOTDIR
        li a2, 0x200
        TSYS 35
        AT s_dx                 # O_CREAT|O_EXCL existing: EEXIST
        li a2, 0xc1
        li a3, 0x1a4
        TSYS 56
        AT s_d                  # open dir O_DIRECTORY, close
        li a2, 0x10000
        TSYS 56
        TSYS 57
        AT s_dx                 # file O_DIRECTORY: ENOTDIR
        li a2, 0x10000
        TSYS 56
        AT s_d                  # hard link to dir: EPERM
        li a2, -100
        lla a3, s_e
        li a4, 0
        TSYS 37
        AT s_d                  # rename dir into itself: EINVAL
        li a2, -100
        lla a3, s_dz
        li a4, 0
        TSYS 276
        AT s_dx                 # readlink of a file: EINVAL
        mv a2, s2
        li a3, 64
        TSYS 78
        li a0, 9                # close unused fd: EBADF
        TSYS 57
        AT s_nope               # truncate missing: ENOENT
        li a2, 0
        lla a0, s_nope
        li a1, 0
        TSYS 45
        li a0, 0
        SYS 93
s_nope: .asciz "nope"
s_d:    .asciz "d"
s_dx:   .asciz "d/x"
s_dxy:  .asciz "d/x/y"
s_dz:   .asciz "d/z"
s_e:    .asciz "e"
s_abc:  .ascii "abc"

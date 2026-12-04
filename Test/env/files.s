# Freestanding test program for the environment model (no libc).
# mkdir d; write "hi\n" to d/f; read it back and print it; rename d/f to g; symlink s -> g;
# list "." with getdents64 and exit with the number of bytes it returned.
        .option norvc
        .text
        .globl _start
        .macro LA reg, sym
        lla \reg, \sym
        .endm
        .macro SYS nr
        li a7, \nr
        ecall
        .endm
_start:
        addi s2, sp, -512          # scratch buffer on the stack
        li a0, -100                # mkdirat(AT_FDCWD, "d", 0755)
        LA a1, s_d
        li a2, 0755
        SYS 34
        li a0, -100                # openat(AT_FDCWD, "d/f", O_CREAT|O_WRONLY, 0644)
        LA a1, s_df
        li a2, 0101
        li a3, 0644
        SYS 56
        mv s0, a0
        mv a0, s0                  # write(fd, "hi\n", 3)
        LA a1, s_msg
        li a2, 3
        SYS 64
        mv a0, s0                  # close(fd)
        SYS 57
        li a0, -100                # openat(AT_FDCWD, "d/f", O_RDONLY)
        LA a1, s_df
        li a2, 0
        SYS 56
        mv s0, a0
        mv a0, s0                  # read(fd, buf, 64)
        mv a1, s2
        li a2, 64
        SYS 63
        mv s1, a0
        li a0, 1                   # write(1, buf, n)
        mv a1, s2
        mv a2, s1
        SYS 64
        mv a0, s0                  # close(fd)
        SYS 57
        li a0, -100                # renameat2(AT_FDCWD, "d/f", AT_FDCWD, "g", 0)
        LA a1, s_df
        li a2, -100
        LA a3, s_g
        li a4, 0
        SYS 276
        LA a0, s_g                 # symlinkat("g", AT_FDCWD, "s")
        li a1, -100
        LA a2, s_s
        SYS 36
        li a0, -100                # openat(AT_FDCWD, ".", O_RDONLY|O_DIRECTORY)
        LA a1, s_dot
        li a2, 0200000
        SYS 56
        mv s0, a0
        mv a0, s0                  # getdents64(fd, buf, 512)
        mv a1, s2
        li a2, 512
        SYS 61
        SYS 93                     # exit(bytes returned)
s_d:    .asciz "d"
s_df:   .asciz "d/f"
s_g:    .asciz "g"
s_s:    .asciz "s"
s_dot:  .asciz "."
s_msg:  .ascii "hi\n"

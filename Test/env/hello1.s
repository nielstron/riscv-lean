# Prints "hi\n" with one write and exits with 0 (program B of RISCV/User/Env/Example.lean).
        .option norvc
        .text
_start:
        li a0, 1                # write(1, msg, 3)
        lla a1, msg
        li a2, 3
        li a7, 64
        ecall
        li a0, 0                # exit(0)
        li a7, 93
        ecall
msg:    .ascii "hi\n"

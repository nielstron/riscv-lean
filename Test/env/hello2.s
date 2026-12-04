# Prints "hi\n" with two writes and exits with 0 (program B' of RISCV/User/Env/Example.lean).
        .option norvc
        .text
_start:
        li a0, 1                # write(1, msg, 1)
        lla a1, msg
        li a2, 1
        li a7, 64
        ecall
        li a0, 1                # write(1, msg + 1, 2)
        lla a1, msg+1
        li a2, 2
        li a7, 64
        ecall
        li a0, 0                # exit(0)
        li a7, 93
        ecall
msg:    .ascii "hi\n"

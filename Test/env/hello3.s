# Prints "hi\n" from a copy on the stack: loads the message from the code with `lw`, stores it
# below the stack pointer with `sw`, writes it from there, and exits with 0
# (the program B'' of RISCV/User/Env/ExampleMem.lean).
        .option norvc
        .text
_start:
        lla a1, msg
        lw t0, 0(a1)            # "hi\n" and a 0 byte
        sw t0, -16(sp)
        li a0, 1                # write(1, sp - 16, 3)
        addi a1, sp, -16
        li a2, 3
        li a7, 64
        ecall
        li a0, 0                # exit(0)
        li a7, 93
        ecall
msg:
        .byte 104, 105, 10, 0

# Copies standard input to standard output, reading at most 64 byte(s) at a time, and exits with 0
# (the programs of RISCV/User/Env/ExampleCat.lean).
        .option norvc
        .text
_start:
        addi s0, sp, -64        # a 64-byte buffer below the initial stack
loop:
        li a0, 0                # n = read(0, buf, 64)
        mv a1, s0
        li a2, 64
        li a7, 63
        ecall
        beqz a0, done
        mv a2, a0               # write(1, buf, n)
        li a0, 1
        mv a1, s0
        li a7, 64
        ecall
        j loop
done:
        li a0, 0                # exit(0)
        li a7, 93
        ecall

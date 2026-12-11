/* The patch page: one page of its own, mapped execute-only (build.sh clears PF_R in its program
   header), at the same address in the baseline and the submission. Both implementations of hex2
   are here, in both executables; the executables differ in one byte only, the high byte of the
   jump at hex2_p, which selects the implementation (HEX2_OPT selects the optimized one).

   hex2:    c.nop                     the entry; a 16-bit instruction, so that no instruction that
                                      starts before hex2_p can contain its bytes
   hex2_p:  c.j stub_base | stub_opt  offsets 0x0e and 0x10e: the encodings differ in bit 9 only
   stub_X:  calls hex2_X with ra kept in t6 (hex2_X is compiled with t6 reserved and uses no stack),
            then zeroes the caller-saved registers other than a0, so that both implementations
            return in the same register state. */
        .option push
        .option rvc
        .section .patch.slot, "ax", @progbits
        .globl hex2
        .globl hex2_p
hex2:
        c.nop
hex2_p:                         /* c.j, written out: the assembler would emit a relaxable jal */
#ifdef HEX2_OPT
        .half 0xa239            /* c.j .+0x10e (stub_opt) */
#else
        .half 0xa039            /* c.j .+0x0e (stub_base) */
#endif
        .option pop

        .macro stub name, body
        .section .patch.\name, "ax", @progbits
\name:
        mv t6, ra
        jal ra, \body
        li t0, 0
        li t1, 0
        li t2, 0
        li t3, 0
        li t4, 0
        li t5, 0
        li a1, 0
        li a2, 0
        li a3, 0
        li a4, 0
        li a5, 0
        li a6, 0
        li a7, 0
        mv ra, t6
        li t6, 0
        ret
        .endm

        stub stub_base, hex2_base
        stub stub_opt, hex2_opt

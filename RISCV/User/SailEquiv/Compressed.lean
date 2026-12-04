import LeanRV64D.InstsEnd
import RISCV.User.Decode

/-!
# Sail equivalence proofs for RV64C compressed instruction expansion

In both `RISCV.User.Decode.decode16` and the Sail model (`execute_C_*`), every RV64C compressed
instruction is defined by expansion to a base RV64I/D instruction (`ExecuteAs`). This file proves
that for every RV64C instruction supported by `decode16`, the expanded base instruction produced by
`decode16` matches Sail's `execute_C_*` expansion identically.
-/

namespace RV64.User.SailEquiv

open LeanRV64D.Functions
open LeanRV64D.Defs
open RV64.User

/-- Translate the base instructions produced by `decode16` to Sail's `instruction` AST. -/
def toSailExpanded : Instr → Option instruction
  | .opImm .addi rd rs1 imm  => some (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
  | .opImm .addiw rd rs1 imm => some (.ADDIW (imm, .Regidx rs1, .Regidx rd))
  | .opImm .andi rd rs1 imm  => some (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI))
  | .lui rd imm              => some (.UTYPE (imm, .Regidx rd, .LUI))
  | .shiftImm .slli rd rs1 s => some (.SHIFTIOP (s, .Regidx rs1, .Regidx rd, .SLLI))
  | .shiftImm .srli rd rs1 s => some (.SHIFTIOP (s, .Regidx rs1, .Regidx rd, .SRLI))
  | .shiftImm .srai rd rs1 s => some (.SHIFTIOP (s, .Regidx rs1, .Regidx rd, .SRAI))
  | .op .add rd rs1 rs2      => some (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))
  | .op .sub rd rs1 rs2      => some (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB))
  | .op .xor rd rs1 rs2      => some (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .XOR))
  | .op .or rd rs1 rs2       => some (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR))
  | .op .and rd rs1 rs2      => some (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .AND))
  | .op .addw rd rs1 rs2     => some (.RTYPEW (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADDW))
  | .op .subw rd rs1 rs2     => some (.RTYPEW (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUBW))
  | .load .lw rd rs1 imm     => some (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 4))
  | .load .ld rd rs1 imm     => some (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
  | .store .sw rs1 rs2 imm   => some (.STORE (imm, .Regidx rs2, .Regidx rs1, 4))
  | .store .sd rs1 rs2 imm   => some (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))
  | .fload .d rd rs1 imm     => some (.LOAD_FP (imm, .Regidx rs1, .Fregidx rd, 8))
  | .fstore .d rs1 rs2 imm   => some (.STORE_FP (imm, .Fregidx rs2, .Regidx rs1, 8))
  | .jal rd off              => some (.JAL (off, .Regidx rd))
  | .jalr rd rs1 imm         => some (.JALR (imm, .Regidx rs1, .Regidx rd))
  | .branch .beq rs1 rs2 off => some (.BTYPE (off, .Regidx rs2, .Regidx rs1, .BEQ))
  | .branch .bne rs1 rs2 off => some (.BTYPE (off, .Regidx rs2, .Regidx rs1, .BNE))
  | .ebreak                  => some (.EBREAK ())
  | _                        => none

private theorem creg_eq (r : BitVec 3) :
    creg2reg_idx (.Cregidx r) = .Regidx (reg (r.toNat + 8)) := by
  simp only [creg2reg_idx, reg, zero_extend, Sail.BitVec.zeroExtend]
  congr 1
  have hr : r = 0#3 ∨ r = 1#3 ∨ r = 2#3 ∨ r = 3#3 ∨
            r = 4#3 ∨ r = 5#3 ∨ r = 6#3 ∨ r = 7#3 := by bv_decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem cfreg_eq (r : BitVec 3) :
    cfregidx_to_fregidx (.Cfregidx r) = .Fregidx (reg (r.toNat + 8)) := by
  simp only [cfregidx_to_fregidx, reg]
  congr 1
  have hr : r = 0#3 ∨ r = 1#3 ∨ r = 2#3 ∨ r = 3#3 ∨
            r = 4#3 ∨ r = 5#3 ∨ r = 6#3 ∨ r = 7#3 := by bv_decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem sp_eq : sp = .Regidx (reg 2) := rfl
private theorem zreg_eq : zreg = .Regidx (reg 0) := rfl
private theorem ra_eq : ra = .Regidx (reg 1) := rfl

private theorem shl2_uimm8 (x : BitVec 8) :
    BitVec.ofNat 12 (x.toNat <<< 2) = 0b00#2 +++ (x +++ 0b00#2) := by
  have h : BitVec.ofNat 12 (x.toNat <<< 2) = x.setWidth 12 <<< 2 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  rw [h]; bv_decide

private theorem shl2_uimm5 (x : BitVec 5) :
    BitVec.ofNat 12 (x.toNat <<< 2) = zero_extend (m := 12) (x +++ 0b00#2) := by
  have h : BitVec.ofNat 12 (x.toNat <<< 2) = x.setWidth 12 <<< 2 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  rw [h]; simp only [zero_extend, Sail.BitVec.zeroExtend]; bv_decide

private theorem shl3_uimm5 (x : BitVec 5) :
    BitVec.ofNat 12 (x.toNat <<< 3) = zero_extend (m := 12) (x +++ 0b000#3) := by
  have h : BitVec.ofNat 12 (x.toNat <<< 3) = x.setWidth 12 <<< 3 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  rw [h]; simp only [zero_extend, Sail.BitVec.zeroExtend]; bv_decide

private theorem shl2_uimm6 (x : BitVec 6) :
    BitVec.ofNat 12 (x.toNat <<< 2) = zero_extend (m := 12) (x +++ 0b00#2) := by
  have h : BitVec.ofNat 12 (x.toNat <<< 2) = x.setWidth 12 <<< 2 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  rw [h]; simp only [zero_extend, Sail.BitVec.zeroExtend]; bv_decide

private theorem shl3_uimm6 (x : BitVec 6) :
    BitVec.ofNat 12 (x.toNat <<< 3) = zero_extend (m := 12) (x +++ 0b000#3) := by
  have h : BitVec.ofNat 12 (x.toNat <<< 3) = x.setWidth 12 <<< 3 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  rw [h]; simp only [zero_extend, Sail.BitVec.zeroExtend]; bv_decide

private theorem sext_shl4_6 (x : BitVec 6) :
    sext 10 12 (x.toNat <<< 4) = sign_extend (m := 12) (x +++ 0x0#4) := by
  simp only [sext, sign_extend, Sail.BitVec.signExtend]
  congr 1
  have h : BitVec.ofNat 10 (x.toNat <<< 4) = x.setWidth 10 <<< 4 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  rw [h]; bv_decide

private theorem sext_shl1_11 (x : BitVec 11) :
    sext 12 21 (x.toNat <<< 1) = sign_extend (m := 21) (x +++ 0#1) := by
  simp only [sext, sign_extend, Sail.BitVec.signExtend]
  congr 1
  have h : BitVec.ofNat 12 (x.toNat <<< 1) = x.setWidth 12 <<< 1 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  rw [h]; bv_decide

private theorem sext_shl1_8 (x : BitVec 8) :
    sext 9 13 (x.toNat <<< 1) = sign_extend (m := 13) (x +++ 0#1) := by
  simp only [sext, sign_extend, Sail.BitVec.signExtend]
  congr 1
  have h : BitVec.ofNat 9 (x.toNat <<< 1) = x.setWidth 9 <<< 1 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  rw [h]; bv_decide

private theorem sext_6_12 (x : BitVec 6) :
    sext 6 12 x.toNat = sign_extend (m := 12) x := by
  simp [sext, sign_extend, Sail.BitVec.signExtend]

private theorem sext_6_20 (x : BitVec 6) :
    sext 6 20 x.toNat = sign_extend (m := 20) x := by
  simp [sext, sign_extend, Sail.BitVec.signExtend]

/-! ## Quadrant 0 -/

theorem expand_C_ADDI4SPN (rdc : BitVec 3) (nzimm : BitVec 8) :
    (toSailExpanded (.opImm .addi (reg (rdc.toNat + 8)) (reg 2)
      (BitVec.ofNat 12 (nzimm.toNat <<< 2)))).map .ExecuteAs =
    some (execute_C_ADDI4SPN (.Cregidx rdc) nzimm) := by
  unfold toSailExpanded execute_C_ADDI4SPN
  dsimp only [Option.map]
  rw [creg_eq, sp_eq, shl2_uimm8]

theorem expand_C_FLD (uimm : BitVec 5) (rsc rdc : BitVec 3) :
    (toSailExpanded (.fload .d (reg (rdc.toNat + 8)) (reg (rsc.toNat + 8))
      (BitVec.ofNat 12 (uimm.toNat <<< 3)))).map .ExecuteAs =
    some (execute_C_FLD uimm (.Cregidx rsc) (.Cfregidx rdc)) := by
  unfold toSailExpanded execute_C_FLD
  dsimp only [Option.map]
  rw [creg_eq, cfreg_eq, shl3_uimm5]

theorem expand_C_LW (uimm : BitVec 5) (rsc rdc : BitVec 3) :
    (toSailExpanded (.load .lw (reg (rdc.toNat + 8)) (reg (rsc.toNat + 8))
      (BitVec.ofNat 12 (uimm.toNat <<< 2)))).map .ExecuteAs =
    some (execute_C_LW uimm (.Cregidx rsc) (.Cregidx rdc)) := by
  unfold toSailExpanded execute_C_LW
  dsimp only [Option.map]
  rw [creg_eq, creg_eq, shl2_uimm5]

theorem expand_C_LD (uimm : BitVec 5) (rsc rdc : BitVec 3) :
    (toSailExpanded (.load .ld (reg (rdc.toNat + 8)) (reg (rsc.toNat + 8))
      (BitVec.ofNat 12 (uimm.toNat <<< 3)))).map .ExecuteAs =
    some (execute_C_LD uimm (.Cregidx rsc) (.Cregidx rdc)) := by
  unfold toSailExpanded execute_C_LD
  dsimp only [Option.map]
  rw [creg_eq, creg_eq, shl3_uimm5]

theorem expand_C_FSD (uimm : BitVec 5) (rsc1 rsc2 : BitVec 3) :
    (toSailExpanded (.fstore .d (reg (rsc1.toNat + 8)) (reg (rsc2.toNat + 8))
      (BitVec.ofNat 12 (uimm.toNat <<< 3)))).map .ExecuteAs =
    some (execute_C_FSD uimm (.Cregidx rsc1) (.Cfregidx rsc2)) := by
  unfold toSailExpanded execute_C_FSD
  dsimp only [Option.map]
  rw [creg_eq, cfreg_eq, shl3_uimm5]

theorem expand_C_SW (uimm : BitVec 5) (rsc1 rsc2 : BitVec 3) :
    (toSailExpanded (.store .sw (reg (rsc1.toNat + 8)) (reg (rsc2.toNat + 8))
      (BitVec.ofNat 12 (uimm.toNat <<< 2)))).map .ExecuteAs =
    some (execute_C_SW uimm (.Cregidx rsc1) (.Cregidx rsc2)) := by
  unfold toSailExpanded execute_C_SW
  dsimp only [Option.map]
  rw [creg_eq, creg_eq, shl2_uimm5]

theorem expand_C_SD (uimm : BitVec 5) (rsc1 rsc2 : BitVec 3) :
    (toSailExpanded (.store .sd (reg (rsc1.toNat + 8)) (reg (rsc2.toNat + 8))
      (BitVec.ofNat 12 (uimm.toNat <<< 3)))).map .ExecuteAs =
    some (execute_C_SD uimm (.Cregidx rsc1) (.Cregidx rsc2)) := by
  unfold toSailExpanded execute_C_SD
  dsimp only [Option.map]
  rw [creg_eq, creg_eq, shl3_uimm5]

/-! ## Quadrant 1 -/

theorem expand_C_ADDI (imm : BitVec 6) (rsd : BitVec 5) :
    (toSailExpanded (.opImm .addi rsd rsd (sext 6 12 imm.toNat))).map .ExecuteAs =
    some (execute_C_ADDI imm (.Regidx rsd)) := by
  unfold toSailExpanded execute_C_ADDI
  dsimp only [Option.map]
  rw [sext_6_12]

theorem expand_C_ADDIW (imm : BitVec 6) (rsd : BitVec 5) :
    (toSailExpanded (.opImm .addiw rsd rsd (sext 6 12 imm.toNat))).map .ExecuteAs =
    some (execute_C_ADDIW imm (.Regidx rsd)) := by
  unfold toSailExpanded execute_C_ADDIW
  dsimp only [Option.map]
  rw [sext_6_12]

theorem expand_C_LI (imm : BitVec 6) (rd : BitVec 5) :
    (toSailExpanded (.opImm .addi rd (reg 0) (sext 6 12 imm.toNat))).map .ExecuteAs =
    some (execute_C_LI imm (.Regidx rd)) := by
  unfold toSailExpanded execute_C_LI
  dsimp only [Option.map]
  rw [zreg_eq, sext_6_12]

theorem expand_C_ADDI16SP (imm : BitVec 6) :
    (toSailExpanded (.opImm .addi (reg 2) (reg 2) (sext 10 12 (imm.toNat <<< 4)))).map .ExecuteAs =
    some (execute_C_ADDI16SP imm) := by
  unfold toSailExpanded execute_C_ADDI16SP
  dsimp only [Option.map]
  rw [sp_eq, sext_shl4_6]

theorem expand_C_LUI (imm : BitVec 6) (rd : BitVec 5) :
    (toSailExpanded (.lui rd (sext 6 20 imm.toNat))).map .ExecuteAs =
    some (execute_C_LUI imm (.Regidx rd)) := by
  unfold toSailExpanded execute_C_LUI
  dsimp only [Option.map]
  rw [sext_6_20]

theorem expand_C_SRLI (shamt : BitVec 6) (rsd : BitVec 3) :
    (toSailExpanded (.shiftImm .srli (reg (rsd.toNat + 8)) (reg (rsd.toNat + 8)) shamt)).map .ExecuteAs =
    some (execute_C_SRLI shamt (.Cregidx rsd)) := by
  unfold toSailExpanded execute_C_SRLI
  dsimp only [Option.map]
  rw [creg_eq]

theorem expand_C_SRAI (shamt : BitVec 6) (rsd : BitVec 3) :
    (toSailExpanded (.shiftImm .srai (reg (rsd.toNat + 8)) (reg (rsd.toNat + 8)) shamt)).map .ExecuteAs =
    some (execute_C_SRAI shamt (.Cregidx rsd)) := by
  unfold toSailExpanded execute_C_SRAI
  dsimp only [Option.map]
  rw [creg_eq]

theorem expand_C_ANDI (imm : BitVec 6) (rsd : BitVec 3) :
    (toSailExpanded (.opImm .andi (reg (rsd.toNat + 8)) (reg (rsd.toNat + 8))
      (sext 6 12 imm.toNat))).map .ExecuteAs =
    some (execute_C_ANDI imm (.Cregidx rsd)) := by
  unfold toSailExpanded execute_C_ANDI
  dsimp only [Option.map]
  rw [creg_eq, sext_6_12]

theorem expand_C_SUB (rsd rs2 : BitVec 3) :
    (toSailExpanded (.op .sub (reg (rsd.toNat + 8)) (reg (rsd.toNat + 8))
      (reg (rs2.toNat + 8)))).map .ExecuteAs =
    some (execute_C_SUB (.Cregidx rsd) (.Cregidx rs2)) := by
  unfold toSailExpanded execute_C_SUB
  dsimp only [Option.map]
  rw [creg_eq, creg_eq]

theorem expand_C_XOR (rsd rs2 : BitVec 3) :
    (toSailExpanded (.op .xor (reg (rsd.toNat + 8)) (reg (rsd.toNat + 8))
      (reg (rs2.toNat + 8)))).map .ExecuteAs =
    some (execute_C_XOR (.Cregidx rsd) (.Cregidx rs2)) := by
  unfold toSailExpanded execute_C_XOR
  dsimp only [Option.map]
  rw [creg_eq, creg_eq]

theorem expand_C_OR (rsd rs2 : BitVec 3) :
    (toSailExpanded (.op .or (reg (rsd.toNat + 8)) (reg (rsd.toNat + 8))
      (reg (rs2.toNat + 8)))).map .ExecuteAs =
    some (execute_C_OR (.Cregidx rsd) (.Cregidx rs2)) := by
  unfold toSailExpanded execute_C_OR
  dsimp only [Option.map]
  rw [creg_eq, creg_eq]

theorem expand_C_AND (rsd rs2 : BitVec 3) :
    (toSailExpanded (.op .and (reg (rsd.toNat + 8)) (reg (rsd.toNat + 8))
      (reg (rs2.toNat + 8)))).map .ExecuteAs =
    some (execute_C_AND (.Cregidx rsd) (.Cregidx rs2)) := by
  unfold toSailExpanded execute_C_AND
  dsimp only [Option.map]
  rw [creg_eq, creg_eq]

theorem expand_C_SUBW (rsd rs2 : BitVec 3) :
    (toSailExpanded (.op .subw (reg (rsd.toNat + 8)) (reg (rsd.toNat + 8))
      (reg (rs2.toNat + 8)))).map .ExecuteAs =
    some (execute_C_SUBW (.Cregidx rsd) (.Cregidx rs2)) := by
  unfold toSailExpanded execute_C_SUBW
  dsimp only [Option.map]
  rw [creg_eq, creg_eq]

theorem expand_C_ADDW (rsd rs2 : BitVec 3) :
    (toSailExpanded (.op .addw (reg (rsd.toNat + 8)) (reg (rsd.toNat + 8))
      (reg (rs2.toNat + 8)))).map .ExecuteAs =
    some (execute_C_ADDW (.Cregidx rsd) (.Cregidx rs2)) := by
  unfold toSailExpanded execute_C_ADDW
  dsimp only [Option.map]
  rw [creg_eq, creg_eq]

theorem expand_C_J (imm : BitVec 11) :
    (toSailExpanded (.jal (reg 0) (sext 12 21 (imm.toNat <<< 1)))).map .ExecuteAs =
    some (execute_C_J imm) := by
  unfold toSailExpanded execute_C_J
  dsimp only [Option.map]
  rw [zreg_eq, sext_shl1_11]

theorem expand_C_BEQZ (imm : BitVec 8) (rs : BitVec 3) :
    (toSailExpanded (.branch .beq (reg (rs.toNat + 8)) (reg 0)
      (sext 9 13 (imm.toNat <<< 1)))).map .ExecuteAs =
    some (execute_C_BEQZ imm (.Cregidx rs)) := by
  unfold toSailExpanded execute_C_BEQZ
  dsimp only [Option.map]
  rw [creg_eq, zreg_eq, sext_shl1_8]

theorem expand_C_BNEZ (imm : BitVec 8) (rs : BitVec 3) :
    (toSailExpanded (.branch .bne (reg (rs.toNat + 8)) (reg 0)
      (sext 9 13 (imm.toNat <<< 1)))).map .ExecuteAs =
    some (execute_C_BNEZ imm (.Cregidx rs)) := by
  unfold toSailExpanded execute_C_BNEZ
  dsimp only [Option.map]
  rw [creg_eq, zreg_eq, sext_shl1_8]

/-! ## Quadrant 2 -/

theorem expand_C_SLLI (shamt : BitVec 6) (rsd : BitVec 5) :
    (toSailExpanded (.shiftImm .slli rsd rsd shamt)).map .ExecuteAs =
    some (execute_C_SLLI shamt (.Regidx rsd)) := rfl

theorem expand_C_FLDSP (uimm : BitVec 6) (rd : BitVec 5) :
    (toSailExpanded (.fload .d rd (reg 2) (BitVec.ofNat 12 (uimm.toNat <<< 3)))).map .ExecuteAs =
    some (execute_C_FLDSP uimm (.Fregidx rd)) := by
  unfold toSailExpanded execute_C_FLDSP
  dsimp only [Option.map]
  rw [sp_eq, shl3_uimm6]

theorem expand_C_LWSP (uimm : BitVec 6) (rd : BitVec 5) :
    (toSailExpanded (.load .lw rd (reg 2) (BitVec.ofNat 12 (uimm.toNat <<< 2)))).map .ExecuteAs =
    some (execute_C_LWSP uimm (.Regidx rd)) := by
  unfold toSailExpanded execute_C_LWSP
  dsimp only [Option.map]
  rw [sp_eq, shl2_uimm6]

theorem expand_C_LDSP (uimm : BitVec 6) (rd : BitVec 5) :
    (toSailExpanded (.load .ld rd (reg 2) (BitVec.ofNat 12 (uimm.toNat <<< 3)))).map .ExecuteAs =
    some (execute_C_LDSP uimm (.Regidx rd)) := by
  unfold toSailExpanded execute_C_LDSP
  dsimp only [Option.map]
  rw [sp_eq, shl3_uimm6]

theorem expand_C_JR (rs1 : BitVec 5) :
    (toSailExpanded (.jalr (reg 0) rs1 0)).map .ExecuteAs =
    some (execute_C_JR (.Regidx rs1)) := rfl

theorem expand_C_MV (rd rs2 : BitVec 5) :
    (toSailExpanded (.op .add rd (reg 0) rs2)).map .ExecuteAs =
    some (execute_C_MV (.Regidx rd) (.Regidx rs2)) := rfl

theorem expand_C_EBREAK :
    (toSailExpanded .ebreak).map .ExecuteAs =
    some (execute_C_EBREAK ()) := rfl

theorem expand_C_JALR (rs1 : BitVec 5) :
    (toSailExpanded (.jalr (reg 1) rs1 0)).map .ExecuteAs =
    some (execute_C_JALR (.Regidx rs1)) := rfl

theorem expand_C_ADD (rsd rs2 : BitVec 5) :
    (toSailExpanded (.op .add rsd rsd rs2)).map .ExecuteAs =
    some (execute_C_ADD (.Regidx rsd) (.Regidx rs2)) := rfl

theorem expand_C_FSDSP (uimm : BitVec 6) (rs2 : BitVec 5) :
    (toSailExpanded (.fstore .d (reg 2) rs2 (BitVec.ofNat 12 (uimm.toNat <<< 3)))).map .ExecuteAs =
    some (execute_C_FSDSP uimm (.Fregidx rs2)) := by
  unfold toSailExpanded execute_C_FSDSP
  dsimp only [Option.map]
  rw [sp_eq, shl3_uimm6]

theorem expand_C_SWSP (uimm : BitVec 6) (rs2 : BitVec 5) :
    (toSailExpanded (.store .sw (reg 2) rs2 (BitVec.ofNat 12 (uimm.toNat <<< 2)))).map .ExecuteAs =
    some (execute_C_SWSP uimm (.Regidx rs2)) := by
  unfold toSailExpanded execute_C_SWSP
  dsimp only [Option.map]
  rw [sp_eq, shl2_uimm6]

theorem expand_C_SDSP (uimm : BitVec 6) (rs2 : BitVec 5) :
    (toSailExpanded (.store .sd (reg 2) rs2 (BitVec.ofNat 12 (uimm.toNat <<< 3)))).map .ExecuteAs =
    some (execute_C_SDSP uimm (.Regidx rs2)) := by
  unfold toSailExpanded execute_C_SDSP
  dsimp only [Option.map]
  rw [sp_eq, shl3_uimm6]

end RV64.User.SailEquiv

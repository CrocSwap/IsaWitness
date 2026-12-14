/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.DataProcRegA

/-!
# `FormsStep.DataProcRegAStep`: certified `__DecodeA64` step theorems for 20 `DataProcReg` forms

Covers `AddSubCarry` (4), `AddSubShift` (4), `AddSubExtend` (4), and `LogicalShift` (8).
Connects `decodeCertified_dataProcReg` + `EodCases.Facts` + the 4 generic family execution
theorems in `FormsStep.DataProcRegA`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.Groups.DataProcReg
open IsaWitness.ModelIface.Decode.FormsStep.IntKit
open IsaWitness.ModelIface.Decode.FormsStep.DataProcRegA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.DataProcRegA

/-! ## Shared `fld` extraction lemmas (one per field layout, O(1) via `extract_append_*`) -/

private theorem fld_addSubCarry (mid : BitVec 10) (sf : BitVec 1) (Rm Rn Rd : BitVec 5) :
    let w := sf +++ mid +++ Rm +++ 0#6 +++ Rn +++ Rd
    fld w 0 5 = Rd ∧ fld w 5 5 = Rn ∧ fld w 16 5 = Rm ∧
    fld w 29 1 = mid.extractLsb' 8 1 ∧ fld w 30 1 = mid.extractLsb' 9 1 ∧ fld w 31 1 = sf := by
  simp only [fld_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extract_append_zero _ Rd
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 8 1 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 9 1 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega)]
    exact BitVec.extractLsb'_eq_self

private theorem fld_addSubShift (mid : BitVec 7) (sf : BitVec 1) (shift : BitVec 2)
    (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5) :
    let w := sf +++ mid +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd
    fld w 0 5 = Rd ∧ fld w 5 5 = Rn ∧ fld w 10 6 = imm6 ∧ fld w 16 5 = Rm ∧
    fld w 22 2 = shift ∧ fld w 29 1 = mid.extractLsb' 5 1 ∧
    fld w 30 1 = mid.extractLsb' 6 1 ∧ fld w 31 1 = sf := by
  simp only [fld_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extract_append_zero _ Rd
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 5 1 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 6 1 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega)]
    exact BitVec.extractLsb'_eq_self

private theorem fld_addSubExt (mid : BitVec 10) (sf : BitVec 1) (Rm : BitVec 5)
    (opt imm3 : BitVec 3) (Rn Rd : BitVec 5) :
    let w := sf +++ mid +++ Rm +++ opt +++ imm3 +++ Rn +++ Rd
    fld w 0 5 = Rd ∧ fld w 5 5 = Rn ∧ fld w 10 3 = imm3 ∧ fld w 13 3 = opt ∧
    fld w 16 5 = Rm ∧ fld w 29 1 = mid.extractLsb' 8 1 ∧
    fld w 30 1 = mid.extractLsb' 9 1 ∧ fld w 31 1 = sf := by
  simp only [fld_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extract_append_zero _ Rd
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 8 1 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 9 1 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact BitVec.extractLsb'_eq_self

private theorem fld_logShift (mid : BitVec 7) (sf : BitVec 1) (shift : BitVec 2) (N : BitVec 1)
    (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5) :
    let w := sf +++ mid +++ shift +++ N +++ Rm +++ imm6 +++ Rn +++ Rd
    fld w 0 5 = Rd ∧ fld w 5 5 = Rn ∧ fld w 10 6 = imm6 ∧ fld w 16 5 = Rm ∧
    fld w 21 1 = N ∧ fld w 22 2 = shift ∧ fld w 29 2 = mid.extractLsb' 5 2 ∧
    fld w 31 1 = sf := by
  simp only [fld_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extract_append_zero _ Rd
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 5 2 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega)]
    exact BitVec.extractLsb'_eq_self

/-! ## Helper reduction lemmas -/

private theorem decodePrefix_run (see : Int) (occs : List Nat) (body : Prog) (s : State) :
    (BtiStep.decodePrefix see occs body).run s =
      (BtiStep.bumps occs body).run { s with regs := Register.SEE.set see s.regs } := rfl

private theorem bumps_run_cons (site : Nat) (occs : List Nat) (body : Prog) (s : State) :
    (BtiStep.bumps (site :: occs) body).run s =
      (BtiStep.bumps occs body).run (bumpState site s) := rfl

private theorem bumps_run_nil (body : Prog) (s : State) :
    (BtiStep.bumps [] body).run s = body.run s := rfl

private theorem toNat_natCast (n : Nat) : Sail.Int.toNatChecked (n : Int) = n := by
  simp only [Sail.Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

private theorem toNat_if0 :
    Sail.Int.toNatChecked (if (0#1 == 1#1) = true then (64 : Int) else 32) = 32 := rfl
private theorem toNat_if1 :
    Sail.Int.toNatChecked (if (1#1 == 1#1) = true then (64 : Int) else 32) = 64 := rfl
private theorem beq_if0 : (if (0#1 == 1#1) = true then 64 else 32) = 32 := rfl
private theorem beq_if1 : (if (1#1 == 1#1) = true then 64 else 32) = 64 := rfl

def decShift (sh : BitVec 2) : ShiftType :=
  if sh = 0#2 then ShiftType.ShiftType_LSL
  else if sh = 1#2 then ShiftType.ShiftType_LSR
  else if sh = 2#2 then ShiftType.ShiftType_ASR
  else ShiftType.ShiftType_ROR

private theorem decodeShift_eq (sh : BitVec 2) :
    DecodeShift sh = pure (decShift sh) := by
  have : sh = 0#2 ∨ sh = 1#2 ∨ sh = 2#2 ∨ sh = 3#2 := by revert sh; decide
  rcases this with rfl | rfl | rfl | rfl <;> rfl

def decExtend (opt : BitVec 3) : ExtendType :=
  match opt with
  | 0#3 => ExtendType.ExtendType_UXTB
  | 1#3 => ExtendType.ExtendType_UXTH
  | 2#3 => ExtendType.ExtendType_UXTW
  | 3#3 => ExtendType.ExtendType_UXTX
  | 4#3 => ExtendType.ExtendType_SXTB
  | 5#3 => ExtendType.ExtendType_SXTH
  | 6#3 => ExtendType.ExtendType_SXTW
  | _ => ExtendType.ExtendType_SXTX

private theorem decodeRegExtend_eq (opt : BitVec 3) :
    DecodeRegExtend opt = pure (decExtend opt) := by
  have : opt = 0#3 ∨ opt = 1#3 ∨ opt = 2#3 ∨ opt = 3#3 ∨
      opt = 4#3 ∨ opt = 5#3 ∨ opt = 6#3 ∨ opt = 7#3 := by revert opt; decide
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem access_imm6_5_eq (imm6 : BitVec 6) :
    (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access imm6 5]) == 1#1) =
      imm6.getLsbD 5 := by
  revert imm6; decide

/-! ## Certified decode routing for all 20 forms (explicit target arm, O(1)) -/

private theorem decode_adc {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7FE0FC00#32 = 0x1A000000#32) (hsee : Register.SEE.get s.regs < 6) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry
        (fld w 0 5) (fld w 5 5) (fld w 16 5) (fld w 29 1) (fld w 30 1) (fld w 31 1)
        { s with regs := Register.SEE.set 6 s.regs } :=
  decodeCertified_dataProcReg pc s 6 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_adcs {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7FE0FC00#32 = 0x3A000000#32) (hsee : Register.SEE.get s.regs < 7) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_adcs_aarch64_instrs_integer_arithmetic_add_sub_carry
        (fld w 0 5) (fld w 5 5) (fld w 16 5) (fld w 29 1) (fld w 30 1) (fld w 31 1)
        { s with regs := Register.SEE.set 7 s.regs } :=
  decodeCertified_dataProcReg pc s 7 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_sbc {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7FE0FC00#32 = 0x5A000000#32) (hsee : Register.SEE.get s.regs < 8) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_sbc_aarch64_instrs_integer_arithmetic_add_sub_carry
        (fld w 0 5) (fld w 5 5) (fld w 16 5) (fld w 29 1) (fld w 30 1) (fld w 31 1)
        { s with regs := Register.SEE.set 8 s.regs } :=
  decodeCertified_dataProcReg pc s 8 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_sbcs {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7FE0FC00#32 = 0x7A000000#32) (hsee : Register.SEE.get s.regs < 9) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry
        (fld w 0 5) (fld w 5 5) (fld w 16 5) (fld w 29 1) (fld w 30 1) (fld w 31 1)
        { s with regs := Register.SEE.set 9 s.regs } :=
  decodeCertified_dataProcReg pc s 9 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_add_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x0B000000#32) (hsee : Register.SEE.get s.regs < 14) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 22 2) (fld w 29 1) (fld w 30 1)
        (fld w 31 1) { s with regs := Register.SEE.set 14 s.regs } :=
  decodeCertified_dataProcReg pc s 14 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_adds_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x2B000000#32) (hsee : Register.SEE.get s.regs < 15) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 22 2) (fld w 29 1) (fld w 30 1)
        (fld w 31 1) { s with regs := Register.SEE.set 15 s.regs } :=
  decodeCertified_dataProcReg pc s 15 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_sub_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x4B000000#32) (hsee : Register.SEE.get s.regs < 16) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 22 2) (fld w 29 1) (fld w 30 1)
        (fld w 31 1) { s with regs := Register.SEE.set 16 s.regs } :=
  decodeCertified_dataProcReg pc s 16 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_subs_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x6B000000#32) (hsee : Register.SEE.get s.regs < 17) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 22 2) (fld w 29 1) (fld w 30 1)
        (fld w 31 1) { s with regs := Register.SEE.set 17 s.regs } :=
  decodeCertified_dataProcReg pc s 17 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_add_ext {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7FE00000#32 = 0x0B200000#32) (hsee : Register.SEE.get s.regs < 22) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 3) (fld w 13 3) (fld w 16 5) (fld w 29 1) (fld w 30 1)
        (fld w 31 1) { s with regs := Register.SEE.set 22 s.regs } :=
  decodeCertified_dataProcReg pc s 22 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_adds_ext {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7FE00000#32 = 0x2B200000#32) (hsee : Register.SEE.get s.regs < 23) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 3) (fld w 13 3) (fld w 16 5) (fld w 29 1) (fld w 30 1)
        (fld w 31 1) { s with regs := Register.SEE.set 23 s.regs } :=
  decodeCertified_dataProcReg pc s 23 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_sub_ext {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7FE00000#32 = 0x4B200000#32) (hsee : Register.SEE.get s.regs < 24) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 3) (fld w 13 3) (fld w 16 5) (fld w 29 1) (fld w 30 1)
        (fld w 31 1) { s with regs := Register.SEE.set 24 s.regs } :=
  decodeCertified_dataProcReg pc s 24 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_subs_ext {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7FE00000#32 = 0x6B200000#32) (hsee : Register.SEE.get s.regs < 25) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 3) (fld w 13 3) (fld w 16 5) (fld w 29 1) (fld w 30 1)
        (fld w 31 1) { s with regs := Register.SEE.set 25 s.regs } :=
  decodeCertified_dataProcReg pc s 25 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_and_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x0A000000#32) (hsee : Register.SEE.get s.regs < 48) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2)
        (fld w 31 1) { s with regs := Register.SEE.set 48 s.regs } :=
  decodeCertified_dataProcReg pc s 48 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_ands_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x6A000000#32) (hsee : Register.SEE.get s.regs < 49) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_ands_log_shift_aarch64_instrs_integer_logical_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2)
        (fld w 31 1) { s with regs := Register.SEE.set 49 s.regs } :=
  decodeCertified_dataProcReg pc s 49 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_bic_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x0A200000#32) (hsee : Register.SEE.get s.regs < 50) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2)
        (fld w 31 1) { s with regs := Register.SEE.set 50 s.regs } :=
  decodeCertified_dataProcReg pc s 50 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_bics_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x6A200000#32) (hsee : Register.SEE.get s.regs < 51) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_bics_aarch64_instrs_integer_logical_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2)
        (fld w 31 1) { s with regs := Register.SEE.set 51 s.regs } :=
  decodeCertified_dataProcReg pc s 51 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_eon_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x4A200000#32) (hsee : Register.SEE.get s.regs < 52) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_eon_aarch64_instrs_integer_logical_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2)
        (fld w 31 1) { s with regs := Register.SEE.set 52 s.regs } :=
  decodeCertified_dataProcReg pc s 52 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_eor_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x4A000000#32) (hsee : Register.SEE.get s.regs < 53) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2)
        (fld w 31 1) { s with regs := Register.SEE.set 53 s.regs } :=
  decodeCertified_dataProcReg pc s 53 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_orn_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x2A200000#32) (hsee : Register.SEE.get s.regs < 54) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2)
        (fld w 31 1) { s with regs := Register.SEE.set 54 s.regs } :=
  decodeCertified_dataProcReg pc s 54 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_orr_shift {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F200000#32 = 0x2A000000#32) (hsee : Register.SEE.get s.regs < 55) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 21 1) (fld w 22 2) (fld w 29 2)
        (fld w 31 1) { s with regs := Register.SEE.set 55 s.regs } :=
  decodeCertified_dataProcReg pc s 55 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
variable [hSpSet : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]

/-! ## 1. `AddSubCarry` (4 forms: `adc`, `adcs`, `sbc`, `sbcs`) -/

def addSubCarryProg (S op : Bool) (sf : BitVec 1) (Rd Rn Rm : BitVec 5) (fp : Footprint) : Prog :=
  BtiStep.bumps [3913, 3914] (Prog.setRegs (fun _ => addSubCarryWrite S op sf Rd Rn Rm) fp .done)

private theorem addSubCarry_decode_body (S op : Bool) (sf : BitVec 1) (Rd Rn Rm : BitVec 5)
    (fp : Footprint) (b : Bool) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = b) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (do
      let d : Int := (BitVec.toNat Rd)
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let datasize : Int := if ((sf == 1#1) : Bool) then 64 else 32
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_integer_arithmetic_add_sub_carry (Sail.Int.toNatChecked d)
        (Sail.Int.toNatChecked datasize) (Sail.Int.toNatChecked m) (Sail.Int.toNatChecked n)
        S op) : SailM Unit) s =
    (EodCases.eodW b (addSubCarryProg S op sf Rd Rn Rm fp)).run s := by
  refine hEod.eod_bind b _ _ s hb nrw aa64 ?_
  rw [toNat_natCast, toNat_natCast, toNat_natCast]
  rcases bv1_cases sf with rfl | rfl
  · dsimp only [toNat_if0]
    have h := exec_addSubCarry S op 0#1 Rd Rn Rm fp s
    dsimp only [beq_if0] at h
    exact h
  · dsimp only [toNat_if1]
    have h := exec_addSubCarry S op 1#1 Rd Rn Rm fp s
    dsimp only [beq_if1] at h
    exact h

theorem step_adc {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (Rm Rn Rd : BitVec 5) (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .adc_aarch64_instrs_integer_arithmetic_add_sub_carry s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 208#10 +++ Rm +++ 0#6 +++ Rn +++ Rd) &&& 0x7FE0FC00#32 = 0x1A000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 208#10 +++ Rm +++ 0#6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 6 []
      (EodCases.eodW b (addSubCarryProg false false sf Rd Rn Rm fp))).run s := by
  rw [decode_adc pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubCarry 208#10 sf Rm Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
  unfold decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry
  rw [show (208#10).extractLsb' 8 1 = 0#1 from rfl, show (208#10).extractLsb' 9 1 = 0#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubCarry_decode_body false false sf Rd Rn Rm fp b
    { s with regs := Register.SEE.set 6 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_adcs {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (Rm Rn Rd : BitVec 5) (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .adcs_aarch64_instrs_integer_arithmetic_add_sub_carry s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 464#10 +++ Rm +++ 0#6 +++ Rn +++ Rd) &&& 0x7FE0FC00#32 = 0x3A000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 464#10 +++ Rm +++ 0#6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 7 []
      (EodCases.eodW b (addSubCarryProg true false sf Rd Rn Rm fp))).run s := by
  rw [decode_adcs pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubCarry 464#10 sf Rm Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
  unfold decode_adcs_aarch64_instrs_integer_arithmetic_add_sub_carry
  rw [show (464#10).extractLsb' 8 1 = 1#1 from rfl, show (464#10).extractLsb' 9 1 = 0#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubCarry_decode_body true false sf Rd Rn Rm fp b
    { s with regs := Register.SEE.set 7 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_sbc {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (Rm Rn Rd : BitVec 5) (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .sbc_aarch64_instrs_integer_arithmetic_add_sub_carry s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 720#10 +++ Rm +++ 0#6 +++ Rn +++ Rd) &&& 0x7FE0FC00#32 = 0x5A000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 720#10 +++ Rm +++ 0#6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 8 []
      (EodCases.eodW b (addSubCarryProg false true sf Rd Rn Rm fp))).run s := by
  rw [decode_sbc pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubCarry 720#10 sf Rm Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
  unfold decode_sbc_aarch64_instrs_integer_arithmetic_add_sub_carry
  rw [show (720#10).extractLsb' 8 1 = 0#1 from rfl, show (720#10).extractLsb' 9 1 = 1#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubCarry_decode_body false true sf Rd Rn Rm fp b
    { s with regs := Register.SEE.set 8 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_sbcs {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (Rm Rn Rd : BitVec 5) (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 976#10 +++ Rm +++ 0#6 +++ Rn +++ Rd) &&& 0x7FE0FC00#32 = 0x7A000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 976#10 +++ Rm +++ 0#6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 9 []
      (EodCases.eodW b (addSubCarryProg true true sf Rd Rn Rm fp))).run s := by
  rw [decode_sbcs pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubCarry 976#10 sf Rm Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
  unfold decode_sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry
  rw [show (976#10).extractLsb' 8 1 = 1#1 from rfl, show (976#10).extractLsb' 9 1 = 1#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubCarry_decode_body true true sf Rd Rn Rm fp b
    { s with regs := Register.SEE.set 9 s.regs } hb ready.aarch64 ready.aa64el0

/-! ## 2. `AddSubShift` (4 forms: `add`, `adds`, `sub`, `subs`) -/

def addSubShiftBad (sf : BitVec 1) (shift : BitVec 2) (imm6 : BitVec 6) : Bool :=
  shift == 3#2 ||
    (sf == 0#1 &&
      BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access imm6 5]) == 1#1)

def addSubShiftProg (S op : Bool) (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5)
    (imm6 : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint) : Prog :=
  if addSubShiftBad sf shift imm6 = true then
    Prog.raise (fun _ => exception.Error_Undefined ())
  else
    Prog.bump 3918 (Prog.bump 3919 (Prog.bump 3920
      (Prog.setRegs (fun _ => addSubShiftWrite S op sf (decShift shift) imm6.toNat Rd Rn Rm)
        fp .done)))

private theorem addSubShift_decode_body (S op : Bool) (sf : BitVec 1) (shift : BitVec 2)
    (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint) (b : Bool) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = b) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (do
      let d : Int := (BitVec.toNat Rd)
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let datasize : Int := if ((sf == 1#1) : Bool) then 64 else 32
      if ((shift == 0b11#2) : Bool) then
        (do (__ArmCertEndOfDecode ()); sailThrow (exception.Error_Undefined ()))
      else
        (do
          if (((sf == 0#1) &&
              ((BitVec.setWidth 1 (Sail.BitVec.join1 [(Sail.BitVec.access imm6 5)])) == 1#1)) :
              Bool) then
            (do (__ArmCertEndOfDecode ()); sailThrow (exception.Error_Undefined ()))
          else
            (do
              let shift_type ← ((do DecodeShift shift) : SailM ShiftType)
              let shift_amount : Int := (BitVec.toNat imm6)
              (__ArmCertEndOfDecode ())
              (execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
                (Sail.Int.toNatChecked d) (Sail.Int.toNatChecked datasize)
                (Sail.Int.toNatChecked m) (Sail.Int.toNatChecked n) S
                (Sail.Int.toNatChecked shift_amount) shift_type op))) : SailM Unit) s =
    (EodCases.eodW b (addSubShiftProg S op sf shift Rm imm6 Rn Rd fp)).run s := by
  unfold addSubShiftProg addSubShiftBad
  by_cases h1 : (shift == 3#2) = true
  · simp only [h1, Bool.true_or, ↓reduceIte]
    exact hEod.eod_bind b _ _ s hb nrw aa64 rfl
  · simp only [h1, Bool.false_or, ↓reduceIte]
    by_cases h2 :
        (sf == 0#1 && BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access imm6 5]) == 1#1) =
          true
    · simp only [h2, ↓reduceIte]
      exact hEod.eod_bind b _ _ s hb nrw aa64 rfl
    · simp only [h2, ↓reduceIte, decodeShift_eq, pure_bind]
      refine hEod.eod_bind b _ _ s hb nrw aa64 ?_
      rw [toNat_natCast, toNat_natCast, toNat_natCast, toNat_natCast]
      rcases bv1_cases sf with rfl | rfl
      · dsimp only [toNat_if0]
        have h := exec_addSubShift S op 0#1 (decShift shift) imm6.toNat Rd Rn Rm fp s
        dsimp only [beq_if0] at h
        exact h
      · dsimp only [toNat_if1]
        have h := exec_addSubShift S op 1#1 (decShift shift) imm6.toNat Rd Rn Rm fp s
        dsimp only [beq_if1] at h
        exact h

theorem step_add_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 11#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x0B000000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 11#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 14 []
      (EodCases.eodW b (addSubShiftProg false false sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_add_shift pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubShift 11#7 sf shift Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  unfold decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
  rw [show (11#7).extractLsb' 5 1 = 0#1 from rfl, show (11#7).extractLsb' 6 1 = 0#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubShift_decode_body false false sf shift Rm imm6 Rn Rd fp b
    { s with regs := Register.SEE.set 14 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_adds_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 43#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x2B000000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 43#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 15 []
      (EodCases.eodW b (addSubShiftProg true false sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_adds_shift pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubShift 43#7 sf shift Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  unfold decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
  rw [show (43#7).extractLsb' 5 1 = 1#1 from rfl, show (43#7).extractLsb' 6 1 = 0#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubShift_decode_body true false sf shift Rm imm6 Rn Rd fp b
    { s with regs := Register.SEE.set 15 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_sub_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 75#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x4B000000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 75#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 16 []
      (EodCases.eodW b (addSubShiftProg false true sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_sub_shift pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubShift 75#7 sf shift Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  unfold decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
  rw [show (75#7).extractLsb' 5 1 = 0#1 from rfl, show (75#7).extractLsb' 6 1 = 1#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubShift_decode_body false true sf shift Rm imm6 Rn Rd fp b
    { s with regs := Register.SEE.set 16 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_subs_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 107#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x6B000000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 107#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 17 []
      (EodCases.eodW b (addSubShiftProg true true sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_subs_shift pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubShift 107#7 sf shift Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  unfold decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
  rw [show (107#7).extractLsb' 5 1 = 1#1 from rfl, show (107#7).extractLsb' 6 1 = 1#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubShift_decode_body true true sf shift Rm imm6 Rn Rd fp b
    { s with regs := Register.SEE.set 17 s.regs } hb ready.aarch64 ready.aa64el0

/-! ## 3. `AddSubExtend` (4 forms: `add_ext`, `adds_ext`, `sub_ext`, `subs_ext`) -/

def addSubExtProg (S op : Bool) (sf : BitVec 1) (Rm : BitVec 5) (opt imm3 : BitVec 3)
    (Rn Rd : BitVec 5) (fp : Footprint) : Prog :=
  if ((↑imm3.toNat : Int) >b 4) = true then
    Prog.raise (fun _ => exception.Error_Undefined ())
  else
    BtiStep.bumps [3928, 2457, 2458, 3929, 3930]
      (Prog.setRegs (fun _ => addSubExtWrite S op sf (decExtend opt) imm3.toNat Rd Rn Rm)
        fp .done)

private theorem addSubExt_decode_body (S op : Bool) (sf : BitVec 1) (Rm : BitVec 5)
    (opt imm3 : BitVec 3) (Rn Rd : BitVec 5) (fp : Footprint) (b : Bool) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (hb : featureAt s.regs .FEAT_BTI = b)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (do
      let d : Int := (BitVec.toNat Rd)
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let datasize : Int := if ((sf == 1#1) : Bool) then 64 else 32
      let extend_type ← ((do DecodeRegExtend opt) : SailM ExtendType)
      let shift : Int := (BitVec.toNat imm3)
      if ((shift >b 4) : Bool) then
        (do (__ArmCertEndOfDecode ()); sailThrow (exception.Error_Undefined ()))
      else
        (do
          (__ArmCertEndOfDecode ())
          (execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
            (Sail.Int.toNatChecked d) (Sail.Int.toNatChecked datasize) extend_type
            (Sail.Int.toNatChecked m) (Sail.Int.toNatChecked n) S
            (Sail.Int.toNatChecked shift) op)) : SailM Unit) s =
    (EodCases.eodW b (addSubExtProg S op sf Rm opt imm3 Rn Rd fp)).run s := by
  unfold addSubExtProg
  simp only [decodeRegExtend_eq, pure_bind]
  by_cases h : ((↑imm3.toNat : Int) >b 4) = true
  · simp only [h, ↓reduceIte]
    exact hEod.eod_bind b _ _ s hb nrw aa64 rfl
  · simp only [h, ↓reduceIte]
    have hamt : imm3.toNat ≤ 4 := by
      simp only [decide_eq_true_eq] at h; omega
    refine hEod.eod_bind b _ _ s hb nrw aa64 ?_
    rw [toNat_natCast, toNat_natCast, toNat_natCast, toNat_natCast]
    rcases bv1_cases sf with rfl | rfl
    · dsimp only [toNat_if0]
      have h1 := exec_addSubExtend S op 0#1 (decExtend opt) imm3.toNat hamt Rd Rn Rm fp s hel0
      dsimp only [beq_if0] at h1
      exact h1
    · dsimp only [toNat_if1]
      have h1 := exec_addSubExtend S op 1#1 (decExtend opt) imm3.toNat hamt Rd Rn Rm fp s hel0
      dsimp only [beq_if1] at h1
      exact h1

theorem step_add_ext {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (Rm : BitVec 5) (opt imm3 : BitVec 3) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 89#10 +++ Rm +++ opt +++ imm3 +++ Rn +++ Rd) &&& 0x7FE00000#32 =
      0x0B200000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 89#10 +++ Rm +++ opt +++ imm3 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 22 []
      (EodCases.eodW b (addSubExtProg false false sf Rm opt imm3 Rn Rd fp))).run s := by
  rw [decode_add_ext pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubExt 89#10 sf Rm opt imm3 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  unfold decode_add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
  rw [show (89#10).extractLsb' 8 1 = 0#1 from rfl, show (89#10).extractLsb' 9 1 = 0#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubExt_decode_body false false sf Rm opt imm3 Rn Rd fp b
    { s with regs := Register.SEE.set 22 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

theorem step_adds_ext {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (Rm : BitVec 5) (opt imm3 : BitVec 3) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 345#10 +++ Rm +++ opt +++ imm3 +++ Rn +++ Rd) &&& 0x7FE00000#32 =
      0x2B200000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 345#10 +++ Rm +++ opt +++ imm3 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 23 []
      (EodCases.eodW b (addSubExtProg true false sf Rm opt imm3 Rn Rd fp))).run s := by
  rw [decode_adds_ext pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubExt 345#10 sf Rm opt imm3 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  unfold decode_adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
  rw [show (345#10).extractLsb' 8 1 = 1#1 from rfl, show (345#10).extractLsb' 9 1 = 0#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubExt_decode_body true false sf Rm opt imm3 Rn Rd fp b
    { s with regs := Register.SEE.set 23 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

theorem step_sub_ext {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (Rm : BitVec 5) (opt imm3 : BitVec 3) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 601#10 +++ Rm +++ opt +++ imm3 +++ Rn +++ Rd) &&& 0x7FE00000#32 =
      0x4B200000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 601#10 +++ Rm +++ opt +++ imm3 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 24 []
      (EodCases.eodW b (addSubExtProg false true sf Rm opt imm3 Rn Rd fp))).run s := by
  rw [decode_sub_ext pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubExt 601#10 sf Rm opt imm3 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  unfold decode_sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
  rw [show (601#10).extractLsb' 8 1 = 0#1 from rfl, show (601#10).extractLsb' 9 1 = 1#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubExt_decode_body false true sf Rm opt imm3 Rn Rd fp b
    { s with regs := Register.SEE.set 24 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

theorem step_subs_ext {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (Rm : BitVec 5) (opt imm3 : BitVec 3) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 857#10 +++ Rm +++ opt +++ imm3 +++ Rn +++ Rd) &&& 0x7FE00000#32 =
      0x6B200000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 857#10 +++ Rm +++ opt +++ imm3 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 25 []
      (EodCases.eodW b (addSubExtProg true true sf Rm opt imm3 Rn Rd fp))).run s := by
  rw [decode_subs_ext pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_addSubExt 857#10 sf Rm opt imm3 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  unfold decode_subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
  rw [show (857#10).extractLsb' 8 1 = 1#1 from rfl, show (857#10).extractLsb' 9 1 = 1#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubExt_decode_body true true sf Rm opt imm3 Rn Rd fp b
    { s with regs := Register.SEE.set 25 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

/-! ## 4. `LogicalShift` (8 forms: `and`, `ands`, `bic`, `bics`, `eon`, `eor`, `orn`, `orr`) -/

private theorem logShift_opc_0 :
    (match (0#2 : BitVec 2) with
      | 0b00 => (let op := LogicalOp.LogicalOp_AND; let setflags := false; (op, setflags))
      | 0b01 => (let op := LogicalOp.LogicalOp_ORR; let setflags := false; (op, setflags))
      | 0b10 => (let op := LogicalOp.LogicalOp_EOR; let setflags := false; (op, setflags))
      | _ => (let op := LogicalOp.LogicalOp_AND; let setflags := true; (op, setflags))) =
    (LogicalOp.LogicalOp_AND, false) := rfl

private theorem logShift_opc_1 :
    (match (1#2 : BitVec 2) with
      | 0b00 => (let op := LogicalOp.LogicalOp_AND; let setflags := false; (op, setflags))
      | 0b01 => (let op := LogicalOp.LogicalOp_ORR; let setflags := false; (op, setflags))
      | 0b10 => (let op := LogicalOp.LogicalOp_EOR; let setflags := false; (op, setflags))
      | _ => (let op := LogicalOp.LogicalOp_AND; let setflags := true; (op, setflags))) =
    (LogicalOp.LogicalOp_ORR, false) := rfl

private theorem logShift_opc_2 :
    (match (2#2 : BitVec 2) with
      | 0b00 => (let op := LogicalOp.LogicalOp_AND; let setflags := false; (op, setflags))
      | 0b01 => (let op := LogicalOp.LogicalOp_ORR; let setflags := false; (op, setflags))
      | 0b10 => (let op := LogicalOp.LogicalOp_EOR; let setflags := false; (op, setflags))
      | _ => (let op := LogicalOp.LogicalOp_AND; let setflags := true; (op, setflags))) =
    (LogicalOp.LogicalOp_EOR, false) := rfl

private theorem logShift_opc_3 :
    (match (3#2 : BitVec 2) with
      | 0b00 => (let op := LogicalOp.LogicalOp_AND; let setflags := false; (op, setflags))
      | 0b01 => (let op := LogicalOp.LogicalOp_ORR; let setflags := false; (op, setflags))
      | 0b10 => (let op := LogicalOp.LogicalOp_EOR; let setflags := false; (op, setflags))
      | _ => (let op := LogicalOp.LogicalOp_AND; let setflags := true; (op, setflags))) =
    (LogicalOp.LogicalOp_AND, true) := rfl

def logShiftProg (op : LogicalOp) (inv S : Bool) (sf : BitVec 1) (shift : BitVec 2)
    (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint) : Prog :=
  if (sf == 0#1 && imm6.getLsbD 5) = true then
    Prog.raise (fun _ => exception.Error_Undefined ())
  else
    BtiStep.bumps [3957]
      (Prog.setRegs (fun _ => logShiftWrite op inv S sf (decShift shift) imm6.toNat Rd Rn Rm)
        fp .done)

private theorem logShift_decode_body (op : LogicalOp) (inv S : Bool) (s0 s1 : Nat)
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (b : Bool) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = b) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (do
      let d : Int := (BitVec.toNat Rd)
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let datasize : Int := if ((sf == 1#1) : Bool) then 64 else 32
      let _ ← ((do undefined_bool_at (← occLabel s0) ()) : SailM Bool)
      let _ ← ((do undefined_LogicalOp (← occLabel s1) ()) : SailM LogicalOp)
      if (((sf == 0#1) &&
          ((BitVec.setWidth 1 (Sail.BitVec.join1 [(Sail.BitVec.access imm6 5)])) == 1#1)) : Bool)
      then
        (do (__ArmCertEndOfDecode ()); sailThrow (exception.Error_Undefined ()))
      else
        (do
          let shift_type ← ((do DecodeShift shift) : SailM ShiftType)
          let shift_amount : Int := (BitVec.toNat imm6)
          (__ArmCertEndOfDecode ())
          (execute_aarch64_instrs_integer_logical_shiftedreg (Sail.Int.toNatChecked d)
            (Sail.Int.toNatChecked datasize) inv (Sail.Int.toNatChecked m)
            (Sail.Int.toNatChecked n) op S (Sail.Int.toNatChecked shift_amount) shift_type))
        : SailM Unit) s =
    (BtiStep.bumps [s0, s1]
      (EodCases.eodW b (logShiftProg op inv S sf shift Rm imm6 Rn Rd fp))).run s := by
  unfold logShiftProg
  rw [bumps_run_cons, bumps_run_cons, bumps_run_nil, dead_undef_bool_bind]
  simp only [undefined_LogicalOp, dead_internal_pick_bind, access_imm6_5_eq]
  by_cases h : (sf == 0#1 && imm6.getLsbD 5) = true
  · simp only [h, ↓reduceIte]
    exact hEod.eod_bind b _ _ (bumpState s1 (bumpState s0 s)) hb nrw aa64 rfl
  · simp only [h, ↓reduceIte, decodeShift_eq, pure_bind]
    refine hEod.eod_bind b _ _ (bumpState s1 (bumpState s0 s)) hb nrw aa64 ?_
    rw [toNat_natCast, toNat_natCast, toNat_natCast, toNat_natCast]
    rcases bv1_cases sf with rfl | rfl
    · dsimp only [toNat_if0]
      have h1 := exec_logicalShift op inv S 0#1 (decShift shift) imm6.toNat Rd Rn Rm fp
        (bumpState s1 (bumpState s0 s))
      dsimp only [beq_if0] at h1
      exact h1
    · dsimp only [toNat_if1]
      have h1 := exec_logicalShift op inv S 1#1 (decShift shift) imm6.toNat Rd Rn Rm fp
        (bumpState s1 (bumpState s0 s))
      dsimp only [beq_if1] at h1
      exact h1

theorem step_and_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .and_log_shift_aarch64_instrs_integer_logical_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 10#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x0A000000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 10#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 48 [3958, 3959]
      (EodCases.eodW b
        (logShiftProg LogicalOp.LogicalOp_AND false false sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_and_shift pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_logShift 10#7 sf shift 0#1 Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  rw [show (10#7).extractLsb' 5 2 = 0#2 from rfl]
  unfold decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg
  simp only [logShift_opc_0, BitVec.reduceBEq]
  exact logShift_decode_body LogicalOp.LogicalOp_AND false false 3958 3959 sf shift Rm imm6 Rn Rd
    fp b { s with regs := Register.SEE.set 48 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_ands_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .ands_log_shift_aarch64_instrs_integer_logical_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 106#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x6A000000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 106#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 49 [3960, 3961]
      (EodCases.eodW b
        (logShiftProg LogicalOp.LogicalOp_AND false true sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_ands_shift pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_logShift 106#7 sf shift 0#1 Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  rw [show (106#7).extractLsb' 5 2 = 3#2 from rfl]
  unfold decode_ands_log_shift_aarch64_instrs_integer_logical_shiftedreg
  simp only [logShift_opc_3, BitVec.reduceBEq]
  exact logShift_decode_body LogicalOp.LogicalOp_AND false true 3960 3961 sf shift Rm imm6 Rn Rd
    fp b { s with regs := Register.SEE.set 49 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_bic_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .bic_log_shift_aarch64_instrs_integer_logical_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 10#7 +++ shift +++ 1#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x0A200000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 10#7 +++ shift +++ 1#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 50 [3962, 3963]
      (EodCases.eodW b
        (logShiftProg LogicalOp.LogicalOp_AND true false sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_bic_shift pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_logShift 10#7 sf shift 1#1 Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  rw [show (10#7).extractLsb' 5 2 = 0#2 from rfl]
  unfold decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg
  simp only [logShift_opc_0, BitVec.reduceBEq]
  exact logShift_decode_body LogicalOp.LogicalOp_AND true false 3962 3963 sf shift Rm imm6 Rn Rd
    fp b { s with regs := Register.SEE.set 50 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_bics_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .bics_aarch64_instrs_integer_logical_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 106#7 +++ shift +++ 1#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x6A200000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 106#7 +++ shift +++ 1#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 51 [3964, 3965]
      (EodCases.eodW b
        (logShiftProg LogicalOp.LogicalOp_AND true true sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_bics_shift pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_logShift 106#7 sf shift 1#1 Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  rw [show (106#7).extractLsb' 5 2 = 3#2 from rfl]
  unfold decode_bics_aarch64_instrs_integer_logical_shiftedreg
  simp only [logShift_opc_3, BitVec.reduceBEq]
  exact logShift_decode_body LogicalOp.LogicalOp_AND true true 3964 3965 sf shift Rm imm6 Rn Rd
    fp b { s with regs := Register.SEE.set 51 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_eon_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .eon_aarch64_instrs_integer_logical_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 74#7 +++ shift +++ 1#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x4A200000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 74#7 +++ shift +++ 1#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 52 [3966, 3967]
      (EodCases.eodW b
        (logShiftProg LogicalOp.LogicalOp_EOR true false sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_eon_shift pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_logShift 74#7 sf shift 1#1 Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  rw [show (74#7).extractLsb' 5 2 = 2#2 from rfl]
  unfold decode_eon_aarch64_instrs_integer_logical_shiftedreg
  simp only [logShift_opc_2, BitVec.reduceBEq]
  exact logShift_decode_body LogicalOp.LogicalOp_EOR true false 3966 3967 sf shift Rm imm6 Rn Rd
    fp b { s with regs := Register.SEE.set 52 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_eor_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .eor_log_shift_aarch64_instrs_integer_logical_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 74#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x4A000000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 74#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 53 [3968, 3969]
      (EodCases.eodW b
        (logShiftProg LogicalOp.LogicalOp_EOR false false sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_eor_shift pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_logShift 74#7 sf shift 0#1 Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  rw [show (74#7).extractLsb' 5 2 = 2#2 from rfl]
  unfold decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg
  simp only [logShift_opc_2, BitVec.reduceBEq]
  exact logShift_decode_body LogicalOp.LogicalOp_EOR false false 3968 3969 sf shift Rm imm6 Rn Rd
    fp b { s with regs := Register.SEE.set 53 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_orn_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .orn_log_shift_aarch64_instrs_integer_logical_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 42#7 +++ shift +++ 1#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x2A200000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 42#7 +++ shift +++ 1#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 54 [3970, 3971]
      (EodCases.eodW b
        (logShiftProg LogicalOp.LogicalOp_ORR true false sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_orn_shift pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_logShift 42#7 sf shift 1#1 Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  rw [show (42#7).extractLsb' 5 2 = 1#2 from rfl]
  unfold decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg
  simp only [logShift_opc_1, BitVec.reduceBEq]
  exact logShift_decode_body LogicalOp.LogicalOp_ORR true false 3970 3971 sf shift Rm imm6 Rn Rd
    fp b { s with regs := Register.SEE.set 54 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_orr_shift {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (shift : BitVec 2) (Rm : BitVec 5) (imm6 : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .orr_log_shift_aarch64_instrs_integer_logical_shiftedreg s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 42#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) &&& 0x7F200000#32 =
      0x2A000000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 42#7 +++ shift +++ 0#1 +++ Rm +++ imm6 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 55 [3972, 3973]
      (EodCases.eodW b
        (logShiftProg LogicalOp.LogicalOp_ORR false false sf shift Rm imm6 Rn Rd fp))).run s := by
  rw [decode_orr_shift pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_logShift 42#7 sf shift 0#1 Rm imm6 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2]
  rw [show (42#7).extractLsb' 5 2 = 1#2 from rfl]
  unfold decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg
  simp only [logShift_opc_1, BitVec.reduceBEq]
  exact logShift_decode_body LogicalOp.LogicalOp_ORR false false 3972 3973 sf shift Rm imm6 Rn Rd
    fp b { s with regs := Register.SEE.set 55 s.regs } hb ready.aarch64 ready.aa64el0

end IsaWitness.ModelIface.Decode.FormsStep.DataProcRegA

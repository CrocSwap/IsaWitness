/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.DataProcImm

/-!
# `FormsStep.DataProcImmStep`: certified `__DecodeA64` step theorems for all 17 `DataProcImm` forms

Connects `decodeCertified_dataProcImm` + `EndOfDecode` + `BitMasks.decodeMasks_run` + the 6 generic
family execution theorems in `FormsStep.DataProcImm`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.Groups.DataProcImm
open IsaWitness.ModelIface.Decode.FormsStep.IntKit
open IsaWitness.ModelIface.Decode.FormsStep.DataProcImm
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.DataProcImm

/-! ## Shared `fld` extraction lemmas (one per field layout, O(1) via `extract_append_*`) -/

private theorem fld_addSubImm (mid : BitVec 8) (sf : BitVec 1) (sh : BitVec 1)
    (imm12 : BitVec 12) (Rn Rd : BitVec 5) :
    let w := sf +++ mid +++ sh +++ imm12 +++ Rn +++ Rd
    fld w 0 5 = Rd ∧ fld w 5 5 = Rn ∧ fld w 10 12 = imm12 ∧ fld w 22 1 = sh ∧
    fld w 29 1 = mid.extractLsb' 6 1 ∧ fld w 30 1 = mid.extractLsb' 7 1 ∧ fld w 31 1 = sf := by
  simp only [fld_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extract_append_zero _ Rd
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 6 1 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 7 1 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega)]
    exact BitVec.extractLsb'_eq_self

private theorem fld_adr (op : BitVec 1) (immlo : BitVec 2) (immhi : BitVec 19) (Rd : BitVec 5) :
    let w := op +++ immlo +++ 16#5 +++ immhi +++ Rd
    fld w 0 5 = Rd ∧ fld w 5 19 = immhi ∧ fld w 29 2 = immlo ∧ fld w 31 1 = op := by
  simp only [fld_eq]; refine ⟨?_, ?_, ?_, ?_⟩
  · exact extract_append_zero _ Rd
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact BitVec.extractLsb'_eq_self

private theorem fld_moveWide (mid : BitVec 8) (sf : BitVec 1) (hw : BitVec 2)
    (imm16 : BitVec 16) (Rd : BitVec 5) :
    let w := sf +++ mid +++ hw +++ imm16 +++ Rd
    fld w 0 5 = Rd ∧ fld w 5 16 = imm16 ∧ fld w 21 2 = hw ∧
    fld w 29 2 = mid.extractLsb' 6 2 ∧ fld w 31 1 = sf := by
  simp only [fld_eq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact extract_append_zero _ Rd
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_zero]
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega)]
    exact extract_append_lo sf mid 6 2 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact BitVec.extractLsb'_eq_self

private theorem fld_extr (sf N : BitVec 1) (Rm : BitVec 5) (imms : BitVec 6) (Rn Rd : BitVec 5) :
    let w := sf +++ 39#8 +++ N +++ 0#1 +++ Rm +++ imms +++ Rn +++ Rd
    fld w 0 5 = Rd ∧ fld w 5 5 = Rn ∧ fld w 10 6 = imms ∧ fld w 16 5 = Rm ∧
    fld w 22 1 = N ∧ fld w 31 1 = sf := by
  simp only [fld_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega)]
    exact BitVec.extractLsb'_eq_self

private theorem fld_maskImm (mid : BitVec 8) (sf N : BitVec 1) (immr imms : BitVec 6)
    (Rn Rd : BitVec 5) :
    let w := sf +++ mid +++ N +++ immr +++ imms +++ Rn +++ Rd
    fld w 0 5 = Rd ∧ fld w 5 5 = Rn ∧ fld w 10 6 = imms ∧ fld w 16 6 = immr ∧
    fld w 22 1 = N ∧ fld w 29 2 = mid.extractLsb' 6 2 ∧ fld w 31 1 = sf := by
  simp only [fld_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    exact extract_append_lo sf mid 6 2 (by omega)
  · rw [extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega),
        extract_append_hi _ _ _ _ (by omega), extract_append_hi _ _ _ _ (by omega)]
    exact BitVec.extractLsb'_eq_self

/-! ## Certified decode routing for all 17 `DataProcImm` forms (explicit target arm, O(1)) -/

private theorem decode_add {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0x7F800000#32 = 0x11000000#32) (hsee : Register.SEE.get s.regs < 18) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate
        (fld w 0 5) (fld w 5 5) (fld w 10 12) (fld w 22 1) (fld w 29 1) (fld w 30 1) (fld w 31 1)
        { s with regs := Register.SEE.set 18 s.regs } :=
  decodeCertified_dataProcImm pc s 18 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_adds {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x31000000#32) (hsee : Register.SEE.get s.regs < 19) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate
        (fld w 0 5) (fld w 5 5) (fld w 10 12) (fld w 22 1) (fld w 29 1) (fld w 30 1) (fld w 31 1)
        { s with regs := Register.SEE.set 19 s.regs } :=
  decodeCertified_dataProcImm pc s 19 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_sub {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0x7F800000#32 = 0x51000000#32) (hsee : Register.SEE.get s.regs < 20) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate
        (fld w 0 5) (fld w 5 5) (fld w 10 12) (fld w 22 1) (fld w 29 1) (fld w 30 1) (fld w 31 1)
        { s with regs := Register.SEE.set 20 s.regs } :=
  decodeCertified_dataProcImm pc s 20 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_subs {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x71000000#32) (hsee : Register.SEE.get s.regs < 21) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate
        (fld w 0 5) (fld w 5 5) (fld w 10 12) (fld w 22 1) (fld w 29 1) (fld w 30 1) (fld w 31 1)
        { s with regs := Register.SEE.set 21 s.regs } :=
  decodeCertified_dataProcImm pc s 21 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_adr {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0x9F000000#32 = 0x10000000#32) (hsee : Register.SEE.get s.regs < 34) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_adr_aarch64_instrs_integer_arithmetic_address_pc_rel
        (fld w 0 5) (fld w 5 19) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 34 s.regs } :=
  decodeCertified_dataProcImm pc s 34 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_adrp {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x9F000000#32 = 0x90000000#32) (hsee : Register.SEE.get s.regs < 35) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel
        (fld w 0 5) (fld w 5 19) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 35 s.regs } :=
  decodeCertified_dataProcImm pc s 35 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_movk {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x72800000#32) (hsee : Register.SEE.get s.regs < 696) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide
        (fld w 0 5) (fld w 5 16) (fld w 21 2) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 696 s.regs } :=
  decodeCertified_dataProcImm pc s 696 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_movn {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x12800000#32) (hsee : Register.SEE.get s.regs < 697) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_movn_aarch64_instrs_integer_ins_ext_insert_movewide
        (fld w 0 5) (fld w 5 16) (fld w 21 2) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 697 s.regs } :=
  decodeCertified_dataProcImm pc s 697 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_movz {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x52800000#32) (hsee : Register.SEE.get s.regs < 698) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_movz_aarch64_instrs_integer_ins_ext_insert_movewide
        (fld w 0 5) (fld w 5 16) (fld w 21 2) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 698 s.regs } :=
  decodeCertified_dataProcImm pc s 698 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_extr {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7FA00000#32 = 0x13800000#32) (hsee : Register.SEE.get s.regs < 206) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 5) (fld w 22 1) (fld w 31 1)
        { s with regs := Register.SEE.set 206 s.regs } :=
  decodeCertified_dataProcImm pc s 206 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_and_imm {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x12000000#32) (hsee : Register.SEE.get s.regs < 40) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_and_log_imm_aarch64_instrs_integer_logical_immediate
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 40 s.regs } :=
  decodeCertified_dataProcImm pc s 40 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_ands_imm {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x72000000#32) (hsee : Register.SEE.get s.regs < 41) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_ands_log_imm_aarch64_instrs_integer_logical_immediate
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 41 s.regs } :=
  decodeCertified_dataProcImm pc s 41 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_eor_imm {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x52000000#32) (hsee : Register.SEE.get s.regs < 42) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_eor_log_imm_aarch64_instrs_integer_logical_immediate
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 42 s.regs } :=
  decodeCertified_dataProcImm pc s 42 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_orr_imm {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x32000000#32) (hsee : Register.SEE.get s.regs < 43) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_orr_log_imm_aarch64_instrs_integer_logical_immediate
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 43 s.regs } :=
  decodeCertified_dataProcImm pc s 43 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_bfm {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0x7F800000#32 = 0x33000000#32) (hsee : Register.SEE.get s.regs < 76) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_bfm_aarch64_instrs_integer_bitfield
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 76 s.regs } :=
  decodeCertified_dataProcImm pc s 76 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_sbfm {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x13000000#32) (hsee : Register.SEE.get s.regs < 77) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_sbfm_aarch64_instrs_integer_bitfield
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 77 s.regs } :=
  decodeCertified_dataProcImm pc s 77 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

private theorem decode_ubfm {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32)
    (s : State) (hw : w &&& 0x7F800000#32 = 0x53000000#32) (hsee : Register.SEE.get s.regs < 78) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_ubfm_aarch64_instrs_integer_bitfield
        (fld w 0 5) (fld w 5 5) (fld w 10 6) (fld w 16 6) (fld w 22 1) (fld w 29 2) (fld w 31 1)
        { s with regs := Register.SEE.set 78 s.regs } :=
  decodeCertified_dataProcImm pc s 78 _ hw (by decide) (by decide) hsee []
    (fun _ h => by cases h) (by decide) rfl

/-! ## Shared decode-body helpers -/

private theorem decodePrefix_run (see : Int) (occs : List Nat) (body : Prog) (s : State) :
    (BtiStep.decodePrefix see occs body).run s =
      (BtiStep.bumps occs body).run { s with regs := Register.SEE.set see s.regs } := rfl

private theorem bumps_run_cons (site : Nat) (occs : List Nat) (body : Prog) (s : State) :
    (BtiStep.bumps (site :: occs) body).run s =
      (BtiStep.bumps occs body).run (bumpState site s) := rfl

private theorem bumps_run_nil (body : Prog) (s : State) :
    (BtiStep.bumps [] body).run s = body.run s := rfl

private theorem eq_if0 : (if 0#1 = 1#1 then 64 else 32) = 32 := rfl
private theorem eq_if1 : (if 1#1 = 1#1 then 64 else 32) = 64 := rfl
private theorem beq_if0 : (if (0#1 == 1#1) = true then 64 else 32) = 32 := rfl
private theorem beq_if1 : (if (1#1 == 1#1) = true then 64 else 32) = 64 := rfl
private theorem toNat_if0 : Sail.Int.toNatChecked (if (0#1 == 1#1) = true then (64 : Int) else 32)
    = 32 := rfl
private theorem toNat_if1 : Sail.Int.toNatChecked (if (1#1 == 1#1) = true then (64 : Int) else 32)
    = 64 := rfl
private theorem toNat_natCast (n : Nat) : Sail.Int.toNatChecked (n : Int) = n := by
  simp only [Sail.Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

private theorem toNat_if_sf_eq (sf : BitVec 1) :
    Sail.Int.toNatChecked (if (sf == 1#1) = true then (64 : Int) else 32) =
      (if sf = 1#1 then 64 else 32) := by
  rcases bv1_cases sf with rfl | rfl <;> decide

private theorem bit_access_1 (hw : BitVec 2) :
    ((BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access hw 1])) == 1#1) = hw.getLsbD 1 := by
  revert hw; decide

private theorem bit_access_5_eq1 (x : BitVec 6) :
    ((BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access x 5])) == 1#1) = x.getLsbD 5 := by
  revert x; decide

private theorem bit_access_5_ne0 (x : BitVec 6) :
    ((BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access x 5])) != 0#1) = x.getLsbD 5 := by
  revert x; decide

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
variable [hSpSet : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]

/-! ## 1. `AddSubImm` (4 forms) -/

def addSubImmProg (S op : Bool) (sf : BitVec 1) (Rd Rn : BitVec 5)
    (imm12 : BitVec 12) (sh : BitVec 1) (fp : Footprint) : Prog :=
  .bump 3921 (.bump 3922 (.bump 3923
    (.setRegs (fun _ => addSubImmWrite S op sf Rd Rn imm12 sh) fp .done)))

private theorem addSubImm_decode_body (S op : Bool) (site : Nat)
    (sf : BitVec 1) (Rd Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1)
    (fp : Footprint) (b : Bool) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (hb : featureAt s.regs .FEAT_BTI = b)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    let datasize : Int := if (sf == 1#1) then 64 else 32
    (do
      let _ ← ((do
        ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel site)
          (Sail.Int.toNatChecked datasize)))) : SailM (BitVec (Sail.Int.toNatChecked datasize)))
      let imm : BitVec (Sail.Int.toNatChecked datasize) :=
        match sh with
        | 0 => Sail.BitVec.castWidth (Sail.BitVec.zeroExtend imm12 (Sail.Int.toNatChecked datasize))
        | _ => Sail.BitVec.castWidth (Sail.BitVec.zeroExtend (imm12 +++ (Zeros (n := 12)))
            (Sail.Int.toNatChecked datasize))
      __ArmCertEndOfDecode ()
      execute_aarch64_instrs_integer_arithmetic_add_sub_immediate
        (Sail.Int.toNatChecked (Rd.toNat : Int)) (Sail.Int.toNatChecked datasize)
        (Sail.BitVec.castWidth imm) (Sail.Int.toNatChecked (Rn.toNat : Int)) S op) s =
    (BtiStep.bumps [site] (EodCases.eodW b (addSubImmProg S op sf Rd Rn imm12 sh fp))).run s := by
  rcases bv1_cases sf with rfl | rfl
  · dsimp only [toNat_if0]
    rw [bumps_run_cons, bumps_run_nil, dead_undef_bv_map_bind]
    refine hEod.eod_bind b _ _ (bumpState site s) hb nrw aa64 ?_
    rw [toNat_natCast, toNat_natCast, Sail.BitVec.castWidth_eq]
    have h := exec_addSubImm S op 0#1 Rd Rn imm12 sh fp (bumpState site s) hel0
    dsimp only [beq_if0] at h
    exact h
  · dsimp only [toNat_if1]
    rw [bumps_run_cons, bumps_run_nil, dead_undef_bv_map_bind]
    refine hEod.eod_bind b _ _ (bumpState site s) hb nrw aa64 ?_
    rw [toNat_natCast, toNat_natCast, Sail.BitVec.castWidth_eq]
    have h := exec_addSubImm S op 1#1 Rd Rn imm12 sh fp (bumpState site s) hel0
    dsimp only [beq_if1] at h
    exact h

theorem step_add {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (sh : BitVec 1) (imm12 : BitVec 12) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 34#8 +++ sh +++ imm12 +++ Rn +++ Rd) &&& 0x7F800000#32 = 0x11000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 34#8 +++ sh +++ imm12 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 18 [3924]
      (EodCases.eodW b (addSubImmProg false false sf Rd Rn imm12 sh fp))).run s := by
  rw [decode_add pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_addSubImm 34#8 sf sh imm12 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate
  rw [show (34#8).extractLsb' 6 1 = 0#1 from rfl, show (34#8).extractLsb' 7 1 = 0#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubImm_decode_body false false 3924 sf Rd Rn imm12 sh fp b
    { s with regs := Register.SEE.set 18 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

theorem step_adds {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (sh : BitVec 1) (imm12 : BitVec 12) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 98#8 +++ sh +++ imm12 +++ Rn +++ Rd) &&& 0x7F800000#32 = 0x31000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 98#8 +++ sh +++ imm12 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 19 [3925]
      (EodCases.eodW b (addSubImmProg true false sf Rd Rn imm12 sh fp))).run s := by
  rw [decode_adds pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_addSubImm 98#8 sf sh imm12 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate
  rw [show (98#8).extractLsb' 6 1 = 1#1 from rfl, show (98#8).extractLsb' 7 1 = 0#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubImm_decode_body true false 3925 sf Rd Rn imm12 sh fp b
    { s with regs := Register.SEE.set 19 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

theorem step_sub {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (sh : BitVec 1) (imm12 : BitVec 12) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 162#8 +++ sh +++ imm12 +++ Rn +++ Rd) &&& 0x7F800000#32 = 0x51000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 162#8 +++ sh +++ imm12 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 20 [3926]
      (EodCases.eodW b (addSubImmProg false true sf Rd Rn imm12 sh fp))).run s := by
  rw [decode_sub pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_addSubImm 162#8 sf sh imm12 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate
  rw [show (162#8).extractLsb' 6 1 = 0#1 from rfl, show (162#8).extractLsb' 7 1 = 1#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubImm_decode_body false true 3926 sf Rd Rn imm12 sh fp b
    { s with regs := Register.SEE.set 20 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

theorem step_subs {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (sh : BitVec 1) (imm12 : BitVec 12) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 226#8 +++ sh +++ imm12 +++ Rn +++ Rd) &&& 0x7F800000#32 = 0x71000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 226#8 +++ sh +++ imm12 +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 21 [3927]
      (EodCases.eodW b (addSubImmProg true true sf Rd Rn imm12 sh fp))).run s := by
  rw [decode_subs pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_addSubImm 226#8 sf sh imm12 Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate
  rw [show (226#8).extractLsb' 6 1 = 1#1 from rfl, show (226#8).extractLsb' 7 1 = 1#1 from rfl]
  simp only [BitVec.reduceBEq]
  exact addSubImm_decode_body true true 3927 sf Rd Rn imm12 sh fp b
    { s with regs := Register.SEE.set 21 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

/-! ## 2. `AddressRelative` (2 forms) -/

def
    adrProg
    (page : Bool) (Rd : BitVec 5) (hi : BitVec 19) (lo : BitVec 2) (fp : Footprint) : Prog :=
  .setRegs (fun _ r => writeX64 Rd (adrValue page hi lo r) r) fp .done

private theorem adr_decode_body (page : Bool) (site : Nat)
    (Rd : BitVec 5) (hi : BitVec 19) (lo : BitVec 2) (fp : Footprint) (b : Bool) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = b) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (do
      let _ ← ((do undefined_bitvector_at (← occLabel site) 64) : SailM (BitVec 64))
      let imm : BitVec 64 :=
        if page then sign_extend ((hi +++ lo) +++ (Zeros (n := 12))) 64
        else sign_extend (hi +++ lo) 64
      __ArmCertEndOfDecode ()
      execute_aarch64_instrs_integer_arithmetic_address_pc_rel
        (Sail.Int.toNatChecked (Rd.toNat : Int)) imm page) s =
    (BtiStep.bumps [site] (EodCases.eodW b (adrProg page Rd hi lo fp))).run s := by
  rw [bumps_run_cons, bumps_run_nil, dead_undef_bv_bind]
  refine hEod.eod_bind b _ _ (bumpState site s) hb nrw aa64 ?_
  rw [toNat_natCast]
  exact exec_adr page Rd hi lo fp (bumpState site s)

theorem step_adr {real : Type} [Sail.SailReal real]
    (lo : BitVec 2) (hi : BitVec 19) (Rd : BitVec 5) (fp : Footprint) (pc : Int) (s : State)
    (b : Bool) (ready : UserReady .adr_aarch64_instrs_integer_arithmetic_address_pc_rel s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (0#1 +++ lo +++ 16#5 +++ hi +++ Rd) &&& 0x9F000000#32 = 0x10000000#32) :
    (__DecodeA64 (real := real) pc (0#1 +++ lo +++ 16#5 +++ hi +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 34 [3940] (EodCases.eodW b (adrProg false Rd hi lo fp))).run s := by
  rw [decode_adr pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_adr 0#1 lo hi Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  unfold decode_adr_aarch64_instrs_integer_arithmetic_address_pc_rel
  simp only [BitVec.reduceBEq]
  exact adr_decode_body false 3940 Rd hi lo fp b
    { s with regs := Register.SEE.set 34 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_adrp {real : Type} [Sail.SailReal real]
    (lo : BitVec 2) (hi : BitVec 19) (Rd : BitVec 5) (fp : Footprint) (pc : Int) (s : State)
    (b : Bool) (ready : UserReady .adrp_aarch64_instrs_integer_arithmetic_address_pc_rel s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (1#1 +++ lo +++ 16#5 +++ hi +++ Rd) &&& 0x9F000000#32 = 0x90000000#32) :
    (__DecodeA64 (real := real) pc (1#1 +++ lo +++ 16#5 +++ hi +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 35 [3941] (EodCases.eodW b (adrProg true Rd hi lo fp))).run s := by
  rw [decode_adrp pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_adr 1#1 lo hi Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  unfold decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel
  simp only [BitVec.reduceBEq]
  exact adr_decode_body true 3941 Rd hi lo fp b
    { s with regs := Register.SEE.set 35 s.regs } hb ready.aarch64 ready.aa64el0

/-! ## 3. `MoveWide` (3 forms) -/

def moveWideProg (op : MoveWideOp) (sf : BitVec 1) (hw : BitVec 2) (imm : BitVec 16)
    (Rd : BitVec 5) (fp : Footprint) : Prog :=
  if (sf == 0#1 && hw.getLsbD 1) = true then .raise (fun _ => .Error_Undefined ())
  else .bump 4658 (.setRegs (fun _ => moveWideWrite op sf hw imm Rd) fp .done)

private theorem moveWide_decode_body (op : MoveWideOp) (site : Nat)
    (sf : BitVec 1) (hw : BitVec 2) (imm : BitVec 16) (Rd : BitVec 5) (fp : Footprint)
    (b : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = b)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    let datasize : Int := if (sf == 1#1) then 64 else 32
    (do
      let _ ← ((do undefined_MoveWideOp (← occLabel site) ()) : SailM MoveWideOp)
      if (((sf == 0#1) && ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access hw 1)])) == 1#1)) :
          Bool)
      then do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else do
        let pos : Int := (hw +++ 0#4).toNat
        __ArmCertEndOfDecode ()
        execute_aarch64_instrs_integer_ins_ext_insert_movewide
          (Sail.Int.toNatChecked (Rd.toNat : Int)) (Sail.Int.toNatChecked datasize) imm op
          (Sail.Int.toNatChecked pos)) s =
    (BtiStep.bumps [site] (EodCases.eodW b (moveWideProg op sf hw imm Rd fp))).run s := by
  dsimp only
  rw [bumps_run_cons, bumps_run_nil]
  simp only [undefined_MoveWideOp, dead_internal_pick_bind, Bind.bind, EStateM.bind, pure,
    EStateM.pure, bit_access_1]
  cases hbad : (sf == 0#1 && hw.getLsbD 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, moveWideProg, hbad]
    rcases bv1_cases sf with rfl | rfl
    · dsimp only [toNat_if0]
      refine hEod.eod_bind b _ _ (bumpState site s) hb nrw aa64 ?_
      rw [toNat_natCast, toNat_natCast]
      have h := exec_moveWide op 0#1 hw imm Rd fp (bumpState site s) hbad
      dsimp only [beq_if0] at h
      exact h
    · dsimp only [toNat_if1]
      refine hEod.eod_bind b _ _ (bumpState site s) hb nrw aa64 ?_
      rw [toNat_natCast, toNat_natCast]
      have h := exec_moveWide op 1#1 hw imm Rd fp (bumpState site s) hbad
      dsimp only [beq_if1] at h
      exact h
  · simp only [↓reduceIte, moveWideProg, hbad]
    exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) (.raise (fun _ => .Error_Undefined ()))
      (bumpState site s) hb nrw aa64 rfl

private theorem movWide_opc_k :
    (match (3#2 : BitVec 2) with
    | 0b00 => (pure MoveWideOp.MoveWideOp_N : SailM MoveWideOp)
    | 0b10 => pure MoveWideOp.MoveWideOp_Z
    | 0b11 => pure MoveWideOp.MoveWideOp_K
    | _ => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) =
    pure MoveWideOp.MoveWideOp_K := rfl

private theorem movWide_opc_n :
    (match (0#2 : BitVec 2) with
    | 0b00 => (pure MoveWideOp.MoveWideOp_N : SailM MoveWideOp)
    | 0b10 => pure MoveWideOp.MoveWideOp_Z
    | 0b11 => pure MoveWideOp.MoveWideOp_K
    | _ => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) =
    pure MoveWideOp.MoveWideOp_N := rfl

private theorem movWide_opc_z :
    (match (2#2 : BitVec 2) with
    | 0b00 => (pure MoveWideOp.MoveWideOp_N : SailM MoveWideOp)
    | 0b10 => pure MoveWideOp.MoveWideOp_Z
    | 0b11 => pure MoveWideOp.MoveWideOp_K
    | _ => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) =
    pure MoveWideOp.MoveWideOp_Z := rfl

theorem step_movk {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (hw : BitVec 2) (imm : BitVec 16) (Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .movk_aarch64_instrs_integer_ins_ext_insert_movewide s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 229#8 +++ hw +++ imm +++ Rd) &&& 0x7F800000#32 = 0x72800000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 229#8 +++ hw +++ imm +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 696 [4659]
      (EodCases.eodW b (moveWideProg .MoveWideOp_K sf hw imm Rd fp))).run s := by
  rw [decode_movk pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_moveWide 229#8 sf hw imm Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  unfold decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide
  rw [show (229#8).extractLsb' 6 2 = 3#2 from rfl]; simp only [movWide_opc_k, pure_bind]
  exact moveWide_decode_body .MoveWideOp_K 4659 sf hw imm Rd fp b
    { s with regs := Register.SEE.set 696 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_movn {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (hw : BitVec 2) (imm : BitVec 16) (Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .movn_aarch64_instrs_integer_ins_ext_insert_movewide s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 37#8 +++ hw +++ imm +++ Rd) &&& 0x7F800000#32 = 0x12800000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 37#8 +++ hw +++ imm +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 697 [4660]
      (EodCases.eodW b (moveWideProg .MoveWideOp_N sf hw imm Rd fp))).run s := by
  rw [decode_movn pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_moveWide 37#8 sf hw imm Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  unfold decode_movn_aarch64_instrs_integer_ins_ext_insert_movewide
  rw [show (37#8).extractLsb' 6 2 = 0#2 from rfl]; simp only [movWide_opc_n, pure_bind]
  exact moveWide_decode_body .MoveWideOp_N 4660 sf hw imm Rd fp b
    { s with regs := Register.SEE.set 697 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_movz {real : Type} [Sail.SailReal real]
    (sf : BitVec 1) (hw : BitVec 2) (imm : BitVec 16) (Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .movz_aarch64_instrs_integer_ins_ext_insert_movewide s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 165#8 +++ hw +++ imm +++ Rd) &&& 0x7F800000#32 = 0x52800000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 165#8 +++ hw +++ imm +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 698 [4661]
      (EodCases.eodW b (moveWideProg .MoveWideOp_Z sf hw imm Rd fp))).run s := by
  rw [decode_movz pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_moveWide 165#8 sf hw imm Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  unfold decode_movz_aarch64_instrs_integer_ins_ext_insert_movewide
  rw [show (165#8).extractLsb' 6 2 = 2#2 from rfl]; simp only [movWide_opc_z, pure_bind]
  exact moveWide_decode_body .MoveWideOp_Z 4661 sf hw imm Rd fp b
    { s with regs := Register.SEE.set 698 s.regs } hb ready.aarch64 ready.aa64el0

/-! ## 4. `Extract` (1 form) -/

def extrProg (sf N : BitVec 1) (lsb : BitVec 6) (Rd Rn Rm : BitVec 5) (fp : Footprint) : Prog :=
  if (N != sf || (sf == 0#1 && lsb.getLsbD 5)) = true then .raise (fun _ => .Error_Undefined ())
  else .setRegs (fun _ r => writeX64 Rd (extrResult sf lsb Rn Rm r) r) fp .done

theorem step_extr {real : Type} [Sail.SailReal real]
    (sf N : BitVec 1) (Rm : BitVec 5) (imms : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .extr_aarch64_instrs_integer_ins_ext_extract_immediate s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 39#8 +++ N +++ 0#1 +++ Rm +++ imms +++ Rn +++ Rd) &&& 0x7FA00000#32 =
      0x13800000#32) :
    (__DecodeA64 (real := real) pc
      (sf +++ 39#8 +++ N +++ 0#1 +++ Rm +++ imms +++ Rn +++ Rd) : SailM Unit) s =
    (BtiStep.decodePrefix 206 []
      (EodCases.eodW b (extrProg sf N imms Rd Rn Rm fp))).run s := by
  rw [decode_extr pc _ s hmask ready.seeLt, decodePrefix_run, bumps_run_nil]
  have hf := fld_extr sf N Rm imms Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
  unfold decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate
  simp only [bit_access_5_eq1]
  cases hne : (N != sf)
  · cases hbad : (sf == 0#1 && imms.getLsbD 5)
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, extrProg, hne, hbad]
      rcases bv1_cases sf with rfl | rfl
      · dsimp only [toNat_if0]
        refine hEod.eod_bind b _ _ { s with regs := Register.SEE.set 206 s.regs }
          hb ready.aarch64 ready.aa64el0 ?_
        rw [toNat_natCast, toNat_natCast, toNat_natCast, toNat_natCast]
        have h := exec_extr 0#1 imms Rd Rn Rm fp { s with regs := Register.SEE.set 206 s.regs } hbad
        dsimp only [beq_if0] at h
        exact h
      · dsimp only [toNat_if1]
        refine hEod.eod_bind b _ _ { s with regs := Register.SEE.set 206 s.regs }
          hb ready.aarch64 ready.aa64el0 ?_
        rw [toNat_natCast, toNat_natCast, toNat_natCast, toNat_natCast]
        have h := exec_extr 1#1 imms Rd Rn Rm fp { s with regs := Register.SEE.set 206 s.regs } hbad
        dsimp only [beq_if1] at h
        exact h
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, extrProg, hne, hbad]
      exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) (.raise (fun _ => .Error_Undefined
          ()))
        { s with regs := Register.SEE.set 206 s.regs } hb ready.aarch64 ready.aa64el0 rfl
  · simp only [Bool.true_or, ↓reduceIte, extrProg, hne]
    exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) (.raise (fun _ => .Error_Undefined ()))
      { s with regs := Register.SEE.set 206 s.regs } hb ready.aarch64 ready.aa64el0 rfl

/-! ## 5. `LogicalImm` (4 forms) -/

def logImmProg (op : LogicalOp) (setFlags : Bool) (sf N : BitVec 1) (immr imms : BitVec 6)
    (Rn Rd : BitVec 5) (fp : Footprint) : Prog :=
  if (sf == 0#1 && N != 0#1) = true then .raise (fun _ => .Error_Undefined ())
  else match BitMasks.masks N imms immr true (if sf = 1#1 then 64 else 32) with
    | none => .raise (fun _ => .Error_Undefined ())
    | some (wmask, _) =>
      .bump 3943 (.setRegs (fun _ => logResultRegs op setFlags Rd Rn wmask) fp .done)

def logImmRejects (sf N : BitVec 1) (immr imms : BitVec 6) : Bool :=
  !(sf == 0#1 && N != 0#1) &&
    (BitMasks.masks N imms immr true (if sf = 1#1 then 64 else 32)).isNone

private theorem logImm_decode_body (op : LogicalOp) (setFlags : Bool)
    (s0 s1 s2 : Nat) (sf N : BitVec 1) (immr imms : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (b : Bool) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (hb : featureAt s.regs .FEAT_BTI = b)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    let datasize : Int := if (sf == 1#1) then 64 else 32
    (do
      let _ ← ((do undefined_bool_at (← occLabel s0) ()) : SailM Bool)
      let _ ← ((do undefined_LogicalOp (← occLabel s1) ()) : SailM LogicalOp)
      let _ ← ((do
        ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel s2)
          (Sail.Int.toNatChecked datasize)))) : SailM (BitVec (Sail.Int.toNatChecked datasize)))
      if (((sf == 0#1) && (N != 0#1)) : Bool) then
        do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else do
        let (__tup_0, _) ← ((do
          ((fun p : BitVec (Sail.Int.toNatChecked datasize) × BitVec (Sail.Int.toNatChecked
              datasize) => (Sail.BitVec.castWidth p.1, Sail.BitVec.castWidth p.2))
            <$> DecodeBitMasks N imms immr true (Sail.Int.toNatChecked datasize))) : SailM (BitVec
                (Sail.Int.toNatChecked datasize) × BitVec (Sail.Int.toNatChecked datasize)))
        __ArmCertEndOfDecode ()
        execute_aarch64_instrs_integer_logical_immediate
          (Sail.Int.toNatChecked (Rd.toNat : Int)) (Sail.Int.toNatChecked datasize)
          (Sail.BitVec.castWidth __tup_0) (Sail.Int.toNatChecked (Rn.toNat : Int)) op setFlags) s =
    (BtiStep.bumps [s0, s1, s2]
      (if logImmRejects sf N immr imms = true then
        logImmProg op setFlags sf N immr imms Rn Rd fp
       else EodCases.eodW b (logImmProg op setFlags sf N immr imms Rn Rd fp))).run s := by
  rcases bv1_cases sf with rfl | rfl
  · dsimp only [toNat_if0]
    rw [bumps_run_cons, bumps_run_cons, bumps_run_cons, bumps_run_nil, dead_undef_bool_bind]
    simp only [undefined_LogicalOp, dead_internal_pick_bind, dead_undef_bv_map_bind]
    cases hww : (0#1 == 0#1 && N != 0#1)
    · have hfw : 32 = 64 ∨ (32 = 32 ∧ N = 0#1) := by revert N hww; decide
      have hdm := BitMasks.decodeMasks_run N imms immr true 32 hfw
        (bumpState s2 (bumpState s1 (bumpState s0 s)))
      simp only [hww, Bool.false_eq_true, ↓reduceIte, toNat_natCast,
        logImmRejects, logImmProg, eq_if0, Bool.not_false, Bool.true_and]
      cases hm : BitMasks.masks N imms immr true 32 with
      | none =>
        simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, hdm, hm,
          Option.isNone_none, ↓reduceIte, sailThrow, PreSail.sailThrow, throw,
          MonadExceptOf.throw, EStateM.throw, Prog.run]; rfl
      | some val =>
        rcases val with ⟨wmask, tmask⟩
        simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, hdm, hm,
          Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Sail.BitVec.castWidth_eq]
        change EStateM.bind (__ArmCertEndOfDecode ()) _ _ = _
        refine hEod.eod_bind b _ _ (bumpState s2 (bumpState s1 (bumpState s0 s))) hb nrw aa64 ?_
        have h := exec_logicalImm op setFlags 0#1 Rd Rn wmask fp
          (bumpState s2 (bumpState s1 (bumpState s0 s))) hel0
        dsimp only [eq_if0] at h
        exact h
    · simp only [hww, ↓reduceIte, logImmRejects, logImmProg, Bool.not_true, Bool.false_and,
        Bool.false_eq_true]
      exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) (.raise (fun _ => .Error_Undefined
          ()))
        (bumpState s2 (bumpState s1 (bumpState s0 s))) hb nrw aa64 rfl
  · dsimp only [toNat_if1]
    rw [bumps_run_cons, bumps_run_cons, bumps_run_cons, bumps_run_nil, dead_undef_bool_bind]
    simp only [undefined_LogicalOp, dead_internal_pick_bind, dead_undef_bv_map_bind]
    cases hww : (1#1 == 0#1 && N != 0#1)
    · have hfw : 64 = 64 ∨ (64 = 32 ∧ N = 0#1) := by revert N hww; decide
      have hdm := BitMasks.decodeMasks_run N imms immr true 64 hfw
        (bumpState s2 (bumpState s1 (bumpState s0 s)))
      simp only [hww, Bool.false_eq_true, ↓reduceIte, toNat_natCast,
        logImmRejects, logImmProg, eq_if1, Bool.not_false, Bool.true_and]
      cases hm : BitMasks.masks N imms immr true 64 with
      | none =>
        simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, hdm, hm,
          Option.isNone_none, ↓reduceIte, sailThrow, PreSail.sailThrow, throw,
          MonadExceptOf.throw, EStateM.throw, Prog.run]; rfl
      | some val =>
        rcases val with ⟨wmask, tmask⟩
        simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, hdm, hm,
          Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Sail.BitVec.castWidth_eq]
        change EStateM.bind (__ArmCertEndOfDecode ()) _ _ = _
        refine hEod.eod_bind b _ _ (bumpState s2 (bumpState s1 (bumpState s0 s))) hb nrw aa64 ?_
        have h := exec_logicalImm op setFlags 1#1 Rd Rn wmask fp
          (bumpState s2 (bumpState s1 (bumpState s0 s))) hel0
        dsimp only [eq_if1] at h
        exact h
    · simp only [hww, ↓reduceIte, logImmRejects, logImmProg, Bool.not_true, Bool.false_and,
        Bool.false_eq_true]
      exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) (.raise (fun _ => .Error_Undefined
          ()))
        (bumpState s2 (bumpState s1 (bumpState s0 s))) hb nrw aa64 rfl

theorem step_and_imm {real : Type} [Sail.SailReal real]
    (sf N : BitVec 1) (immr imms : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .and_log_imm_aarch64_instrs_integer_logical_immediate s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 36#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) &&& 0x7F800000#32 =
        0x12000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 36#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) : SailM
        Unit) s =
    (BtiStep.decodePrefix 40 [3944, 3945, 3946]
      (if logImmRejects sf N immr imms = true then
        logImmProg .LogicalOp_AND false sf N immr imms Rn Rd fp
       else EodCases.eodW b (logImmProg .LogicalOp_AND false sf N immr imms Rn Rd fp))).run s := by
  rw [decode_and_imm pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_maskImm 36#8 sf N immr imms Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_and_log_imm_aarch64_instrs_integer_logical_immediate
  rw [show (36#8).extractLsb' 6 2 = 0#2 from rfl]
  simp only [BitVec.reduceBEq, ↓reduceIte]
  exact logImm_decode_body .LogicalOp_AND false 3944 3945 3946 sf N immr imms Rn Rd fp b
    { s with regs := Register.SEE.set 40 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

theorem step_ands_imm {real : Type} [Sail.SailReal real]
    (sf N : BitVec 1) (immr imms : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .ands_log_imm_aarch64_instrs_integer_logical_immediate s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 228#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) &&& 0x7F800000#32 =
        0x72000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 228#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) : SailM
        Unit) s =
    (BtiStep.decodePrefix 41 [3947, 3948, 3949]
      (if logImmRejects sf N immr imms = true then
        logImmProg .LogicalOp_AND true sf N immr imms Rn Rd fp
       else EodCases.eodW b (logImmProg .LogicalOp_AND true sf N immr imms Rn Rd fp))).run s := by
  rw [decode_ands_imm pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_maskImm 228#8 sf N immr imms Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_ands_log_imm_aarch64_instrs_integer_logical_immediate
  rw [show (228#8).extractLsb' 6 2 = 3#2 from rfl]
  simp only [BitVec.reduceBEq, ↓reduceIte]
  exact logImm_decode_body .LogicalOp_AND true 3947 3948 3949 sf N immr imms Rn Rd fp b
    { s with regs := Register.SEE.set 41 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

theorem step_eor_imm {real : Type} [Sail.SailReal real]
    (sf N : BitVec 1) (immr imms : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .eor_log_imm_aarch64_instrs_integer_logical_immediate s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 164#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) &&& 0x7F800000#32 =
        0x52000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 164#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) : SailM
        Unit) s =
    (BtiStep.decodePrefix 42 [3950, 3951, 3952]
      (if logImmRejects sf N immr imms = true then
        logImmProg .LogicalOp_EOR false sf N immr imms Rn Rd fp
       else EodCases.eodW b (logImmProg .LogicalOp_EOR false sf N immr imms Rn Rd fp))).run s := by
  rw [decode_eor_imm pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_maskImm 164#8 sf N immr imms Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_eor_log_imm_aarch64_instrs_integer_logical_immediate
  rw [show (164#8).extractLsb' 6 2 = 2#2 from rfl]
  simp only [BitVec.reduceBEq, ↓reduceIte]
  exact logImm_decode_body .LogicalOp_EOR false 3950 3951 3952 sf N immr imms Rn Rd fp b
    { s with regs := Register.SEE.set 42 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

theorem step_orr_imm {real : Type} [Sail.SailReal real]
    (sf N : BitVec 1) (immr imms : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .orr_log_imm_aarch64_instrs_integer_logical_immediate s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 100#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) &&& 0x7F800000#32 =
        0x32000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 100#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) : SailM
        Unit) s =
    (BtiStep.decodePrefix 43 [3953, 3954, 3955]
      (if logImmRejects sf N immr imms = true then
        logImmProg .LogicalOp_ORR false sf N immr imms Rn Rd fp
       else EodCases.eodW b (logImmProg .LogicalOp_ORR false sf N immr imms Rn Rd fp))).run s := by
  rw [decode_orr_imm pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_maskImm 100#8 sf N immr imms Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_orr_log_imm_aarch64_instrs_integer_logical_immediate
  rw [show (100#8).extractLsb' 6 2 = 1#2 from rfl]
  simp only [BitVec.reduceBEq, ↓reduceIte]
  exact logImm_decode_body .LogicalOp_ORR false 3953 3954 3955 sf N immr imms Rn Rd fp b
    { s with regs := Register.SEE.set 43 s.regs } ready.el0 hb ready.aarch64 ready.aa64el0

/-! ## 6. `Bitfield` (3 forms) -/

def bfWrongFields (sf N : BitVec 1) (immr imms : BitVec 6) : Bool :=
  if sf = 1#1 then N != 1#1 else N != 0#1 || immr.getLsbD 5 || imms.getLsbD 5

def bfProg (extend inzero : Bool) (sf N : BitVec 1) (immr imms : BitVec 6)
    (Rn Rd : BitVec 5) (fp : Footprint) : Prog :=
  if bfWrongFields sf N immr imms = true then .raise (fun _ => .Error_Undefined ())
  else match BitMasks.masks N imms immr false (if sf = 1#1 then 64 else 32) with
    | none => .raise (fun _ => .Error_Undefined ())
    | some (wmask, tmask) =>
      .setRegs (fun _ => bfWriteResult extend inzero Rd Rn immr imms wmask tmask) fp .done

def bfRejects (sf N : BitVec 1) (immr imms : BitVec 6) : Bool :=
  !bfWrongFields sf N immr imms &&
    (BitMasks.masks N imms immr false (if sf = 1#1 then 64 else 32)).isNone

private theorem bf_decode_body (extend inzero : Bool)
    (s0 s1 s2 s3 : Nat) (sf N : BitVec 1) (immr imms : BitVec 6) (Rn Rd : BitVec 5)
    (fp : Footprint) (b : Bool) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    let datasize : Int := if (sf == 1#1) then 64 else 32
    (do
      let _ ← ((do undefined_bool_at (← occLabel s0) ()) : SailM Bool)
      let _ ← ((do undefined_bool_at (← occLabel s1) ()) : SailM Bool)
      let _ ← ((do
        ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel s2)
          (Sail.Int.toNatChecked datasize)))) : SailM (BitVec (Sail.Int.toNatChecked datasize)))
      let _ ← ((do
        ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel s3)
          (Sail.Int.toNatChecked datasize)))) : SailM (BitVec (Sail.Int.toNatChecked datasize)))
      let _ ← (pure (extend, inzero) : SailM (Bool × Bool))
      if (((sf == 1#1) && (N != 1#1)) : Bool) then
        do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else if (((sf == 0#1) &&
          (((N != 0#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access immr 5)])) != 0#1)) ||
            ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access imms 5)])) != 0#1))) : Bool) then
        do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else do
        let w__0 ← ((do
          ((fun p : BitVec (Sail.Int.toNatChecked datasize) × BitVec (Sail.Int.toNatChecked
              datasize) => (Sail.BitVec.castWidth p.1, Sail.BitVec.castWidth p.2))
            <$> DecodeBitMasks N imms immr false (Sail.Int.toNatChecked datasize))) : SailM
                (BitVec (Sail.Int.toNatChecked datasize) × BitVec (Sail.Int.toNatChecked datasize)))
        __ArmCertEndOfDecode ()
        execute_aarch64_instrs_integer_bitfield
          (Sail.Int.toNatChecked (Rd.toNat : Int)) (Sail.Int.toNatChecked datasize)
          extend inzero (Sail.Int.toNatChecked (Rn.toNat : Int))
          (Sail.Int.toNatChecked (immr.toNat : Int)) (Sail.Int.toNatChecked (imms.toNat : Int))
          (Sail.BitVec.castWidth w__0.2) (Sail.BitVec.castWidth w__0.1)) s =
    (BtiStep.bumps [s0, s1, s2, s3]
      (if bfRejects sf N immr imms = true then
        bfProg extend inzero sf N immr imms Rn Rd fp
       else EodCases.eodW b (bfProg extend inzero sf N immr imms Rn Rd fp))).run s := by
  rcases bv1_cases sf with rfl | rfl
  · dsimp only [toNat_if0]
    rw [bumps_run_cons, bumps_run_cons, bumps_run_cons, bumps_run_cons, bumps_run_nil,
      dead_undef_bool_bind, dead_undef_bool_bind, dead_undef_bv_map_bind, dead_undef_bv_map_bind]
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, bit_access_5_ne0]
    cases hbad : bfWrongFields 0#1 N immr imms
    · have hcond1 : ((0#1 == 1#1) && (N != 1#1)) = false := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      have hcond2 : ((0#1 == 0#1) && ((N != 0#1 || immr.getLsbD 5) || imms.getLsbD 5)) = false := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      have hfw : 32 = 64 ∨ (32 = 32 ∧ N = 0#1) := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      have himms : (if 0#1 = 1#1 then false else imms.getLsbD 5) = false := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      have hdm := BitMasks.decodeMasks_run N imms immr false 32 hfw
        (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s))))
      simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, toNat_natCast,
        bfRejects, bfProg, hbad, eq_if0, Bool.not_false, Bool.true_and]
      cases hm : BitMasks.masks N imms immr false 32 with
      | none =>
        simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, hdm, hm,
          Option.isNone_none, ↓reduceIte, sailThrow, PreSail.sailThrow, throw,
          MonadExceptOf.throw, EStateM.throw, Prog.run]; rfl
      | some val =>
        rcases val with ⟨wmask, tmask⟩
        simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, hdm, hm,
          Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Sail.BitVec.castWidth_eq]
        change EStateM.bind (__ArmCertEndOfDecode ()) _ _ = _
        refine hEod.eod_bind b _ _
          (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s)))) hb nrw aa64 ?_
        have h := exec_bitfield extend inzero 0#1 Rd Rn immr imms wmask tmask fp
          (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s)))) himms
        dsimp only [eq_if0] at h
        exact h
    · simp only [bfRejects, bfProg, hbad, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      have hdisj : ((0#1 == 1#1) && (N != 1#1)) = true ∨
          ((0#1 == 0#1) && ((N != 0#1 || immr.getLsbD 5) || imms.getLsbD 5)) = true := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      rcases hdisj with hc1 | hc2
      · simp only [hc1, ↓reduceIte]
        change EStateM.bind (__ArmCertEndOfDecode ()) _ _ = _
        exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) (.raise (fun _ => .Error_Undefined
            ()))
          (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s)))) hb nrw aa64 rfl
      · cases hc1 : ((0#1 == 1#1) && (N != 1#1)) <;>
          simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] <;>
          (change EStateM.bind (__ArmCertEndOfDecode ()) _ _ = _
           exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) (.raise (fun _ =>
               .Error_Undefined ()))
             (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s)))) hb nrw aa64 rfl)
  · dsimp only [toNat_if1]
    rw [bumps_run_cons, bumps_run_cons, bumps_run_cons, bumps_run_cons, bumps_run_nil,
      dead_undef_bool_bind, dead_undef_bool_bind, dead_undef_bv_map_bind, dead_undef_bv_map_bind]
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, bit_access_5_ne0]
    cases hbad : bfWrongFields 1#1 N immr imms
    · have hcond1 : ((1#1 == 1#1) && (N != 1#1)) = false := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      have hcond2 : ((1#1 == 0#1) && ((N != 0#1 || immr.getLsbD 5) || imms.getLsbD 5)) = false := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      have hfw : 64 = 64 ∨ (64 = 32 ∧ N = 0#1) := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      have himms : (if 1#1 = 1#1 then false else imms.getLsbD 5) = false := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      have hdm := BitMasks.decodeMasks_run N imms immr false 64 hfw
        (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s))))
      simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, toNat_natCast,
        bfRejects, bfProg, hbad, eq_if1, Bool.not_false, Bool.true_and]
      cases hm : BitMasks.masks N imms immr false 64 with
      | none =>
        simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, hdm, hm,
          Option.isNone_none, ↓reduceIte, sailThrow, PreSail.sailThrow, throw,
          MonadExceptOf.throw, EStateM.throw, Prog.run]; rfl
      | some val =>
        rcases val with ⟨wmask, tmask⟩
        simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, hdm, hm,
          Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Sail.BitVec.castWidth_eq]
        change EStateM.bind (__ArmCertEndOfDecode ()) _ _ = _
        refine hEod.eod_bind b _ _
          (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s)))) hb nrw aa64 ?_
        have h := exec_bitfield extend inzero 1#1 Rd Rn immr imms wmask tmask fp
          (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s)))) himms
        dsimp only [eq_if1] at h
        exact h
    · simp only [bfRejects, bfProg, hbad, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      have hdisj : ((1#1 == 1#1) && (N != 1#1)) = true ∨
          ((1#1 == 0#1) && ((N != 0#1 || immr.getLsbD 5) || imms.getLsbD 5)) = true := by
        unfold bfWrongFields at hbad; generalize immr.getLsbD 5 = br at *; generalize imms.getLsbD
            5 = bs at *; revert N br bs hbad; decide
      rcases hdisj with hc1 | hc2
      · simp only [hc1, ↓reduceIte]
        change EStateM.bind (__ArmCertEndOfDecode ()) _ _ = _
        exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) (.raise (fun _ => .Error_Undefined
            ()))
          (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s)))) hb nrw aa64 rfl
      · cases hc1 : ((1#1 == 1#1) && (N != 1#1)) <;>
          simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] <;>
          (change EStateM.bind (__ArmCertEndOfDecode ()) _ _ = _
           exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) (.raise (fun _ =>
               .Error_Undefined ()))
             (bumpState s3 (bumpState s2 (bumpState s1 (bumpState s0 s)))) hb nrw aa64 rfl)

theorem step_bfm {real : Type} [Sail.SailReal real]
    (sf N : BitVec 1) (immr imms : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .bfm_aarch64_instrs_integer_bitfield s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 102#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) &&& 0x7F800000#32 =
        0x33000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 102#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) : SailM
        Unit) s =
    (BtiStep.decodePrefix 76 [3977, 3978, 3979, 3980]
      (if bfRejects sf N immr imms = true then
        bfProg false false sf N immr imms Rn Rd fp
       else EodCases.eodW b (bfProg false false sf N immr imms Rn Rd fp))).run s := by
  rw [decode_bfm pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_maskImm 102#8 sf N immr imms Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_bfm_aarch64_instrs_integer_bitfield
  rw [show (102#8).extractLsb' 6 2 = 1#2 from rfl]
  simp only [BitVec.reduceBEq, ↓reduceIte]
  exact bf_decode_body false false 3977 3978 3979 3980 sf N immr imms Rn Rd fp b
    { s with regs := Register.SEE.set 76 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_sbfm {real : Type} [Sail.SailReal real]
    (sf N : BitVec 1) (immr imms : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .sbfm_aarch64_instrs_integer_bitfield s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 38#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) &&& 0x7F800000#32 =
        0x13000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 38#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) : SailM
        Unit) s =
    (BtiStep.decodePrefix 77 [3981, 3982, 3983, 3984]
      (if bfRejects sf N immr imms = true then
        bfProg true true sf N immr imms Rn Rd fp
       else EodCases.eodW b (bfProg true true sf N immr imms Rn Rd fp))).run s := by
  rw [decode_sbfm pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_maskImm 38#8 sf N immr imms Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_sbfm_aarch64_instrs_integer_bitfield
  rw [show (38#8).extractLsb' 6 2 = 0#2 from rfl]
  simp only [BitVec.reduceBEq, ↓reduceIte]
  exact bf_decode_body true true 3981 3982 3983 3984 sf N immr imms Rn Rd fp b
    { s with regs := Register.SEE.set 77 s.regs } hb ready.aarch64 ready.aa64el0

theorem step_ubfm {real : Type} [Sail.SailReal real]
    (sf N : BitVec 1) (immr imms : BitVec 6) (Rn Rd : BitVec 5) (fp : Footprint)
    (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .ubfm_aarch64_instrs_integer_bitfield s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (sf +++ 166#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) &&& 0x7F800000#32 =
        0x53000000#32) :
    (__DecodeA64 (real := real) pc (sf +++ 166#8 +++ N +++ immr +++ imms +++ Rn +++ Rd) : SailM
        Unit) s =
    (BtiStep.decodePrefix 78 [3985, 3986, 3987, 3988]
      (if bfRejects sf N immr imms = true then
        bfProg false true sf N immr imms Rn Rd fp
       else EodCases.eodW b (bfProg false true sf N immr imms Rn Rd fp))).run s := by
  rw [decode_ubfm pc _ s hmask ready.seeLt, decodePrefix_run]
  have hf := fld_maskImm 166#8 sf N immr imms Rn Rd
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
  unfold decode_ubfm_aarch64_instrs_integer_bitfield
  rw [show (166#8).extractLsb' 6 2 = 2#2 from rfl]
  simp only [BitVec.reduceBEq, ↓reduceIte]
  exact bf_decode_body false true 3985 3986 3987 3988 sf N immr imms Rn Rd fp b
    { s with regs := Register.SEE.set 78 s.regs } hb ready.aarch64 ready.aa64el0

end IsaWitness.ModelIface.Decode.FormsStep.DataProcImm

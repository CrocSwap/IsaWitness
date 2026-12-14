/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.IntKit

/-!
# `FormsStep.DataProcImm`: generic family execution & decode theorems for `DataProcImm` (D934 /
    D937)

One generic execution theorem per family (zero per-form hand proofs):
1. `AddSubImm` (4 forms: `Add`, `Adds`, `Sub`, `Subs`)
2. `AddressRelative` (2 forms: `Adr`, `Adrp`)
3. `MoveWide` (3 forms: `Movk`, `Movn`, `Movz`)
4. `Extract` (1 form: `Extr`)
5. `LogicalImm` (4 forms: `And`, `Ands`, `Eor`, `Orr`)
6. `Bitfield` (3 forms: `Bfm`, `Sbfm`, `Ubfm`)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.Groups.DataProcImm
open IsaWitness.ModelIface.Decode.FormsStep.IntKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.DataProcImm

private theorem bv1_zero_ne_one : (0#1 = 1#1) = False := by decide
private theorem nat_32_ne_64 : (32 = 64) = False := by decide
private theorem beq_if_zero : (if (0#1 == 1#1) = true then 64 else 32) = 32 := rfl
private theorem beq_if_one : (if (1#1 == 1#1) = true then 64 else 32) = 64 := rfl
private theorem beq_if_zero_int : (if (0#1 == 1#1) = true then (64 : Int) else 32) = (32 : Int) :=
    rfl
private theorem beq_if_one_int : (if (1#1 == 1#1) = true then (64 : Int) else 32) = (64 : Int) :=
    rfl
private theorem eq_if_zero : (if 0#1 = 1#1 then 64 else 32) = 32 := rfl
private theorem eq_if_one : (if 1#1 = 1#1 then 64 else 32) = 64 := rfl
private theorem coe32 : ((32 : Nat) : Int) = 32 := rfl
private theorem coe64 : ((64 : Nat) : Int) = 64 := rfl
private theorem extractLsb31_eq_setWidth (v : BitVec 64) :
    Sail.BitVec.extractLsb v 31 0 = BitVec.setWidth 32 v := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', Nat.shiftRight_zero];
      rfl

private theorem toNat31 : Sail.Int.toNatChecked ((32 : Int) - 1) = 31 := rfl
private theorem toNat63 : Sail.Int.toNatChecked ((64 : Int) - 1) = 63 := rfl
private theorem toNat_pos (hw : BitVec 2) :
    Sail.Int.toNatChecked ((hw +++ 0#4).toNat + 15 : Int) = (hw +++ 0#4).toNat + 15 := by
  revert hw; decide
private theorem moveWide_beq :
    ((MoveWideOp.MoveWideOp_N == MoveWideOp.MoveWideOp_K) = false) ∧
    ((MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_K) = false) ∧
    ((MoveWideOp.MoveWideOp_K == MoveWideOp.MoveWideOp_K) = true) ∧
    ((MoveWideOp.MoveWideOp_N == MoveWideOp.MoveWideOp_N) = true) ∧
    ((MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_N) = false) ∧
    ((MoveWideOp.MoveWideOp_K == MoveWideOp.MoveWideOp_N) = false) := by decide

private theorem extr_slice_eq (n : Nat) (hn : 0 < n) (v : BitVec (n + n)) (lsb : BitVec 6) :
    Sail.BitVec.castWidth (m := n)
      (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked ((lsb.toNat : Int) + (n : Int) - 1))
        lsb.toNat) =
    BitVec.extractLsb' lsb.toNat n v := by
  have hnonneg : (0 : Int) ≤ (lsb.toNat : Int) + (n : Int) - 1 := by omega
  have hlen : Sail.Int.toNatChecked ((lsb.toNat : Int) + (n : Int) - 1) - lsb.toNat + 1 = n := by
    simp only [Sail.Int.toNatChecked, hnonneg, ↓reduceIte]; omega
  unfold Sail.BitVec.castWidth Sail.BitVec.extractLsb BitVec.extractLsb
  generalize Sail.Int.toNatChecked ((lsb.toNat : Int) + (n : Int) - 1) - lsb.toNat + 1 = m at hlen ⊢
  subst hlen
  simp only [↓reduceDIte]

private theorem extr_slice_eq32 (v : BitVec 64) (lsb : BitVec 6) :
    Sail.BitVec.castWidth (m := 32)
      (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked ((lsb.toNat : Int) + 32 - 1)) lsb.toNat) =
    BitVec.extractLsb' lsb.toNat 32 v := extr_slice_eq 32 (by omega) v lsb

private theorem extr_slice_eq64 (v : BitVec 128) (lsb : BitVec 6) :
    Sail.BitVec.castWidth (m := 64)
      (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked ((lsb.toNat : Int) + 64 - 1)) lsb.toNat) =
    BitVec.extractLsb' lsb.toNat 64 v := extr_slice_eq 64 (by omega) v lsb

private theorem moveWide_pos_bound (sf : BitVec 1) (hw : BitVec 2)
    (hgood : (sf == 0#1 && hw.getLsbD 1) = false) :
    ((((hw +++ 0#4).toNat : Int) + 15) <b (if sf == 1#1 then (64 : Int) else 32)) = true := by
  revert sf hw hgood; decide

private theorem extr_lsb_bound (sf : BitVec 1) (lsb : BitVec 6)
    (hgood : (sf == 0#1 && lsb.getLsbD 5) = false) :
    ((((lsb.toNat : Int) + (if sf == 1#1 then (64 : Int) else 32) - 1) <b
      (2 * (if sf == 1#1 then (64 : Int) else 32)))) = true := by
  revert sf lsb hgood; decide

private theorem bf_imms_bound (sf : BitVec 1) (imms : BitVec 6)
    (hgood : (if sf = 1#1 then false else imms.getLsbD 5) = false) :
    ((0 ≤b imms.toNat) && (imms.toNat <b (if sf = 1#1 then 64 else 32))) = true := by
  revert sf imms hgood; decide

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
variable [hSpSet : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]

/-! ## 1. `AddSubImm` (4 forms: `Add`, `Adds`, `Sub`, `Subs`) -/

def addSubImmResult (op : Bool) (sf : BitVec 1) (Rn : BitVec 5)
    (imm12 : BitVec 12) (sh : BitVec 1) (r : Regs) : BitVec 64 × BitVec 4 :=
  let op64 : BitVec 64 := if Rn.toNat = 31 then r.SP_EL0 else r.gpr[Rn.toNat]?.getD 0
  let cin : BitVec 1 := if op then 1#1 else 0#1
  if sf = 1#1 then
    let imm := if sh = 0#1 then Sail.BitVec.zeroExtend imm12 64
               else Sail.BitVec.zeroExtend (imm12 +++ 0#12) 64
    let opnd2 := if op then ~~~imm else imm
    let rr := AddWithCarry op64 opnd2 cin
    (rr.1, rr.2)
  else
    let op32 : BitVec 32 := BitVec.setWidth 32 op64
    let imm := if sh = 0#1 then Sail.BitVec.zeroExtend imm12 32
               else Sail.BitVec.zeroExtend (imm12 +++ 0#12) 32
    let opnd2 := if op then ~~~imm else imm
    let rr := AddWithCarry op32 opnd2 cin
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

def addSubImmWrite (S op : Bool) (sf : BitVec 1) (Rd Rn : BitVec 5)
    (imm12 : BitVec 12) (sh : BitVec 1) (r : Regs) : Regs :=
  let res := addSubImmResult op sf Rn imm12 sh r
  writeDst S Rd res.1 (if S = true then setNZCV res.2 r else r)

/-- Generic execution theorem for all 4 `AddSubImm` forms (`Add`, `Adds`, `Sub`, `Subs`). -/
theorem exec_addSubImm (S op : Bool) (sf : BitVec 1) (Rd Rn : BitVec 5)
    (imm12 : BitVec 12) (sh : BitVec 1) (fp : Footprint) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) :
    let datasize : Nat := if (sf == 1#1) then 64 else 32
    let imm : BitVec datasize :=
      match sh with
      | 0 => Sail.BitVec.castWidth (Sail.BitVec.zeroExtend imm12 datasize)
      | _ => Sail.BitVec.castWidth (Sail.BitVec.zeroExtend (imm12 +++ (Zeros (n := 12))) datasize)
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate
      Rd.toNat datasize imm Rn.toNat S op s =
    (Prog.bump 3921 (Prog.bump 3922 (Prog.bump 3923
      (Prog.setRegs (fun _ => addSubImmWrite S op sf Rd Rn imm12 sh) fp .done)))).run s := by
  rcases bv1_cases sf with rfl | rfl <;> rcases bv1_cases sh with rfl | rfl <;>
    cases S <;> cases op <;> (
    dsimp only [beq_if_zero, beq_if_one]
    unfold execute_aarch64_instrs_integer_arithmetic_add_sub_immediate
    simp only [dead_undef_bv_map_bind, dead_undef_bv_bind, prog_bump_run, prog_setRegs_done_run,
      coe32, coe64, toNat31, toNat63]
    change EStateM.bind _ _ (bumpState 3921 s) = _
    rw [EStateM.bind]
    simp only [Bind.bind, Functor.map, pure,
      readXOrSP64_bind_spec Rn (bumpState 3921 s) hel0,
      readXOrSP32_bind_spec Rn (bumpState 3921 s) hel0]
    simp only [dead_undef_bv_ebind]
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure,
      readReg_pstate, writeReg_pstate, setNZCV,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      x_write64_writeX64, x_write32_writeX64,
      writeXOrSP64_spec _ Rd _ (bumpState 3923 (bumpState 3922 (bumpState 3921 s))) hel0,
      writeXOrSP32_spec _ Rd _ (bumpState 3923 (bumpState 3922 (bumpState 3921 s))) hel0,
      bv1_zero_ne_one, addSubImmWrite, addSubImmResult, extractLsb31_eq_setWidth, writeDst,
          and_false,
      Complement.complement, Zeros, Sail.BitVec.castWidth, ↓reduceDIte]
    try rfl)

/-! ## 2. `AddressRelative` (2 forms: `Adr`, `Adrp`) -/

def adrValue (page : Bool) (hi : BitVec 19) (lo : BitVec 2) (r : Regs) : BitVec 64 :=
  let base := if page then Sail.BitVec.updateSubrange r._PC 11 0 0#12 else r._PC
  let disp := if page = true then sign_extend (hi +++ lo +++ 0#12) 64
              else sign_extend (hi +++ lo) 64
  base + disp

/-- Generic execution theorem for both `AddressRelative` forms (`Adr`, `Adrp`). -/
theorem exec_adr (page : Bool) (Rd : BitVec 5) (hi : BitVec 19) (lo : BitVec 2)
    (fp : Footprint) (s : State) :
    let disp : BitVec 64 :=
      if page then sign_extend ((hi +++ lo) +++ (Zeros (n := 12))) 64
      else sign_extend (hi +++ lo) 64
    execute_aarch64_instrs_integer_arithmetic_address_pc_rel Rd.toNat disp page s =
    (Prog.setRegs (fun _ r => writeX64 Rd (adrValue page hi lo r) r) fp .done).run s := by
  intro disp
  unfold execute_aarch64_instrs_integer_arithmetic_address_pc_rel PC_read
  cases page <;> (
    simp only [Bind.bind, EStateM.bind, readReg_pc, x_write64_writeX64,
      prog_setRegs_done_run, adrValue, disp, Zeros, Bool.false_eq_true, ↓reduceIte]
    try rfl)

/-! ## 3. `MoveWide` (3 forms: `Movk`, `Movn`, `Movz`) -/

def moveResult {n : Nat} (op : MoveWideOp) (hw : BitVec 2) (imm : BitVec 16)
    (old : BitVec n) : BitVec n :=
  let pos := (hw +++ 0#4).toNat
  let dest := if op == .MoveWideOp_K then old else 0
  let moved := Sail.BitVec.updateSubrange dest (pos + 15) pos (Sail.BitVec.castWidth imm)
  if op == .MoveWideOp_N then ~~~moved else moved

def moveWideWrite (op : MoveWideOp) (sf : BitVec 1) (hw : BitVec 2) (imm : BitVec 16)
    (Rd : BitVec 5) (r : Regs) : Regs :=
  let res :=
    if sf = 1#1 then moveResult op hw imm (rd64 Rd r)
    else Sail.BitVec.zeroExtend (moveResult op hw imm (rd32 Rd r)) 64
  writeX64 Rd res r

/-- Generic execution theorem for all 3 `MoveWide` forms (`Movk`, `Movn`, `Movz`). -/
theorem exec_moveWide (op : MoveWideOp) (sf : BitVec 1) (hw : BitVec 2) (imm : BitVec 16)
    (Rd : BitVec 5) (fp : Footprint) (s : State)
    (hgood : (sf == 0#1 && hw.getLsbD 1) = false) :
    let datasize : Nat := if (sf == 1#1) then 64 else 32
    execute_aarch64_instrs_integer_ins_ext_insert_movewide
      Rd.toNat datasize imm op (hw +++ 0#4).toNat s =
    (Prog.bump 4658
      (Prog.setRegs (fun _ => moveWideWrite op sf hw imm Rd) fp .done)).run s := by
  have hpos := moveWide_pos_bound sf hw hgood
  rcases bv1_cases sf with rfl | rfl <;> cases op <;> (
    dsimp only [beq_if_zero, beq_if_one, beq_if_zero_int, beq_if_one_int] at hpos ⊢
    unfold execute_aarch64_instrs_integer_ins_ext_insert_movewide
    simp only [dead_undef_bv_map_bind, prog_bump_run, prog_setRegs_done_run,
      moveWide_beq.1, moveWide_beq.2.1, moveWide_beq.2.2.1,
      moveWide_beq.2.2.2.1, moveWide_beq.2.2.2.2.1, moveWide_beq.2.2.2.2.2,
      Bool.false_eq_true, ↓reduceIte]
    simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
      coe32, coe64, ArmFull.assert, PreSail.assert, hpos, ↓reduceIte, toNat_pos,
      x_read64_rd64, x_read32_rd32, x_write64_writeX64, x_write32_writeX64,
      bv1_zero_ne_one, Bool.false_eq_true, ↓reduceIte,
      moveWideWrite, moveResult,
      moveWide_beq.1, moveWide_beq.2.1, moveWide_beq.2.2.1,
      moveWide_beq.2.2.2.1, moveWide_beq.2.2.2.2.1, moveWide_beq.2.2.2.2.2,
      Complement.complement, Zeros, Sail.BitVec.castWidth, ↓reduceDIte]
    try rfl)

/-! ## 4. `Extract` (1 form: `Extr`) -/

def extrResult (sf : BitVec 1) (lsb : BitVec 6) (Rn Rm : BitVec 5) (r : Regs) : BitVec 64 :=
  if (sf == 1#1) = true then
    BitVec.extractLsb' lsb.toNat 64 (rd64 Rn r +++ rd64 Rm r)
  else
    BitVec.setWidth 64 (BitVec.extractLsb' lsb.toNat 32 (rd32 Rn r +++ rd32 Rm r))

/-- Generic execution theorem for `Extract` (`Extr`). -/
theorem exec_extr (sf : BitVec 1) (lsb : BitVec 6) (Rd Rn Rm : BitVec 5)
    (fp : Footprint) (s : State)
    (hgood : (sf == 0#1 && lsb.getLsbD 5) = false) :
    let datasize : Nat := if (sf == 1#1) then 64 else 32
    execute_aarch64_instrs_integer_ins_ext_extract_immediate
      Rd.toNat datasize lsb.toNat Rm.toNat Rn.toNat s =
    (Prog.setRegs (fun _ r => writeX64 Rd (extrResult sf lsb Rn Rm r) r) fp .done).run s := by
  have hlsb := extr_lsb_bound sf lsb hgood
  rcases bv1_cases sf with rfl | rfl <;> (
    dsimp only [beq_if_zero, beq_if_one, beq_if_zero_int, beq_if_one_int] at hlsb ⊢
    unfold execute_aarch64_instrs_integer_ins_ext_extract_immediate
    simp only [prog_setRegs_done_run,
      Bind.bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
      coe32, coe64, ArmFull.assert, PreSail.assert, hlsb, ↓reduceIte,
      x_read64_rd64, x_read32_rd32, x_write64_writeX64, x_write32_writeX64,
      extrResult, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      Sail.BitVec.zeroExtend]
    simp only [Sail.BitVec.castWidth_eq, extr_slice_eq32, extr_slice_eq64]
    try rfl)

/-! ## 5. `LogicalImm` (4 forms: `And`, `Ands`, `Eor`, `Orr`) -/

def logApplyOp {n : Nat} (op : LogicalOp) (l r : BitVec n) : BitVec n :=
  match op with
  | .LogicalOp_AND => l &&& r
  | .LogicalOp_ORR => l ||| r
  | .LogicalOp_EOR => l ^^^ r

def logFlags {n : Nat} (v : BitVec n) : BitVec 4 :=
  BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access v (Sail.Int.toNatChecked ((n : Int) -
      1))])
    +++ IsZeroBit v +++ 0#2

def logOperand (n : Nat) (src : BitVec 5) (r : Regs) : BitVec n :=
  if n = 64 then Sail.BitVec.castWidth (rd64 src r)
  else Sail.BitVec.castWidth (rd32 src r)

def logResultRegs {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5)
    (mask : BitVec n) (r : Regs) : Regs :=
  let res := logApplyOp op (logOperand n src r) mask
  writeDst setFlags dst (Sail.BitVec.zeroExtend res 64)
    (if setFlags then setNZCV (logFlags res) r else r)

/-- Generic execution theorem for all 4 `LogicalImm` forms (`And`, `Ands`, `Eor`, `Orr`). -/
theorem exec_logicalImm (op : LogicalOp) (setFlags : Bool) (sf : BitVec 1)
    (Rd Rn : BitVec 5) (imm : BitVec (if sf = 1#1 then 64 else 32))
    (fp : Footprint) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2) :
    execute_aarch64_instrs_integer_logical_immediate
      Rd.toNat (if sf = 1#1 then 64 else 32) imm Rn.toNat op setFlags s =
    (Prog.bump 3943
      (Prog.setRegs (fun _ => logResultRegs op setFlags Rd Rn imm) fp .done)).run s := by
  revert imm
  rcases bv1_cases sf with rfl | rfl <;> (
    dsimp only [eq_if_zero, eq_if_one]
    intro imm
    cases setFlags <;> cases op <;> (
      unfold execute_aarch64_instrs_integer_logical_immediate
      simp only [dead_undef_bv_map_bind, prog_bump_run, prog_setRegs_done_run]
      simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
        x_read64_rd64, x_read32_rd32,
        readReg_pstate, writeReg_pstate, setNZCV,
        Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        x_write64_writeX64, x_write32_writeX64,
        writeXOrSP64_spec _ Rd _ (bumpState 3943 s) hel0,
        writeXOrSP32_spec _ Rd _ (bumpState 3943 s) hel0,
        nat_32_ne_64, logResultRegs, logApplyOp, logFlags, logOperand, writeDst, and_false,
        Sail.BitVec.castWidth, ↓reduceDIte]
      try rfl))

/-! ## 6. `Bitfield` (3 forms: `Bfm`, `Sbfm`, `Ubfm`) -/

def bfResult {n : Nat} (extend inzero : Bool) (dst src : BitVec n)
    (rot signIdx : Nat) (wmask tmask : BitVec n) : BitVec n :=
  let d := if inzero then 0 else dst
  let bot := (d &&& ~~~wmask) ||| (ROR src rot &&& wmask)
  let top := if extend then
    Sail.BitVec.castWidth
      (Sail.BitVec.replicateBits
        (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access src signIdx])) n)
    else d
  (top &&& ~~~tmask) ||| (bot &&& tmask)

def bfWriteResult {n : Nat} (extend inzero : Bool) (Rd Rn : BitVec 5)
    (immr imms : BitVec 6) (wmask tmask : BitVec n) (r : Regs) : Regs :=
  writeX64 Rd
    (Sail.BitVec.zeroExtend
      (bfResult extend inzero (logOperand n Rd r) (logOperand n Rn r)
        immr.toNat imms.toNat wmask tmask)
      64)
    r

/-- Generic execution theorem for all 3 `Bitfield` forms (`Bfm`, `Sbfm`, `Ubfm`). -/
theorem exec_bitfield (extend inzero : Bool) (sf : BitVec 1)
    (Rd Rn : BitVec 5) (immr imms : BitVec 6)
    (wmask tmask : BitVec (if sf = 1#1 then 64 else 32))
    (fp : Footprint) (s : State)
    (hgood : (if sf = 1#1 then false else imms.getLsbD 5) = false) :
    execute_aarch64_instrs_integer_bitfield
      Rd.toNat (if sf = 1#1 then 64 else 32) extend inzero Rn.toNat immr.toNat imms.toNat
      tmask wmask s =
    (Prog.setRegs (fun _ => bfWriteResult extend inzero Rd Rn immr imms wmask tmask)
      fp .done).run s := by
  have himms := bf_imms_bound sf imms hgood
  revert wmask tmask
  rcases bv1_cases sf with rfl | rfl <;> (
    dsimp only [eq_if_zero, eq_if_one] at himms ⊢
    intro wmask tmask
    cases extend <;> cases inzero <;> (
      unfold execute_aarch64_instrs_integer_bitfield
      simp only [prog_setRegs_done_run,
        Bind.bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
        ArmFull.assert, PreSail.assert, himms, ↓reduceIte,
        x_read64_rd64, x_read32_rd32, x_write64_writeX64, x_write32_writeX64,
        bfWriteResult, bfResult, logOperand, nat_32_ne_64, Bool.false_eq_true, ↓reduceIte,
        Complement.complement, Zeros, Sail.BitVec.castWidth, ↓reduceDIte]
      try rfl))

end IsaWitness.ModelIface.Decode.FormsStep.DataProcImm

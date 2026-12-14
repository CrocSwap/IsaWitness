/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.IntKit

/-!
# `FormsStep.DataProcRegA`: generic family execution theorems for `DataProcReg` Batch A (20 forms)

One generic execution theorem per family (zero per-form hand proofs):
1. `AddSubShift` (4 forms: `Add`, `Adds`, `Sub`, `Subs`)
2. `AddSubExtend` (4 forms: `Add`, `Adds`, `Sub`, `Subs`)
3. `AddSubCarry` (4 forms: `Adc`, `Adcs`, `Sbc`, `Sbcs`)
4. `LogicalShift` (8 forms: `And`, `Ands`, `Bic`, `Bics`, `Eor`, `Eon`, `Orr`, `Orn`)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep.IntKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.DataProcRegA

private theorem bv1_zero_ne_one : (0#1 = 1#1) = False := by decide
private theorem beq_if_zero : (if (0#1 == 1#1) = true then 64 else 32) = 32 := rfl
private theorem beq_if_one : (if (1#1 == 1#1) = true then 64 else 32) = 64 := rfl
private theorem coe8 : ((8 : Nat) : Int) = 8 := rfl
private theorem coe16 : ((16 : Nat) : Int) = 16 := rfl
private theorem coe32 : ((32 : Nat) : Int) = 32 := rfl
private theorem coe64 : ((64 : Nat) : Int) = 64 := rfl
private theorem toNat31 : Sail.Int.toNatChecked ((32 : Int) - 1) = 31 := rfl
private theorem toNat63 : Sail.Int.toNatChecked ((64 : Int) - 1) = 63 := rfl
private theorem toNat_natCast (n : Nat) : Sail.Int.toNatChecked (n : Int) = n := by
  simp only [Sail.Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
private theorem extractLsb31_eq_setWidth (v : BitVec 64) :
    Sail.BitVec.extractLsb v 31 0 = BitVec.setWidth 32 v := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', Nat.shiftRight_zero]
  rfl

private theorem dead_undef_bv_map_ebind {α β : Type} (site w : Nat) (f : BitVec w → α)
    (m : SailM β) (s : State) :
    EStateM.bind (EStateM.bind (occLabel site) (fun l => EStateM.map f (undefined_bitvector_at l
        w)))
      (fun _ => m) s = m (bumpState site s) := rfl

private theorem dead_undef_int_bind {β : Type} (site : Nat) (m : SailM β) (s : State) :
    ((do let l ← occLabel site; undefined_int_at l ()) >>= fun _ => m) s =
    m (bumpState site s) := by
  simp only [Bind.bind, EStateM.bind, occLabel, undefined_int_at, PreSail.undefined_int_at,
    bumpState]
  rfl

/-! ## Shared `ShiftReg` and `ExtendReg` specs -/

def shiftVal {w : Nat} (st : ShiftType) (v : BitVec w) (amt : Nat) : BitVec w :=
  match st with
  | .ShiftType_LSL => v <<< (amt : Int)
  | .ShiftType_LSR => HShiftRight.hShiftRight (β := Int) v (amt : Int)
  | .ShiftType_ASR => v.sshiftRight amt
  | .ShiftType_ROR => ROR v amt

theorem shiftReg64_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (m : BitVec 5) (st : ShiftType) (amt : Nat) (s : State) :
    ShiftReg (m.toNat : Int) st (amt : Int) 64 s =
    .ok (shiftVal st (rd64 m s.regs) amt) s := by
  unfold ShiftReg
  cases st <;>
    simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
      x_read64_rd64, Sail.BitVec.castWidth_eq, toNat_natCast, shiftVal,
      ArmFull.assert, PreSail.assert,
      show (((64 : Nat) >b 0) && ((amt : Int) ≥b 0)) = true by simp [Int.natCast_nonneg],
          ↓reduceIte]

theorem shiftReg32_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (m : BitVec 5) (st : ShiftType) (amt : Nat) (s : State) :
    ShiftReg (m.toNat : Int) st (amt : Int) 32 s =
    .ok (shiftVal st (rd32 m s.regs) amt) s := by
  unfold ShiftReg
  cases st <;>
    simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
      x_read32_rd32, Sail.BitVec.castWidth_eq, toNat_natCast, shiftVal,
      ArmFull.assert, PreSail.assert,
      show (((32 : Nat) >b 0) && ((amt : Int) ≥b 0)) = true by simp [Int.natCast_nonneg],
          ↓reduceIte]

def extUnsigned : ExtendType → Bool
  | .ExtendType_UXTB | .ExtendType_UXTH | .ExtendType_UXTW | .ExtendType_UXTX => true
  | .ExtendType_SXTB | .ExtendType_SXTH | .ExtendType_SXTW | .ExtendType_SXTX => false

def extWidth : ExtendType → Nat
  | .ExtendType_UXTB | .ExtendType_SXTB => 8
  | .ExtendType_UXTH | .ExtendType_SXTH => 16
  | .ExtendType_UXTW | .ExtendType_SXTW => 32
  | .ExtendType_UXTX | .ExtendType_SXTX => 64

def extHiIndex (w : Nat) (ext : ExtendType) (amt : Nat) : Int :=
  min (extWidth ext : Int) ((w : Int) - (amt : Int)) - 1

def extSeed {w : Nat} (ext : ExtendType) (amt : Nat) (v : BitVec w) :
    BitVec ((Sail.Int.toNatChecked (extHiIndex w ext amt) - 0 + 1) +
      Sail.Int.toNatChecked (amt : Int)) :=
  Sail.BitVec.extractLsb v (Sail.Int.toNatChecked (extHiIndex w ext amt)) 0 +++
    Zeros (n := Sail.Int.toNatChecked (amt : Int))

def extRegVal {w : Nat} (ext : ExtendType) (amt : Nat) (v : BitVec w) : BitVec w :=
  if extUnsigned ext = true then Sail.BitVec.zeroExtend (extSeed ext amt v) w
  else sign_extend (extSeed ext amt v) w

private theorem ext_len_bound (len w amt : Nat) (hlen : 0 < len) (hw : amt < w) :
    ((0 : Int) ≤b (min (len : Int) ((w : Int) - (amt : Int)) - 1)) = true ∧
    (Sail.Int.toNatChecked (min (len : Int) ((w : Int) - (amt : Int)) - 1) - 0 + 1 +
      Sail.Int.toNatChecked (amt : Int)) ≤ w := by
  have h1 : (0 : Int) ≤ min (len : Int) ((w : Int) - (amt : Int)) - 1 := by omega
  refine ⟨decide_eq_true h1, ?_⟩
  simp only [Sail.Int.toNatChecked, h1, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  omega

private theorem extend_ok {k w : Nat} (v : BitVec k) (u : Bool) (hpos : 0 < k) (hle : k ≤ w)
    (s : State) :
    Extend v w u s = .ok (if u = true then Sail.BitVec.zeroExtend v w else sign_extend v w) s := by
  have h1 : ((Sail.BitVec.length v ≥b 0) && (w ≥b Sail.BitVec.length v)) = true := by
    simp only [Sail.BitVec.length, Bool.and_eq_true, decide_eq_true_eq]; omega
  have h2 : ((Sail.BitVec.length v >b 0) && (w ≥b Sail.BitVec.length v)) = true := by
    simp only [Sail.BitVec.length, Bool.and_eq_true, decide_eq_true_eq]; omega
  cases u <;>
    simp only [Extend, ArmFull.assert, PreSail.assert, h1, h2, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, EStateM.bind, pure, EStateM.pure, Sail.BitVec.castWidth_eq]

theorem extendReg64_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (m : BitVec 5) (ext : ExtendType) (amt : Nat) (hamt : amt ≤ 4) (s : State) :
    ExtendReg (m.toNat : Int) ext (amt : Int) 64 s =
    .ok (extRegVal ext amt (rd64 m s.regs)) (bumpState 2458 (bumpState 2457 s)) := by
  have h0 : (((amt : Int) ≥b 0) && ((amt : Int) ≤b 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold ExtendReg
  change EStateM.bind _ _ s = _
  rw [EStateM.bind]
  simp only [ArmFull.assert, PreSail.assert, h0, ↓reduceIte, EStateM.pure]
  change EStateM.bind _ _ s = _
  rw [EStateM.bind]
  simp only [Functor.map, EStateM.map, x_read64_rd64, Sail.BitVec.castWidth_eq]
  rw [dead_undef_bool_bind, dead_undef_int_bind]
  have hb := ext_len_bound (extWidth ext) 64 amt (by cases ext <;> decide) (by omega)
  cases ext <;> (
    dsimp only [extWidth] at hb
    simp only [coe8, coe16, coe32, coe64] at hb
    dsimp only [extRegVal, extUnsigned, extSeed, extHiIndex, extWidth]
    simp only [coe8, coe16, coe32, coe64, hb.1, Bool.true_or,
      Bind.bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
      ArmFull.assert, PreSail.assert, ↓reduceIte,
      extend_ok _ _ (by omega) hb.2, Sail.BitVec.castWidth_eq]
    have h5 : amt = 0 ∨ amt = 1 ∨ amt = 2 ∨ amt = 3 ∨ amt = 4 := by omega
    rcases h5 with rfl | rfl | rfl | rfl | rfl <;> rfl)

theorem extendReg32_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (m : BitVec 5) (ext : ExtendType) (amt : Nat) (hamt : amt ≤ 4) (s : State) :
    ExtendReg (m.toNat : Int) ext (amt : Int) 32 s =
    .ok (extRegVal ext amt (rd32 m s.regs)) (bumpState 2458 (bumpState 2457 s)) := by
  have h0 : (((amt : Int) ≥b 0) && ((amt : Int) ≤b 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold ExtendReg
  change EStateM.bind _ _ s = _
  rw [EStateM.bind]
  simp only [ArmFull.assert, PreSail.assert, h0, ↓reduceIte, EStateM.pure]
  change EStateM.bind _ _ s = _
  rw [EStateM.bind]
  simp only [Functor.map, EStateM.map, x_read32_rd32, Sail.BitVec.castWidth_eq]
  rw [dead_undef_bool_bind, dead_undef_int_bind]
  have hb := ext_len_bound (extWidth ext) 32 amt (by cases ext <;> decide) (by omega)
  cases ext <;> (
    dsimp only [extWidth] at hb
    simp only [coe8, coe16, coe32, coe64] at hb
    dsimp only [extRegVal, extUnsigned, extSeed, extHiIndex, extWidth]
    simp only [coe8, coe16, coe32, coe64, hb.1, Bool.true_or,
      Bind.bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
      ArmFull.assert, PreSail.assert, ↓reduceIte,
      extend_ok _ _ (by omega) hb.2, Sail.BitVec.castWidth_eq]
    have h5 : amt = 0 ∨ amt = 1 ∨ amt = 2 ∨ amt = 3 ∨ amt = 4 := by omega
    rcases h5 with rfl | rfl | rfl | rfl | rfl <;> rfl)

variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
variable [hSpSet : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]

/-! ## 1. `AddSubShift` (4 forms: `Add`, `Adds`, `Sub`, `Subs`) -/

def addSubShiftResult (op : Bool) (sf : BitVec 1) (st : ShiftType) (amt : Nat)
    (Rn Rm : BitVec 5) (r : Regs) : BitVec 64 × BitVec 4 :=
  let cin : BitVec 1 := if op then 1#1 else 0#1
  if sf = 1#1 then
    let v := shiftVal st (rd64 Rm r) amt
    let rr := AddWithCarry (rd64 Rn r) (if op then ~~~v else v) cin
    (rr.1, rr.2)
  else
    let v := shiftVal st (rd32 Rm r) amt
    let rr := AddWithCarry (rd32 Rn r) (if op then ~~~v else v) cin
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

def addSubShiftWrite (S op : Bool) (sf : BitVec 1) (st : ShiftType) (amt : Nat)
    (Rd Rn Rm : BitVec 5) (r : Regs) : Regs :=
  let res := addSubShiftResult op sf st amt Rn Rm r
  writeX64 Rd res.1 (if S = true then setNZCV res.2 r else r)

theorem exec_addSubShift (S op : Bool) (sf : BitVec 1) (st : ShiftType) (amt : Nat)
    (Rd Rn Rm : BitVec 5) (fp : Footprint) (s : State) :
    let datasize : Nat := if (sf == 1#1) then 64 else 32
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
      Rd.toNat datasize Rm.toNat Rn.toNat S amt st op s =
    (Prog.bump 3918 (Prog.bump 3919 (Prog.bump 3920
      (Prog.setRegs (fun _ => addSubShiftWrite S op sf st amt Rd Rn Rm) fp .done)))).run s := by
  rcases bv1_cases sf with rfl | rfl <;> cases S <;> cases op <;> (
    dsimp only [beq_if_zero, beq_if_one]
    unfold execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
    simp only [dead_undef_bv_map_bind, prog_bump_run, prog_setRegs_done_run]
    change EStateM.bind _ _ (bumpState 3918 s) = _
    rw [EStateM.bind]
    simp only [Functor.map, EStateM.map, x_read64_rd64, x_read32_rd32, Sail.BitVec.castWidth_eq]
    change EStateM.bind _ _ (bumpState 3918 s) = _
    rw [EStateM.bind]
    simp only [Functor.map, EStateM.map, shiftReg64_spec, shiftReg32_spec, Sail.BitVec.castWidth_eq]
    simp only [Bind.bind, dead_undef_bv_ebind]
    simp only [EStateM.bind, readReg_pstate, writeReg_pstate, setNZCV,
      x_write64_writeX64, x_write32_writeX64,
      bv1_zero_ne_one, Bool.false_eq_true, ↓reduceIte,
      addSubShiftWrite, addSubShiftResult, Complement.complement]
    try rfl)

/-! ## 2. `AddSubExtend` (4 forms: `Add`, `Adds`, `Sub`, `Subs`) -/

def addSubExtResult (op : Bool) (sf : BitVec 1) (ext : ExtendType) (amt : Nat)
    (Rn Rm : BitVec 5) (r : Regs) : BitVec 64 × BitVec 4 :=
  let op64 : BitVec 64 := if Rn.toNat = 31 then r.SP_EL0 else r.gpr[Rn.toNat]?.getD 0
  let cin : BitVec 1 := if op then 1#1 else 0#1
  if sf = 1#1 then
    let right := extRegVal ext amt (rd64 Rm r)
    AddWithCarry op64 (if op then ~~~right else right) cin
  else
    let right := extRegVal ext amt (rd32 Rm r)
    let rr := AddWithCarry (BitVec.setWidth 32 op64) (if op then ~~~right else right) cin
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

def addSubExtWrite (S op : Bool) (sf : BitVec 1) (ext : ExtendType) (amt : Nat)
    (Rd Rn Rm : BitVec 5) (r : Regs) : Regs :=
  let res := addSubExtResult op sf ext amt Rn Rm r
  writeDst S Rd res.1 (if S = true then setNZCV res.2 r else r)

theorem exec_addSubExtend (S op : Bool) (sf : BitVec 1) (ext : ExtendType) (amt : Nat)
    (hamt : amt ≤ 4) (Rd Rn Rm : BitVec 5) (fp : Footprint) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) :
    let datasize : Nat := if (sf == 1#1) then 64 else 32
    execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
      Rd.toNat datasize ext Rm.toNat Rn.toNat S amt op s =
    (BtiStep.bumps [3928, 2457, 2458, 3929, 3930]
      (Prog.setRegs (fun _ => addSubExtWrite S op sf ext amt Rd Rn Rm) fp .done)).run s := by
  rcases bv1_cases sf with rfl | rfl <;> cases S <;> cases op <;> (
    dsimp only [beq_if_zero, beq_if_one]
    unfold execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg
    simp only [dead_undef_bv_map_bind, BtiStep.bumps, List.foldr, prog_bump_run,
      prog_setRegs_done_run, coe32, coe64, toNat31, toNat63]
    change EStateM.bind _ _ (bumpState 3928 s) = _
    rw [EStateM.bind]
    simp only [Bind.bind, Functor.map, pure,
      readXOrSP64_bind_spec Rn (bumpState 3928 s) hel0,
      readXOrSP32_bind_spec Rn (bumpState 3928 s) hel0]
    change EStateM.bind _ _ (bumpState 3928 s) = _
    rw [EStateM.bind]
    simp only [Functor.map, EStateM.map,
      extendReg64_spec Rm ext amt hamt (bumpState 3928 s),
      extendReg32_spec Rm ext amt hamt (bumpState 3928 s),
      Sail.BitVec.castWidth_eq]
    simp only [Bind.bind, dead_undef_bv_ebind]
    simp only [EStateM.bind, readReg_pstate, writeReg_pstate, setNZCV,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      x_write64_writeX64, x_write32_writeX64,
      writeXOrSP64_spec _ Rd _
        (bumpState 3930 (bumpState 3929 (bumpState 2458 (bumpState 2457 (bumpState 3928 s))))) hel0,
      writeXOrSP32_spec _ Rd _
        (bumpState 3930 (bumpState 3929 (bumpState 2458 (bumpState 2457 (bumpState 3928 s))))) hel0,
      bv1_zero_ne_one, addSubExtWrite, addSubExtResult, extractLsb31_eq_setWidth,
      writeDst, and_false, Complement.complement]
    try rfl)

/-! ## 3. `AddSubCarry` (4 forms: `Adc`, `Adcs`, `Sbc`, `Sbcs`) -/

def addSubCarryResult (op : Bool) (sf : BitVec 1) (Rn Rm : BitVec 5) (r : Regs) :
    BitVec 64 × BitVec 4 :=
  if sf = 1#1 then
    AddWithCarry (rd64 Rn r) (if op then ~~~(rd64 Rm r) else rd64 Rm r) r.PSTATE.C
  else
    let rr := AddWithCarry (rd32 Rn r) (if op then ~~~(rd32 Rm r) else rd32 Rm r) r.PSTATE.C
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

def addSubCarryWrite (S op : Bool) (sf : BitVec 1) (Rd Rn Rm : BitVec 5) (r : Regs) : Regs :=
  let res := addSubCarryResult op sf Rn Rm r
  writeX64 Rd res.1 (if S = true then setNZCV res.2 r else r)

theorem exec_addSubCarry (S op : Bool) (sf : BitVec 1) (Rd Rn Rm : BitVec 5)
    (fp : Footprint) (s : State) :
    let datasize : Nat := if (sf == 1#1) then 64 else 32
    execute_aarch64_instrs_integer_arithmetic_add_sub_carry
      Rd.toNat datasize Rm.toNat Rn.toNat S op s =
    (BtiStep.bumps [3913, 3914]
      (Prog.setRegs (fun _ => addSubCarryWrite S op sf Rd Rn Rm) fp .done)).run s := by
  rcases bv1_cases sf with rfl | rfl <;> cases S <;> cases op <;> (
    dsimp only [beq_if_zero, beq_if_one]
    unfold execute_aarch64_instrs_integer_arithmetic_add_sub_carry
    simp only [dead_undef_bv_map_bind, BtiStep.bumps, List.foldr, prog_bump_run,
      prog_setRegs_done_run]
    change EStateM.bind _ _ (bumpState 3913 s) = _
    rw [EStateM.bind]
    simp only [Functor.map, EStateM.map, x_read64_rd64, x_read32_rd32, Sail.BitVec.castWidth_eq]
    change EStateM.bind _ _ (bumpState 3913 s) = _
    rw [EStateM.bind]
    simp only [Functor.map, EStateM.map, x_read64_rd64, x_read32_rd32, Sail.BitVec.castWidth_eq]
    simp only [Bind.bind, dead_undef_bv_ebind]
    simp only [EStateM.bind, readReg_pstate, writeReg_pstate, setNZCV,
      x_write64_writeX64, x_write32_writeX64,
      bv1_zero_ne_one, Bool.false_eq_true, ↓reduceIte,
      addSubCarryWrite, addSubCarryResult, Complement.complement]
    try rfl)

/-! ## 4. `LogicalShift` (8 forms: `And`, `Ands`, `Bic`, `Bics`, `Eor`, `Eon`, `Orr`, `Orn`) -/

def logShiftFlags {n : Nat} (v : BitVec n) : BitVec 4 :=
  BitVec.setWidth 1
      (Sail.BitVec.join1 [Sail.BitVec.access v (Sail.Int.toNatChecked ((n : Int) - 1))]) +++
    IsZeroBit v +++ 0#2

def logShiftApply {n : Nat} (op : LogicalOp) (inv : Bool) (l r : BitVec n) : BitVec n :=
  let r' := if inv then ~~~r else r
  match op with
  | .LogicalOp_AND => l &&& r'
  | .LogicalOp_ORR => l ||| r'
  | .LogicalOp_EOR => l ^^^ r'

def logShiftResult (op : LogicalOp) (inv : Bool) (sf : BitVec 1) (st : ShiftType) (amt : Nat)
    (Rn Rm : BitVec 5) (r : Regs) : BitVec 64 × BitVec 4 :=
  if sf = 1#1 then
    let v := logShiftApply op inv (rd64 Rn r) (shiftVal st (rd64 Rm r) amt)
    (v, logShiftFlags v)
  else
    let v := logShiftApply op inv (rd32 Rn r) (shiftVal st (rd32 Rm r) amt)
    (Sail.BitVec.zeroExtend v 64, logShiftFlags v)

def logShiftWrite (op : LogicalOp) (inv S : Bool) (sf : BitVec 1) (st : ShiftType) (amt : Nat)
    (Rd Rn Rm : BitVec 5) (r : Regs) : Regs :=
  let res := logShiftResult op inv sf st amt Rn Rm r
  writeX64 Rd res.1 (if S = true then setNZCV res.2 r else r)

theorem exec_logicalShift (op : LogicalOp) (inv S : Bool) (sf : BitVec 1) (st : ShiftType)
    (amt : Nat) (Rd Rn Rm : BitVec 5) (fp : Footprint) (s : State) :
    let datasize : Nat := if (sf == 1#1) then 64 else 32
    execute_aarch64_instrs_integer_logical_shiftedreg
      Rd.toNat datasize inv Rm.toNat Rn.toNat op S amt st s =
    (BtiStep.bumps [3957]
      (Prog.setRegs (fun _ => logShiftWrite op inv S sf st amt Rd Rn Rm) fp .done)).run s := by
  rcases bv1_cases sf with rfl | rfl <;> cases inv <;> cases S <;> cases op <;> (
    dsimp only [beq_if_zero, beq_if_one]
    unfold execute_aarch64_instrs_integer_logical_shiftedreg
    simp only [BtiStep.bumps, List.foldr, prog_bump_run, prog_setRegs_done_run]
    change EStateM.bind _ _ s = _
    rw [EStateM.bind]
    simp only [Functor.map, EStateM.map, x_read64_rd64, x_read32_rd32, Sail.BitVec.castWidth_eq]
    change EStateM.bind _ _ s = _
    rw [EStateM.bind]
    simp only [Functor.map, EStateM.map, shiftReg64_spec, shiftReg32_spec, Sail.BitVec.castWidth_eq]
    simp only [Bind.bind, Functor.map, dead_undef_bv_map_ebind]
    simp only [Bind.bind, EStateM.bind, readReg_pstate, writeReg_pstate, setNZCV,
      x_write64_writeX64, x_write32_writeX64,
      bv1_zero_ne_one, Bool.false_eq_true, ↓reduceIte,
      logShiftWrite, logShiftResult, logShiftApply, logShiftFlags, Complement.complement]
    try rfl)

end IsaWitness.ModelIface.Decode.FormsStep.DataProcRegA

/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.TwoRunArith

/-! What 31 more vector instructions on whole numbers compute, for the whole register and for each lane: counting bits (CNT, CLZ), ABS, shifts by a
number in a register (USHL, SSHL), MUL, MLA, MLS, the long products, also by one element, maxima and minima of neighbours (UMAXP,
UMINP, SMAXP, SMINP), sums of neighbours (UADDLP), and SMAXV, SMINV, UADDLV and SADDLV over a register. Only the arrangements that exist have a program. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunVectorRest
open IsaWitness.Release.Export.TwoRunSimdSteps
open TwoRunVectorLane hiding narrow_high
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

open VectorArithmetic VectorLogical VectorPermute
open IsaWitness.Forms.Impl.VectorLanes
def cntV (v : Bank) (x : Cnt.Fields) : BitVec 128 :=
  let wide := Cnt.wide x
  match Cnt.geometry x with
  | none => 0
  | some g =>
    (g.packed (countLane g CountMode.set (sliceV v (Cnt.src x) wide))).zeroExtend 128

theorem cnt_program (x : Cnt.Fields) (h : (Cnt.geometry x).isSome = true) :
    Cnt.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [4054,4055] x.rd.toFin (Cnt.result x) := by
  simp only [Cnt.exec, h, ↓reduceIte]
  rfl

theorem cntV_value (s : State) (x : Cnt.Fields) :
    (Cnt.result x s.regs).zeroExtend 128 = cntV (bank s) x := by
  cases h : Cnt.geometry x <;>
    simp [cntV, Cnt.result, h, countValue, width, readSlice]

theorem cntV_lane (v : Bank) (f : Cnt.Fields) {g : Shape (width false (Cnt.wide f))}
    (ok : Cnt.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (cntV v f).extractLsb' (i * g.bits) g.bits =
      lowBits g.bits (ArmFull.Functions.BitCount ((v f.rn.toFin).extractLsb' (i * g.bits) g.bits)) := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width false (Cnt.wide f) ≤ 128 := by
    cases Cnt.wide f <;> decide
  simp only [cntV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (Cnt.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  exact congrArg (fun z : BitVec g.bits => lowBits g.bits (ArmFull.Functions.BitCount z)) (one f.rn.toFin)

theorem cntV_high (v : Bank) (x : Cnt.Fields) (h : Cnt.wide x = false) :
    (cntV v x).extractLsb' 64 64 = 0 := by
  have le : width false (Cnt.wide x) ≤ 64 := by rw [h]; decide
  unfold cntV
  cases Cnt.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

def clzV (v : Bank) (x : Clz.Fields) : BitVec 128 :=
  let wide := Clz.wide x
  match Clz.geometry x with
  | none => 0
  | some g =>
    (g.packed (countLane g CountMode.zero (sliceV v (Clz.src x) wide))).zeroExtend 128

theorem clz_program (x : Clz.Fields) (h : (Clz.geometry x).isSome = true) :
    Clz.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [4029,4030] x.rd.toFin (Clz.result x) := by
  simp only [Clz.exec, h, ↓reduceIte]
  rfl

theorem clzV_value (s : State) (x : Clz.Fields) :
    (Clz.result x s.regs).zeroExtend 128 = clzV (bank s) x := by
  cases h : Clz.geometry x <;>
    simp [clzV, Clz.result, h, countValue, width, readSlice]

theorem clzV_lane (v : Bank) (f : Clz.Fields) {g : Shape (width false (Clz.wide f))}
    (ok : Clz.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (clzV v f).extractLsb' (i * g.bits) g.bits =
      lowBits g.bits (ArmFull.Functions.CountLeadingZeroBits ((v f.rn.toFin).extractLsb' (i * g.bits) g.bits)) := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width false (Clz.wide f) ≤ 128 := by
    cases Clz.wide f <;> decide
  simp only [clzV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (Clz.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  exact congrArg (fun z : BitVec g.bits => lowBits g.bits (ArmFull.Functions.CountLeadingZeroBits z)) (one f.rn.toFin)

theorem clzV_high (v : Bank) (x : Clz.Fields) (h : Clz.wide x = false) :
    (clzV v x).extractLsb' 64 64 = 0 := by
  have le : width false (Clz.wide x) ≤ 64 := by rw [h]; decide
  unfold clzV
  cases Clz.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

private theorem packedLane {wide : Bool} (l : Layout wide) (d : Nat → BitVec l.bits) (i : Nat)
    (lt : i < l.lanes) :
    ((packed l d).zeroExtend 128).extractLsb' (i * l.bits) l.bits = d i := by
  have hb : 0 < l.bits := by cases wide <;> cases l <;> decide
  have total : l.lanes * l.bits = dataSize wide := by cases wide <;> cases l <;> decide
  have fit := Nat.mul_le_mul_right l.bits lt
  rw [Nat.succ_mul, total] at fit
  rw [extendLane _ _ fit (by cases wide <;> decide)]
  exact unpack d hb i _ lt fit

def mulVecV (v : Bank) (x : MulVector.Fields) : BitVec 128 :=
  match MulVector.selected x with
  | none => 0
  | some l => (packed l (Multiply.lane (Shape.vector l) (MulVector.operation l) (sliceV v (MulVector.src x) (MulVector.wide x)) (sliceV v (MulVector.right x) (MulVector.wide x)))).zeroExtend 128

theorem mulVec_program (x : MulVector.Fields) {l : Layout (MulVector.wide x)}
    (ok : MulVector.selected x = some l) :
    MulVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4664,4665,4666,4667] x.rd.toFin
      (Multiply.value (Shape.vector l) (MulVector.operation l) (MulVector.src x) (MulVector.right x)) := by
  simp only [MulVector.exec, PairSpec.exec, ok]
  rfl

theorem mulVecV_value (s : State) (x : MulVector.Fields) {l : Layout (MulVector.wide x)}
    (ok : MulVector.selected x = some l) :
    (Multiply.value (Shape.vector l) (MulVector.operation l) (MulVector.src x) (MulVector.right x) s.regs).zeroExtend 128 = mulVecV (bank s) x := by
  simp only [mulVecV, ok, Multiply.value, readSlice, Shape.packed, packed, Shape.lanes, Shape.bits]

theorem mulVecV_high (v : Bank) (x : MulVector.Fields) (h : MulVector.wide x = false) :
    (mulVecV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (MulVector.wide x) ≤ 64 := by rw [h]; decide
  unfold mulVecV
  cases MulVector.selected x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem mulVecV_lane (v : Bank) (x : MulVector.Fields) {l : Layout (MulVector.wide x)}
    (ok : MulVector.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (mulVecV v x).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits
        (↑((sliceV v (MulVector.src x) (MulVector.wide x)).extractLsb' (i * l.bits) l.bits).toNat *
         ↑((sliceV v (MulVector.right x) (MulVector.wide x)).extractLsb' (i * l.bits) l.bits).toNat) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [mulVecV, ok]
  erw [packedLane l _ i lt]
  simp only [Multiply.lane, MulVector.operation, Multiply.calculate,
    Shape.bits, elem _ _ pos] <;> rfl

def mlaV (v : Bank) (x : MlaVector.Fields) : BitVec 128 :=
  match MlaVector.selected x with
  | none => 0
  | some l => (packed l (MultiplyAccumulate.lane (Shape.vector l) false (sliceV v (MlaVector.src x) (MlaVector.wide x)) (sliceV v (MlaVector.right x) (MlaVector.wide x)) (sliceV v (MlaVector.dst x) (MlaVector.wide x)))).zeroExtend 128

theorem mla_program (x : MlaVector.Fields) {l : Layout (MlaVector.wide x)}
    (ok : MlaVector.selected x = some l) :
    MlaVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4647,4648,4649,4650] x.rd.toFin
      (MultiplyAccumulate.value (Shape.vector l) false (MlaVector.dst x) (MlaVector.src x) (MlaVector.right x)) := by
  simp only [MlaVector.exec, PairSpec.exec, ok]
  rfl

theorem mlaV_value (s : State) (x : MlaVector.Fields) {l : Layout (MlaVector.wide x)}
    (ok : MlaVector.selected x = some l) :
    (MultiplyAccumulate.value (Shape.vector l) false (MlaVector.dst x) (MlaVector.src x) (MlaVector.right x) s.regs).zeroExtend 128 = mlaV (bank s) x := by
  simp only [mlaV, ok, MultiplyAccumulate.value, readSlice, Shape.packed, packed, Shape.lanes, Shape.bits]

theorem mlaV_high (v : Bank) (x : MlaVector.Fields) (h : MlaVector.wide x = false) :
    (mlaV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (MlaVector.wide x) ≤ 64 := by rw [h]; decide
  unfold mlaV
  cases MlaVector.selected x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem mlaV_lane (v : Bank) (x : MlaVector.Fields) {l : Layout (MlaVector.wide x)}
    (ok : MlaVector.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (mlaV v x).extractLsb' (i * l.bits) l.bits =
      (sliceV v (MlaVector.dst x) (MlaVector.wide x)).extractLsb' (i * l.bits) l.bits + lowBits l.bits
        (↑((sliceV v (MlaVector.src x) (MlaVector.wide x)).extractLsb' (i * l.bits) l.bits).toNat *
         ↑((sliceV v (MlaVector.right x) (MlaVector.wide x)).extractLsb' (i * l.bits) l.bits).toNat) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [mlaV, ok]
  erw [packedLane l _ i lt]
  simp only [MultiplyAccumulate.lane, MultiplyAccumulate.product, Bool.false_eq_true, ↓reduceIte,
    Shape.bits, elem _ _ pos] <;> rfl

def mlsV (v : Bank) (x : MlsVector.Fields) : BitVec 128 :=
  match MlsVector.selected x with
  | none => 0
  | some l => (packed l (MultiplyAccumulate.lane (Shape.vector l) true (sliceV v (MlsVector.src x) (MlsVector.wide x)) (sliceV v (MlsVector.right x) (MlsVector.wide x)) (sliceV v (MlsVector.dst x) (MlsVector.wide x)))).zeroExtend 128

theorem mls_program (x : MlsVector.Fields) {l : Layout (MlsVector.wide x)}
    (ok : MlsVector.selected x = some l) :
    MlsVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4647,4648,4649,4650] x.rd.toFin
      (MultiplyAccumulate.value (Shape.vector l) true (MlsVector.dst x) (MlsVector.src x) (MlsVector.right x)) := by
  simp only [MlsVector.exec, PairSpec.exec, ok]
  rfl

theorem mlsV_value (s : State) (x : MlsVector.Fields) {l : Layout (MlsVector.wide x)}
    (ok : MlsVector.selected x = some l) :
    (MultiplyAccumulate.value (Shape.vector l) true (MlsVector.dst x) (MlsVector.src x) (MlsVector.right x) s.regs).zeroExtend 128 = mlsV (bank s) x := by
  simp only [mlsV, ok, MultiplyAccumulate.value, readSlice, Shape.packed, packed, Shape.lanes, Shape.bits]

theorem mlsV_high (v : Bank) (x : MlsVector.Fields) (h : MlsVector.wide x = false) :
    (mlsV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (MlsVector.wide x) ≤ 64 := by rw [h]; decide
  unfold mlsV
  cases MlsVector.selected x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem mlsV_lane (v : Bank) (x : MlsVector.Fields) {l : Layout (MlsVector.wide x)}
    (ok : MlsVector.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (mlsV v x).extractLsb' (i * l.bits) l.bits =
      (sliceV v (MlsVector.dst x) (MlsVector.wide x)).extractLsb' (i * l.bits) l.bits - lowBits l.bits
        (↑((sliceV v (MlsVector.src x) (MlsVector.wide x)).extractLsb' (i * l.bits) l.bits).toNat *
         ↑((sliceV v (MlsVector.right x) (MlsVector.wide x)).extractLsb' (i * l.bits) l.bits).toNat) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [mlsV, ok]
  erw [packedLane l _ i lt]
  simp only [MultiplyAccumulate.lane, MultiplyAccumulate.product, ↓reduceIte,
    Shape.bits, elem _ _ pos] <;> rfl

def absVecV (v : Bank) (x : AbsVector.Fields) : BitVec 128 :=
  let wide := AbsVector.wide x
  match AbsVector.geometry x with
  | none => 0
  | some g =>
    (g.packed (unaryLane g false (sliceV v (AbsVector.src x) wide))).zeroExtend 128

theorem absVec_program (x : AbsVector.Fields) (h : (AbsVector.geometry x).isSome = true) :
    AbsVector.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [3911,3912] x.rd.toFin (AbsVector.result x) := by
  simp only [AbsVector.exec, h, ↓reduceIte]
  rfl

theorem absVecV_value (s : State) (x : AbsVector.Fields) :
    (AbsVector.result x s.regs).zeroExtend 128 = absVecV (bank s) x := by
  cases h : AbsVector.geometry x <;>
    simp [absVecV, AbsVector.result, h, unaryValue, width, readSlice]

theorem absVecV_lane (v : Bank) (f : AbsVector.Fields) {g : Shape (width false (AbsVector.wide f))}
    (ok : AbsVector.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (absVecV v f).extractLsb' (i * g.bits) g.bits =
      lowBits g.bits (↑((v f.rn.toFin).extractLsb' (i * g.bits) g.bits).toInt.natAbs) := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width false (AbsVector.wide f) ≤ 128 := by
    cases AbsVector.wide f <;> decide
  simp only [absVecV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (AbsVector.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  simp only [unaryLane, unaryInt, Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun a : BitVec g.bits => lowBits g.bits (↑a.toInt.natAbs)) (one f.rn.toFin)

theorem absVecV_high (v : Bank) (x : AbsVector.Fields) (h : AbsVector.wide x = false) :
    (absVecV v x).extractLsb' 64 64 = 0 := by
  have le : width false (AbsVector.wide x) ≤ 64 := by rw [h]; decide
  unfold absVecV
  cases AbsVector.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

def ushlV (v : Bank) (x : Ushl.Fields) : BitVec 128 :=
  match Ushl.selected x with
  | none => 0
  | some l => (packed l (UnsignedShift.laneValue l (sliceV v (Ushl.src x) (Ushl.wide x)) (sliceV v (Ushl.offsets x) (Ushl.wide x)))).zeroExtend 128

theorem ushl_program (x : Ushl.Fields) {l : Layout (Ushl.wide x)}
    (ok : Ushl.selected x = some l) :
    Ushl.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4940,4941] x.rd.toFin
      (UnsignedShift.value l (Ushl.src x) (Ushl.offsets x)) := by
  simp only [Ushl.exec, PairSpec.exec, ok]
  rfl

theorem ushlV_value (s : State) (x : Ushl.Fields) {l : Layout (Ushl.wide x)}
    (ok : Ushl.selected x = some l) :
    (UnsignedShift.value l (Ushl.src x) (Ushl.offsets x) s.regs).zeroExtend 128 = ushlV (bank s) x := by
  simp only [ushlV, ok, UnsignedShift.value, readSlice, packed, UnsignedShift.packedResult]

theorem ushlV_high (v : Bank) (x : Ushl.Fields) (h : Ushl.wide x = false) :
    (ushlV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Ushl.wide x) ≤ 64 := by rw [h]; decide
  unfold ushlV
  cases Ushl.selected x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem ushlV_lane (v : Bank) (x : Ushl.Fields) {l : Layout (Ushl.wide x)}
    (ok : Ushl.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (ushlV v x).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (UnsignedShift.shifted
        (↑((sliceV v (Ushl.src x) (Ushl.wide x)).extractLsb' (i * l.bits) l.bits).toNat)
        (((sliceV v (Ushl.offsets x) (Ushl.wide x)).extractLsb' (i * l.bits) l.bits).extractLsb' 0 8).toInt) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [ushlV, ok, packedLane l _ i lt, UnsignedShift.laneValue, elem _ _ pos]
  rfl

theorem ushl_examples :
    lowBits 16 (UnsignedShift.shifted 10 (UnsignedShift.shiftByte 0xFF01#16)) = 20#16 ∧
    lowBits 16 (UnsignedShift.shifted 10 (UnsignedShift.shiftByte 0x00FF#16)) = 5#16 ∧
    lowBits 16 (UnsignedShift.shifted 10 (UnsignedShift.shiftByte 16#16)) = 0#16 := by
  decide +kernel


/-- The shared decoder for SSHL and saturating shifts uses a peek before writing.
With saturation off the peek never requests a QC update. -/
theorem shiftRun {w : Nat} (g : SaturatingResult.LaneShape w) (u : Bool)
    (d n m : Fin 32) (s : State) (h : Access s.regs) :
    (SaturatingResult.prog (VariableShift.sites g false false u) d
      (VariableShift.value g false false u n m)).run s =
    (IsaWitness.Forms.Impl.VectorResult.prog (VariableShift.sites g false false u) d
      (fun r => (VariableShift.value g false false u n m r).1)).run s := by
  have clean (r : Regs) : (VariableShift.value g false false u n m r).2 = false := by
    simp [VariableShift.value, SaturatingResult.pack, VariableShift.lane]
  unfold SaturatingResult.prog IsaWitness.Forms.Impl.VectorResult.prog
  erw [checkAccess _ s h, checkAccess _ s h, BtiStep.run_bumps, BtiStep.run_bumps]
  generalize BtiStep.bumpsState _ _ = t
  change (SaturatingResult.store d (VariableShift.value g false false u n m t.regs)).run t = _
  simp only [SaturatingResult.store, clean, Bool.false_eq_true, ↓reduceIte, writeRun]

theorem sshl_examples :
    lowBits 16 (VariableShift.shiftValue false (-10) (0xFF01#16 |>.extractLsb' 0 8).toInt) = 0xffec#16 ∧
    lowBits 16 (VariableShift.shiftValue false (-10) (0x00FF#16 |>.extractLsb' 0 8).toInt) = 0xfffb#16 ∧
    lowBits 16 (VariableShift.shiftValue false (-10) (16#16 |>.extractLsb' 0 8).toInt) = 0#16 := by
  decide +kernel

def sshlV (v : Bank) (x : SshlVector.Fields) : BitVec 128 :=
  match SshlVector.geometry x with
  | none => 0
  | some l => (SaturatingResult.pack l (VariableShift.lane l false false false
      ((v (SshlVector.src x)).extractLsb' 0 (dataSize (x.q == 1#1))) ((v (SshlVector.rhs x)).extractLsb' 0 (dataSize (x.q == 1#1))))).1.zeroExtend 128

theorem sshl_program (x : SshlVector.Fields) {l : SaturatingResult.LaneShape (dataSize (x.q == 1#1))}
    (ok : SshlVector.geometry x = some l) :
    SshlVector.exec.prog x = SaturatingResult.prog (VariableShift.sites l false false false) x.rd.toFin
      (VariableShift.value l false false false (SshlVector.src x) (SshlVector.rhs x)) := by
  simp only [SshlVector.exec, SaturatingResult.guardedExec, ok]
  rfl

theorem sshlV_value (s : State) (x : SshlVector.Fields) {l : SaturatingResult.LaneShape (dataSize (x.q == 1#1))}
    (ok : SshlVector.geometry x = some l) :
    (VariableShift.value l false false false (SshlVector.src x) (SshlVector.rhs x) s.regs).1.zeroExtend 128 = sshlV (bank s) x := by
  simp only [sshlV, ok, VariableShift.value, readSlice, sliceV]

theorem sshlV_lane (v : Bank) (x : SshlVector.Fields) {l : SaturatingResult.LaneShape (dataSize (x.q == 1#1))}
    (ok : SshlVector.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    (sshlV v x).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (VariableShift.shiftValue false
        (extendedLane false (((v (SshlVector.src x)).extractLsb' 0 (dataSize (x.q == 1#1))).extractLsb' (i * l.bits) l.bits))
        ((((v (SshlVector.rhs x)).extractLsb' 0 (dataSize (x.q == 1#1))).extractLsb' (i * l.bits) l.bits).extractLsb' 0 8).toInt) := by
  have fit := Nat.mul_le_mul_right l.bits lt
  rw [Nat.succ_mul, l.covers] at fit
  have le : (dataSize (x.q == 1#1)) ≤ 128 := by cases (x.q == 1#1) <;> decide
  simp only [sshlV, ok, SaturatingResult.pack]
  rw [extendLane _ _ fit le, unpack _ l.positive i _ lt fit]
  simp only [VariableShift.lane, Bool.false_eq_true, ↓reduceIte, VariableShift.input,
    VariableShift.arithmetic, elem _ _ l.positive]
  rfl

theorem sshlV_high (v : Bank) (x : SshlVector.Fields) (h : (x.q == 1#1) = false) :
    (sshlV v x).extractLsb' 64 64 = 0 := by
  have le : (dataSize (x.q == 1#1)) ≤ 64 := by rw [h]; decide
  unfold sshlV
  cases SshlVector.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

private theorem readD (s : State) (i : Fin 32) :
    IsaWitness.Forms.Impl.SimdReg.readV i 64 s.regs = sliceV (bank s) i false :=
  readSlice s i false

private theorem readQ (s : State) (i : Fin 32) :
    IsaWitness.Forms.Impl.SimdReg.readV i 128 s.regs = bank s i := rfl

def sourceHalf (v : Bank) (high : Bool) (i : Fin 32) : BitVec 64 :=
  if high then (v i).extractLsb' 64 64 else sliceV v i false

private theorem readPart (s : State) (high : Bool) (i : Fin 32) :
    Parts.read high i s.regs = sourceHalf (bank s) high i := by
  simp only [Parts.read, sourceHalf, readQ, readD, high_eq]

private theorem longLane (l : Layout false) (d : Nat → BitVec (2 * l.bits))
    (i : Nat) (lt : i < l.lanes) :
    ((List.range' 0 l.lanes).foldl (fun (r : BitVec 128) j =>
      IsaWitness.Forms.Impl.VectorLanes.insert r j (2 * l.bits) (d j)) 0).extractLsb'
      (i * (2 * l.bits)) (2 * l.bits) = d i := by
  have fit := Nat.mul_le_mul_right (2 * l.bits) lt
  rw [Nat.succ_mul, show l.lanes * (2 * l.bits) = 128 by cases l <;> decide] at fit
  exact unpack d (by cases l <;> decide) i _ lt fit

def umullV (v : Bank) (x : UmullVector.Fields) : BitVec 128 :=
  match UmullVector.selected x with
  | none => 0
  | some l => (MultiplyLongVector.result l true (sourceHalf v (UmullVector.high x) (UmullVector.src x)) (sourceHalf v (UmullVector.high x) (UmullVector.right x))).zeroExtend 128

theorem umull_program (x : UmullVector.Fields) {l : Layout false}
    (ok : UmullVector.selected x = some l) :
    UmullVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4852,4853,4854] x.rd.toFin
      (MultiplyLongVector.value l true (UmullVector.high x) (UmullVector.src x) (UmullVector.right x)) := by
  simp only [UmullVector.exec, PairSpec.exec, ok]
  rfl

theorem umullV_value (s : State) (x : UmullVector.Fields) {l : Layout false}
    (ok : UmullVector.selected x = some l) :
    (MultiplyLongVector.value l true (UmullVector.high x) (UmullVector.src x) (UmullVector.right x) s.regs).zeroExtend 128 = umullV (bank s) x := by
  simp only [umullV, ok, MultiplyLongVector.value, readPart]

theorem umullV_lane (v : Bank) (x : UmullVector.Fields) {l : Layout false}
    (ok : UmullVector.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (umullV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      lowBits (2 * l.bits)
        (extendedLane true ((sourceHalf v (UmullVector.high x) (UmullVector.src x)).extractLsb' (i * l.bits) l.bits) *
         extendedLane true ((sourceHalf v (UmullVector.high x) (UmullVector.right x)).extractLsb' (i * l.bits) l.bits)) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [umullV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, MultiplyLongVector.result]
  rw [longLane l (MultiplyLongVector.laneValue l true (sourceHalf v (UmullVector.high x) (UmullVector.src x)) (sourceHalf v (UmullVector.high x) (UmullVector.right x))) i lt]
  simp only [
    MultiplyLongVector.laneValue, MultiplyLongVector.operand, elem _ _ pos]

def smullV (v : Bank) (x : SmullVector.Fields) : BitVec 128 :=
  match SmullVector.selected x with
  | none => 0
  | some l => (MultiplyLongVector.result l false (sourceHalf v (SmullVector.high x) (SmullVector.src x)) (sourceHalf v (SmullVector.high x) (SmullVector.right x))).zeroExtend 128

theorem smull_program (x : SmullVector.Fields) {l : Layout false}
    (ok : SmullVector.selected x = some l) :
    SmullVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4852,4853,4854] x.rd.toFin
      (MultiplyLongVector.value l false (SmullVector.high x) (SmullVector.src x) (SmullVector.right x)) := by
  simp only [SmullVector.exec, PairSpec.exec, ok]
  rfl

theorem smullV_value (s : State) (x : SmullVector.Fields) {l : Layout false}
    (ok : SmullVector.selected x = some l) :
    (MultiplyLongVector.value l false (SmullVector.high x) (SmullVector.src x) (SmullVector.right x) s.regs).zeroExtend 128 = smullV (bank s) x := by
  simp only [smullV, ok, MultiplyLongVector.value, readPart]

theorem smullV_lane (v : Bank) (x : SmullVector.Fields) {l : Layout false}
    (ok : SmullVector.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (smullV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      lowBits (2 * l.bits)
        (extendedLane false ((sourceHalf v (SmullVector.high x) (SmullVector.src x)).extractLsb' (i * l.bits) l.bits) *
         extendedLane false ((sourceHalf v (SmullVector.high x) (SmullVector.right x)).extractLsb' (i * l.bits) l.bits)) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [smullV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, MultiplyLongVector.result]
  rw [longLane l (MultiplyLongVector.laneValue l false (sourceHalf v (SmullVector.high x) (SmullVector.src x)) (sourceHalf v (SmullVector.high x) (SmullVector.right x))) i lt]
  simp only [
    MultiplyLongVector.laneValue, MultiplyLongVector.operand, elem _ _ pos]

def umlalV (v : Bank) (x : UmlalVector.Fields) : BitVec 128 :=
  match UmlalVector.selected x with
  | none => 0
  | some l => (MultiplyLongAccumulateVector.result l false true (sourceHalf v (UmlalVector.high x) (UmlalVector.src x)) (sourceHalf v (UmlalVector.high x) (UmlalVector.right x)) (v (UmlalVector.dst x))).zeroExtend 128

theorem umlal_program (x : UmlalVector.Fields) {l : Layout false}
    (ok : UmlalVector.selected x = some l) :
    UmlalVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4830,4831,4832,4833,4834] x.rd.toFin
      (MultiplyLongAccumulateVector.value l false true (UmlalVector.high x) (UmlalVector.dst x) (UmlalVector.src x) (UmlalVector.right x)) := by
  simp only [UmlalVector.exec, PairSpec.exec, ok]
  rfl

theorem umlalV_value (s : State) (x : UmlalVector.Fields) {l : Layout false}
    (ok : UmlalVector.selected x = some l) :
    (MultiplyLongAccumulateVector.value l false true (UmlalVector.high x) (UmlalVector.dst x) (UmlalVector.src x) (UmlalVector.right x) s.regs).zeroExtend 128 = umlalV (bank s) x := by
  simp only [umlalV, ok, MultiplyLongAccumulateVector.value, readPart, readQ]

theorem umlalV_lane (v : Bank) (x : UmlalVector.Fields) {l : Layout false}
    (ok : UmlalVector.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (umlalV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      (v (UmlalVector.dst x)).extractLsb' (i * (2 * l.bits)) (2 * l.bits) + lowBits (2 * l.bits)
        (extendedLane true ((sourceHalf v (UmlalVector.high x) (UmlalVector.src x)).extractLsb' (i * l.bits) l.bits) *
         extendedLane true ((sourceHalf v (UmlalVector.high x) (UmlalVector.right x)).extractLsb' (i * l.bits) l.bits)) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [umlalV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, MultiplyLongAccumulateVector.result]
  rw [longLane l (MultiplyLongAccumulateVector.lane l false true (sourceHalf v (UmlalVector.high x) (UmlalVector.src x)) (sourceHalf v (UmlalVector.high x) (UmlalVector.right x)) (v (UmlalVector.dst x))) i lt]
  simp only [MultiplyLongAccumulateVector.lane, MultiplyLongAccumulateVector.accumulate, Bool.false_eq_true, ↓reduceIte, elem _ _ (show 0 < 2 * l.bits by omega),
    MultiplyLongVector.laneValue, MultiplyLongVector.operand, elem _ _ pos]

def smlalV (v : Bank) (x : SmlalVector.Fields) : BitVec 128 :=
  match SmlalVector.selected x with
  | none => 0
  | some l => (MultiplyLongAccumulateVector.result l false false (sourceHalf v (SmlalVector.high x) (SmlalVector.src x)) (sourceHalf v (SmlalVector.high x) (SmlalVector.right x)) (v (SmlalVector.dst x))).zeroExtend 128

theorem smlal_program (x : SmlalVector.Fields) {l : Layout false}
    (ok : SmlalVector.selected x = some l) :
    SmlalVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4830,4831,4832,4833,4834] x.rd.toFin
      (MultiplyLongAccumulateVector.value l false false (SmlalVector.high x) (SmlalVector.dst x) (SmlalVector.src x) (SmlalVector.right x)) := by
  simp only [SmlalVector.exec, PairSpec.exec, ok]
  rfl

theorem smlalV_value (s : State) (x : SmlalVector.Fields) {l : Layout false}
    (ok : SmlalVector.selected x = some l) :
    (MultiplyLongAccumulateVector.value l false false (SmlalVector.high x) (SmlalVector.dst x) (SmlalVector.src x) (SmlalVector.right x) s.regs).zeroExtend 128 = smlalV (bank s) x := by
  simp only [smlalV, ok, MultiplyLongAccumulateVector.value, readPart, readQ]

theorem smlalV_lane (v : Bank) (x : SmlalVector.Fields) {l : Layout false}
    (ok : SmlalVector.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (smlalV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      (v (SmlalVector.dst x)).extractLsb' (i * (2 * l.bits)) (2 * l.bits) + lowBits (2 * l.bits)
        (extendedLane false ((sourceHalf v (SmlalVector.high x) (SmlalVector.src x)).extractLsb' (i * l.bits) l.bits) *
         extendedLane false ((sourceHalf v (SmlalVector.high x) (SmlalVector.right x)).extractLsb' (i * l.bits) l.bits)) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [smlalV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, MultiplyLongAccumulateVector.result]
  rw [longLane l (MultiplyLongAccumulateVector.lane l false false (sourceHalf v (SmlalVector.high x) (SmlalVector.src x)) (sourceHalf v (SmlalVector.high x) (SmlalVector.right x)) (v (SmlalVector.dst x))) i lt]
  simp only [MultiplyLongAccumulateVector.lane, MultiplyLongAccumulateVector.accumulate, Bool.false_eq_true, ↓reduceIte, elem _ _ (show 0 < 2 * l.bits by omega),
    MultiplyLongVector.laneValue, MultiplyLongVector.operand, elem _ _ pos]


private theorem reduceSize {q : Bool} {l : Layout q} {sz : BitVec 2}
    (h : PairSpec.reduceLayout q sz = some l) : 2 * l.bits ≤ 64 := by
  have all : ∀ q (sz : BitVec 2), ∀ l : Layout q,
      PairSpec.reduceLayout q sz = some l → 2 * l.bits ≤ 64 := by
    intro q sz l
    intro good
    cases q <;> cases l <;> try decide
    have hs : sz = 0#2 ∨ sz = 1#2 ∨ sz = 2#2 ∨ sz = 3#2 := (by decide : ∀ z : BitVec 2, z = 0#2 ∨ z = 1#2 ∨ z = 2#2 ∨ z = 3#2) sz
    rcases hs with rfl | rfl | rfl | rfl <;> cases good
  exact all q sz l h

private theorem lowResult {n : Nat} (v : BitVec n) (le : n ≤ 64) :
    (v.zeroExtend 128).extractLsb' 0 n = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj, show j < 128 by omega]

def smaxvV (v : Bank) (x : Smaxv.Fields) : BitVec 128 :=
  match Smaxv.geometry x with
  | none => 0
  | some l => (lowBits l.bits (foldExtremum l false false (sliceV v (Smaxv.src x) (Smaxv.wide x)) (extendedLane false (element (sliceV v (Smaxv.src x) (Smaxv.wide x)) 0 l.bits)))).zeroExtend 128

theorem smaxv_program (x : Smaxv.Fields) {l : Layout (Smaxv.wide x)}
    (ok : Smaxv.geometry x = some l) :
    Smaxv.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4829] x.rd.toFin
      (extremumValue l false false (Smaxv.src x)) := by
  simp only [Smaxv.exec, PairSpec.exec, ok]
  rfl

theorem smaxvV_value (s : State) (x : Smaxv.Fields) {l : Layout (Smaxv.wide x)}
    (ok : Smaxv.geometry x = some l) :
    (extremumValue l false false (Smaxv.src x) s.regs).zeroExtend 128 = smaxvV (bank s) x := by
  simp only [smaxvV, ok, extremumValue, readSlice]

theorem smaxvV_lane (v : Bank) (x : Smaxv.Fields) {l : Layout (Smaxv.wide x)}
    (ok : Smaxv.geometry x = some l) :
    (smaxvV v x).extractLsb' 0 (l.bits) = lowBits l.bits (foldExtremum l false false (sliceV v (Smaxv.src x) (Smaxv.wide x)) (extendedLane false (element (sliceV v (Smaxv.src x) (Smaxv.wide x)) 0 l.bits))) := by
  simp only [smaxvV, ok]
  exact lowResult _ (by have := reduceSize (q := Smaxv.wide x) (sz := x.size) ok; omega)

theorem smaxvV_high (v : Bank) (x : Smaxv.Fields) :
    (smaxvV v x).extractLsb' 64 64 = 0 := by
  unfold smaxvV
  cases ok : Smaxv.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ (by have := reduceSize (q := Smaxv.wide x) (sz := x.size) ok; omega)

def sminvV (v : Bank) (x : Sminv.Fields) : BitVec 128 :=
  match Sminv.geometry x with
  | none => 0
  | some l => (lowBits l.bits (foldExtremum l true false (sliceV v (Sminv.src x) (Sminv.wide x)) (extendedLane false (element (sliceV v (Sminv.src x) (Sminv.wide x)) 0 l.bits)))).zeroExtend 128

theorem sminv_program (x : Sminv.Fields) {l : Layout (Sminv.wide x)}
    (ok : Sminv.geometry x = some l) :
    Sminv.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4829] x.rd.toFin
      (extremumValue l true false (Sminv.src x)) := by
  simp only [Sminv.exec, PairSpec.exec, ok]
  rfl

theorem sminvV_value (s : State) (x : Sminv.Fields) {l : Layout (Sminv.wide x)}
    (ok : Sminv.geometry x = some l) :
    (extremumValue l true false (Sminv.src x) s.regs).zeroExtend 128 = sminvV (bank s) x := by
  simp only [sminvV, ok, extremumValue, readSlice]

theorem sminvV_lane (v : Bank) (x : Sminv.Fields) {l : Layout (Sminv.wide x)}
    (ok : Sminv.geometry x = some l) :
    (sminvV v x).extractLsb' 0 (l.bits) = lowBits l.bits (foldExtremum l true false (sliceV v (Sminv.src x) (Sminv.wide x)) (extendedLane false (element (sliceV v (Sminv.src x) (Sminv.wide x)) 0 l.bits))) := by
  simp only [sminvV, ok]
  exact lowResult _ (by have := reduceSize (q := Sminv.wide x) (sz := x.size) ok; omega)

theorem sminvV_high (v : Bank) (x : Sminv.Fields) :
    (sminvV v x).extractLsb' 64 64 = 0 := by
  unfold sminvV
  cases ok : Sminv.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ (by have := reduceSize (q := Sminv.wide x) (sz := x.size) ok; omega)

def umaxpV (v : Bank) (x : Umaxp.Fields) : BitVec 128 :=
  match Umaxp.geometry x with
  | none => 0
  | some l => (packed l (MaxPair.pairLane l false true (MaxPair.concat (sliceV v (Umaxp.src x) (Umaxp.wide x)) (sliceV v (Umaxp.srcM x) (Umaxp.wide x))))).zeroExtend 128

theorem umaxp_program (x : Umaxp.Fields) {l : Layout (Umaxp.wide x)}
    (ok : Umaxp.geometry x = some l) :
    Umaxp.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4825,4826,4827,4828] x.rd.toFin
      (MaxPair.pairValue l false true (Umaxp.src x) (Umaxp.srcM x)) := by
  simp only [Umaxp.exec, PairSpec.exec, ok]
  rfl

theorem umaxpV_value (s : State) (x : Umaxp.Fields) {l : Layout (Umaxp.wide x)}
    (ok : Umaxp.geometry x = some l) :
    (MaxPair.pairValue l false true (Umaxp.src x) (Umaxp.srcM x) s.regs).zeroExtend 128 = umaxpV (bank s) x := by
  simp only [umaxpV, ok, MaxPair.pairValue, readSlice]

theorem umaxpV_high (v : Bank) (x : Umaxp.Fields) (h : Umaxp.wide x = false) :
    (umaxpV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Umaxp.wide x) ≤ 64 := by rw [h]; decide
  unfold umaxpV
  cases Umaxp.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem umaxpV_lane (v : Bank) (x : Umaxp.Fields) {l : Layout (Umaxp.wide x)}
    (ok : Umaxp.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    let both := MaxPair.concat (sliceV v (Umaxp.src x) (Umaxp.wide x)) (sliceV v (Umaxp.srcM x) (Umaxp.wide x))
    (umaxpV v x).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (max (extendedLane true (both.extractLsb' (2 * i * l.bits) l.bits))
        (extendedLane true (both.extractLsb' ((2 * i + 1) * l.bits) l.bits))) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [umaxpV, ok, packedLane l _ i lt, MaxPair.pairLane, MaxPair.pairChoice,
    MaxPair.pairArgs, elem _ _ pos, Bool.false_eq_true, ↓reduceIte]

def uminpV (v : Bank) (x : Uminp.Fields) : BitVec 128 :=
  match Uminp.geometry x with
  | none => 0
  | some l => (packed l (MaxPair.pairLane l true true (MaxPair.concat (sliceV v (Uminp.src x) (Uminp.wide x)) (sliceV v (Uminp.srcM x) (Uminp.wide x))))).zeroExtend 128

theorem uminp_program (x : Uminp.Fields) {l : Layout (Uminp.wide x)}
    (ok : Uminp.geometry x = some l) :
    Uminp.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4825,4826,4827,4828] x.rd.toFin
      (MaxPair.pairValue l true true (Uminp.src x) (Uminp.srcM x)) := by
  simp only [Uminp.exec, PairSpec.exec, ok]
  rfl

theorem uminpV_value (s : State) (x : Uminp.Fields) {l : Layout (Uminp.wide x)}
    (ok : Uminp.geometry x = some l) :
    (MaxPair.pairValue l true true (Uminp.src x) (Uminp.srcM x) s.regs).zeroExtend 128 = uminpV (bank s) x := by
  simp only [uminpV, ok, MaxPair.pairValue, readSlice]

theorem uminpV_high (v : Bank) (x : Uminp.Fields) (h : Uminp.wide x = false) :
    (uminpV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Uminp.wide x) ≤ 64 := by rw [h]; decide
  unfold uminpV
  cases Uminp.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem uminpV_lane (v : Bank) (x : Uminp.Fields) {l : Layout (Uminp.wide x)}
    (ok : Uminp.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    let both := MaxPair.concat (sliceV v (Uminp.src x) (Uminp.wide x)) (sliceV v (Uminp.srcM x) (Uminp.wide x))
    (uminpV v x).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (min (extendedLane true (both.extractLsb' (2 * i * l.bits) l.bits))
        (extendedLane true (both.extractLsb' ((2 * i + 1) * l.bits) l.bits))) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [uminpV, ok, packedLane l _ i lt, MaxPair.pairLane, MaxPair.pairChoice,
    MaxPair.pairArgs, elem _ _ pos, ↓reduceIte]

def smaxpV (v : Bank) (x : Smaxp.Fields) : BitVec 128 :=
  match Smaxp.geometry x with
  | none => 0
  | some l => (packed l (MaxPair.pairLane l false false (MaxPair.concat (sliceV v (Smaxp.src x) (Smaxp.wide x)) (sliceV v (Smaxp.srcM x) (Smaxp.wide x))))).zeroExtend 128

theorem smaxp_program (x : Smaxp.Fields) {l : Layout (Smaxp.wide x)}
    (ok : Smaxp.geometry x = some l) :
    Smaxp.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4825,4826,4827,4828] x.rd.toFin
      (MaxPair.pairValue l false false (Smaxp.src x) (Smaxp.srcM x)) := by
  simp only [Smaxp.exec, PairSpec.exec, ok]
  rfl

theorem smaxpV_value (s : State) (x : Smaxp.Fields) {l : Layout (Smaxp.wide x)}
    (ok : Smaxp.geometry x = some l) :
    (MaxPair.pairValue l false false (Smaxp.src x) (Smaxp.srcM x) s.regs).zeroExtend 128 = smaxpV (bank s) x := by
  simp only [smaxpV, ok, MaxPair.pairValue, readSlice]

theorem smaxpV_high (v : Bank) (x : Smaxp.Fields) (h : Smaxp.wide x = false) :
    (smaxpV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Smaxp.wide x) ≤ 64 := by rw [h]; decide
  unfold smaxpV
  cases Smaxp.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem smaxpV_lane (v : Bank) (x : Smaxp.Fields) {l : Layout (Smaxp.wide x)}
    (ok : Smaxp.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    let both := MaxPair.concat (sliceV v (Smaxp.src x) (Smaxp.wide x)) (sliceV v (Smaxp.srcM x) (Smaxp.wide x))
    (smaxpV v x).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (max (extendedLane false (both.extractLsb' (2 * i * l.bits) l.bits))
        (extendedLane false (both.extractLsb' ((2 * i + 1) * l.bits) l.bits))) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [smaxpV, ok, packedLane l _ i lt, MaxPair.pairLane, MaxPair.pairChoice,
    MaxPair.pairArgs, elem _ _ pos, Bool.false_eq_true, ↓reduceIte]

def sminpV (v : Bank) (x : Sminp.Fields) : BitVec 128 :=
  match Sminp.geometry x with
  | none => 0
  | some l => (packed l (MaxPair.pairLane l true false (MaxPair.concat (sliceV v (Sminp.src x) (Sminp.wide x)) (sliceV v (Sminp.srcM x) (Sminp.wide x))))).zeroExtend 128

theorem sminp_program (x : Sminp.Fields) {l : Layout (Sminp.wide x)}
    (ok : Sminp.geometry x = some l) :
    Sminp.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4825,4826,4827,4828] x.rd.toFin
      (MaxPair.pairValue l true false (Sminp.src x) (Sminp.srcM x)) := by
  simp only [Sminp.exec, PairSpec.exec, ok]
  rfl

theorem sminpV_value (s : State) (x : Sminp.Fields) {l : Layout (Sminp.wide x)}
    (ok : Sminp.geometry x = some l) :
    (MaxPair.pairValue l true false (Sminp.src x) (Sminp.srcM x) s.regs).zeroExtend 128 = sminpV (bank s) x := by
  simp only [sminpV, ok, MaxPair.pairValue, readSlice]

theorem sminpV_high (v : Bank) (x : Sminp.Fields) (h : Sminp.wide x = false) :
    (sminpV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Sminp.wide x) ≤ 64 := by rw [h]; decide
  unfold sminpV
  cases Sminp.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem sminpV_lane (v : Bank) (x : Sminp.Fields) {l : Layout (Sminp.wide x)}
    (ok : Sminp.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    let both := MaxPair.concat (sliceV v (Sminp.src x) (Sminp.wide x)) (sliceV v (Sminp.srcM x) (Sminp.wide x))
    (sminpV v x).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (min (extendedLane false (both.extractLsb' (2 * i * l.bits) l.bits))
        (extendedLane false (both.extractLsb' ((2 * i + 1) * l.bits) l.bits))) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [sminpV, ok, packedLane l _ i lt, MaxPair.pairLane, MaxPair.pairChoice,
    MaxPair.pairArgs, elem _ _ pos, ↓reduceIte]

def uaddlvV (v : Bank) (x : Uaddlv.Fields) : BitVec 128 :=
  match Uaddlv.geometry x with
  | none => 0
  | some l => (lowBits (2 * l.bits) (wideSum l true (sliceV v (Uaddlv.src x) (Uaddlv.wide x)))).zeroExtend 128

theorem uaddlv_program (x : Uaddlv.Fields) {l : Layout (Uaddlv.wide x)}
    (ok : Uaddlv.geometry x = some l) :
    Uaddlv.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [] x.rd.toFin
      (longReduceValue l true (Uaddlv.src x)) := by
  simp only [Uaddlv.exec, PairSpec.exec, ok]
  rfl

theorem uaddlvV_value (s : State) (x : Uaddlv.Fields) {l : Layout (Uaddlv.wide x)}
    (ok : Uaddlv.geometry x = some l) :
    (longReduceValue l true (Uaddlv.src x) s.regs).zeroExtend 128 = uaddlvV (bank s) x := by
  simp only [uaddlvV, ok, longReduceValue, readSlice]

theorem uaddlvV_lane (v : Bank) (x : Uaddlv.Fields) {l : Layout (Uaddlv.wide x)}
    (ok : Uaddlv.geometry x = some l) :
    (uaddlvV v x).extractLsb' 0 (2 * l.bits) = lowBits (2 * l.bits) (wideSum l true (sliceV v (Uaddlv.src x) (Uaddlv.wide x))) := by
  simp only [uaddlvV, ok]
  exact lowResult _ (reduceSize (q := Uaddlv.wide x) (sz := x.size) ok)

theorem uaddlvV_high (v : Bank) (x : Uaddlv.Fields) :
    (uaddlvV v x).extractLsb' 64 64 = 0 := by
  unfold uaddlvV
  cases ok : Uaddlv.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ (reduceSize (q := Uaddlv.wide x) (sz := x.size) ok)

def saddlvV (v : Bank) (x : Saddlv.Fields) : BitVec 128 :=
  match Saddlv.geometry x with
  | none => 0
  | some l => (lowBits (2 * l.bits) (wideSum l false (sliceV v (Saddlv.src x) (Saddlv.wide x)))).zeroExtend 128

theorem saddlv_program (x : Saddlv.Fields) {l : Layout (Saddlv.wide x)}
    (ok : Saddlv.geometry x = some l) :
    Saddlv.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [] x.rd.toFin
      (longReduceValue l false (Saddlv.src x)) := by
  simp only [Saddlv.exec, PairSpec.exec, ok]
  rfl

theorem saddlvV_value (s : State) (x : Saddlv.Fields) {l : Layout (Saddlv.wide x)}
    (ok : Saddlv.geometry x = some l) :
    (longReduceValue l false (Saddlv.src x) s.regs).zeroExtend 128 = saddlvV (bank s) x := by
  simp only [saddlvV, ok, longReduceValue, readSlice]

theorem saddlvV_lane (v : Bank) (x : Saddlv.Fields) {l : Layout (Saddlv.wide x)}
    (ok : Saddlv.geometry x = some l) :
    (saddlvV v x).extractLsb' 0 (2 * l.bits) = lowBits (2 * l.bits) (wideSum l false (sliceV v (Saddlv.src x) (Saddlv.wide x))) := by
  simp only [saddlvV, ok]
  exact lowResult _ (reduceSize (q := Saddlv.wide x) (sz := x.size) ok)

theorem saddlvV_high (v : Bank) (x : Saddlv.Fields) :
    (saddlvV v x).extractLsb' 64 64 = 0 := by
  unfold saddlvV
  cases ok : Saddlv.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ (reduceSize (q := Saddlv.wide x) (sz := x.size) ok)

def uaddlpV (v : Bank) (x : Uaddlp.Fields) : BitVec 128 :=
  match Uaddlp.geometry x with
  | none => 0
  | some l => (widenFold l false true (sliceV v (Uaddlp.src x) (Uaddlp.wide x)) 0).zeroExtend 128

theorem uaddlp_program (x : Uaddlp.Fields) {l : Layout (Uaddlp.wide x)}
    (ok : Uaddlp.geometry x = some l) :
    Uaddlp.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4748,4749,4750,4751] x.rd.toFin
      (widenPairValue l false true (Uaddlp.dst x) (Uaddlp.src x)) := by
  simp only [Uaddlp.exec, PairSpec.exec, ok]
  rfl

theorem uaddlpV_value (s : State) (x : Uaddlp.Fields) {l : Layout (Uaddlp.wide x)}
    (ok : Uaddlp.geometry x = some l) :
    (widenPairValue l false true (Uaddlp.dst x) (Uaddlp.src x) s.regs).zeroExtend 128 = uaddlpV (bank s) x := by
  simp only [uaddlpV, ok, widenPairValue, Bool.false_eq_true, ↓reduceIte, readSlice]

theorem uaddlpV_high (v : Bank) (x : Uaddlp.Fields) (h : Uaddlp.wide x = false) :
    (uaddlpV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Uaddlp.wide x) ≤ 64 := by rw [h]; decide
  unfold uaddlpV
  cases Uaddlp.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem uaddlpV_lane (v : Bank) (x : Uaddlp.Fields) {l : Layout (Uaddlp.wide x)}
    (ok : Uaddlp.geometry x = some l) (i : Nat) (lt : i < l.pairs) :
    let a := (sliceV v (Uaddlp.src x) (Uaddlp.wide x))
    (uaddlpV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      lowBits (2 * l.bits) (↑(a.extractLsb' (2 * i * l.bits) l.bits).toNat +
        ↑(a.extractLsb' ((2 * i + 1) * l.bits) l.bits).toNat) := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  have total : l.pairs * (2 * l.bits) = dataSize (Uaddlp.wide x) := by
    clear ok
    generalize Uaddlp.wide x = q at l ⊢
    cases q <;> cases l <;> decide
  have fit := Nat.mul_le_mul_right (2 * l.bits) lt
  rw [Nat.succ_mul, total] at fit
  have le : dataSize (Uaddlp.wide x) ≤ 128 := by cases Uaddlp.wide x <;> decide
  simp only [uaddlpV, ok, widenFold]
  erw [extendLane _ _ fit le, unpack (widenLane l true (sliceV v (Uaddlp.src x) (Uaddlp.wide x))) (by omega) i _ lt fit]
  simp only [widenLane, widenInput, elem _ _ pos, extendedLane, ↓reduceIte]
  rfl

def mulEltV (v : Bank) (x : MulElement.Fields) : BitVec 128 :=
  match MulElement.selected x with
  | none => 0
  | some l => (packed l.layout (IndexedMultiply.product (Shape.vector l.layout) (sliceV v (MulElement.src x) (MulElement.wide x)) (↑(element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits).toNat))).zeroExtend 128

theorem mulElt_program (x : MulElement.Fields) {l : IndexedMultiplyAccumulate.Selection (MulElement.wide x)}
    (ok : MulElement.selected x = some l) :
    MulElement.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4668,4669,4670] x.rd.toFin
      (IndexedMultiply.value (Shape.vector l.layout) l.source (MulElement.src x)) := by
  simp only [MulElement.exec, IndexedMultiplyForms.execFor, ok]
  rfl

theorem mulEltV_value (s : State) (x : MulElement.Fields) {l : IndexedMultiplyAccumulate.Selection (MulElement.wide x)}
    (ok : MulElement.selected x = some l) :
    (IndexedMultiply.value (Shape.vector l.layout) l.source (MulElement.src x) s.regs).zeroExtend 128 = mulEltV (bank s) x := by
  simp only [mulEltV, ok, IndexedMultiply.value, IndexedMultiply.sourceValue, readSlice, Shape.packed, packed, Shape.lanes, Shape.bits]

theorem mulEltV_high (v : Bank) (x : MulElement.Fields) (h : MulElement.wide x = false) :
    (mulEltV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (MulElement.wide x) ≤ 64 := by rw [h]; decide
  unfold mulEltV
  cases MulElement.selected x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem mulEltV_lane (v : Bank) (x : MulElement.Fields) {l : IndexedMultiplyAccumulate.Selection (MulElement.wide x)}
    (ok : MulElement.selected x = some l)
    (i : Nat) (lt : i < l.layout.lanes) :
    (mulEltV v x).extractLsb' (i * l.layout.bits) l.layout.bits =
      lowBits l.layout.bits
        (↑((sliceV v (MulElement.src x) (MulElement.wide x)).extractLsb' (i * l.layout.bits) l.layout.bits).toNat *
         ↑((sliceV v l.source.register l.source.wide).extractLsb' (l.source.index * l.layout.bits) l.layout.bits).toNat) := by
  have pos : 0 < l.layout.bits := (dims (.vector l.layout)).1
  simp only [mulEltV, ok]
  erw [packedLane l.layout _ i lt]
  simp only [IndexedMultiply.product, Shape.bits, elem _ _ pos] <;> rfl

def mlaEltV (v : Bank) (x : MlaElement.Fields) : BitVec 128 :=
  match MlaElement.selected x with
  | none => 0
  | some l => (packed l.layout (IndexedMultiplyAccumulate.lane (Shape.vector l.layout) false (sliceV v (MlaElement.src x) (MlaElement.wide x)) (↑(element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits).toNat) (sliceV v (MlaElement.dst x) (MlaElement.wide x)))).zeroExtend 128

theorem mlaElt_program (x : MlaElement.Fields) {l : IndexedMultiplyAccumulate.Selection (MlaElement.wide x)}
    (ok : MlaElement.selected x = some l) :
    MlaElement.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4651,4652,4653] x.rd.toFin
      (IndexedMultiplyAccumulate.value (Shape.vector l.layout) l.source false (MlaElement.dst x) (MlaElement.src x)) := by
  simp only [MlaElement.exec, IndexedMultiplyAccumulateForms.execFor, ok]
  rfl

theorem mlaEltV_value (s : State) (x : MlaElement.Fields) {l : IndexedMultiplyAccumulate.Selection (MlaElement.wide x)}
    (ok : MlaElement.selected x = some l) :
    (IndexedMultiplyAccumulate.value (Shape.vector l.layout) l.source false (MlaElement.dst x) (MlaElement.src x) s.regs).zeroExtend 128 = mlaEltV (bank s) x := by
  simp only [mlaEltV, ok, IndexedMultiplyAccumulate.value, IndexedMultiplyAccumulate.sourceValue, readSlice, Shape.packed, packed, Shape.lanes, Shape.bits]

theorem mlaEltV_high (v : Bank) (x : MlaElement.Fields) (h : MlaElement.wide x = false) :
    (mlaEltV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (MlaElement.wide x) ≤ 64 := by rw [h]; decide
  unfold mlaEltV
  cases MlaElement.selected x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem mlaEltV_lane (v : Bank) (x : MlaElement.Fields) {l : IndexedMultiplyAccumulate.Selection (MlaElement.wide x)}
    (ok : MlaElement.selected x = some l)
    (i : Nat) (lt : i < l.layout.lanes) :
    (mlaEltV v x).extractLsb' (i * l.layout.bits) l.layout.bits =
      (sliceV v (MlaElement.dst x) (MlaElement.wide x)).extractLsb' (i * l.layout.bits) l.layout.bits + lowBits l.layout.bits
        (↑((sliceV v (MlaElement.src x) (MlaElement.wide x)).extractLsb' (i * l.layout.bits) l.layout.bits).toNat *
         ↑((sliceV v l.source.register l.source.wide).extractLsb' (l.source.index * l.layout.bits) l.layout.bits).toNat) := by
  have pos : 0 < l.layout.bits := (dims (.vector l.layout)).1
  simp only [mlaEltV, ok]
  erw [packedLane l.layout _ i lt]
  simp only [IndexedMultiplyAccumulate.lane, Bool.false_eq_true, ↓reduceIte, IndexedMultiplyAccumulate.product, Shape.bits, elem _ _ pos] <;> rfl

def mlsEltV (v : Bank) (x : MlsElement.Fields) : BitVec 128 :=
  match MlsElement.selected x with
  | none => 0
  | some l => (packed l.layout (IndexedMultiplyAccumulate.lane (Shape.vector l.layout) true (sliceV v (MlsElement.src x) (MlsElement.wide x)) (↑(element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits).toNat) (sliceV v (MlsElement.dst x) (MlsElement.wide x)))).zeroExtend 128

theorem mlsElt_program (x : MlsElement.Fields) {l : IndexedMultiplyAccumulate.Selection (MlsElement.wide x)}
    (ok : MlsElement.selected x = some l) :
    MlsElement.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4651,4652,4653] x.rd.toFin
      (IndexedMultiplyAccumulate.value (Shape.vector l.layout) l.source true (MlsElement.dst x) (MlsElement.src x)) := by
  simp only [MlsElement.exec, IndexedMultiplyAccumulateForms.execFor, ok]
  rfl

theorem mlsEltV_value (s : State) (x : MlsElement.Fields) {l : IndexedMultiplyAccumulate.Selection (MlsElement.wide x)}
    (ok : MlsElement.selected x = some l) :
    (IndexedMultiplyAccumulate.value (Shape.vector l.layout) l.source true (MlsElement.dst x) (MlsElement.src x) s.regs).zeroExtend 128 = mlsEltV (bank s) x := by
  simp only [mlsEltV, ok, IndexedMultiplyAccumulate.value, IndexedMultiplyAccumulate.sourceValue, readSlice, Shape.packed, packed, Shape.lanes, Shape.bits]

theorem mlsEltV_high (v : Bank) (x : MlsElement.Fields) (h : MlsElement.wide x = false) :
    (mlsEltV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (MlsElement.wide x) ≤ 64 := by rw [h]; decide
  unfold mlsEltV
  cases MlsElement.selected x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

theorem mlsEltV_lane (v : Bank) (x : MlsElement.Fields) {l : IndexedMultiplyAccumulate.Selection (MlsElement.wide x)}
    (ok : MlsElement.selected x = some l)
    (i : Nat) (lt : i < l.layout.lanes) :
    (mlsEltV v x).extractLsb' (i * l.layout.bits) l.layout.bits =
      (sliceV v (MlsElement.dst x) (MlsElement.wide x)).extractLsb' (i * l.layout.bits) l.layout.bits - lowBits l.layout.bits
        (↑((sliceV v (MlsElement.src x) (MlsElement.wide x)).extractLsb' (i * l.layout.bits) l.layout.bits).toNat *
         ↑((sliceV v l.source.register l.source.wide).extractLsb' (l.source.index * l.layout.bits) l.layout.bits).toNat) := by
  have pos : 0 < l.layout.bits := (dims (.vector l.layout)).1
  simp only [mlsEltV, ok]
  erw [packedLane l.layout _ i lt]
  simp only [IndexedMultiplyAccumulate.lane, ↓reduceIte, IndexedMultiplyAccumulate.product, Shape.bits, elem _ _ pos] <;> rfl

def umullEltV (v : Bank) (x : UmullElement.Fields) : BitVec 128 :=
  match UmullElement.selected x with
  | none => 0
  | some l => (IndexedMultiplyLong.result l.layout none true (sourceHalf v (UmullElement.wide x) (UmullElement.src x)) (extendedLane true (element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits)) 0).zeroExtend 128

theorem umullElt_program (x : UmullElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : UmullElement.selected x = some l) :
    UmullElement.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (IndexedMultiplyLongForms.draws none) x.rd.toFin
      (IndexedMultiplyLong.value l.layout l.source none true (UmullElement.wide x) (UmullElement.dst x) (UmullElement.src x)) := by
  simp only [UmullElement.exec, IndexedMultiplyLongForms.execFor, ok]
  rfl

theorem umullEltV_value (s : State) (x : UmullElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : UmullElement.selected x = some l) :
    (IndexedMultiplyLong.value l.layout l.source none true (UmullElement.wide x) (UmullElement.dst x) (UmullElement.src x) s.regs).zeroExtend 128 = umullEltV (bank s) x := by
  simp only [umullEltV, ok, IndexedMultiplyLong.value, readPart, readSlice]

theorem umullEltV_lane (v : Bank) (x : UmullElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : UmullElement.selected x = some l)
    (i : Nat) (lt : i < l.layout.lanes) :
    (umullEltV v x).extractLsb' (i * (2 * l.layout.bits)) (2 * l.layout.bits) =
      lowBits (2 * l.layout.bits)
        (extendedLane true ((sourceHalf v (UmullElement.wide x) (UmullElement.src x)).extractLsb' (i * l.layout.bits) l.layout.bits) *
         extendedLane true ((sliceV v l.source.register l.source.wide).extractLsb' (l.source.index * l.layout.bits) l.layout.bits)) := by
  have pos : 0 < l.layout.bits := (dims (.vector l.layout)).1
  simp only [umullEltV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, IndexedMultiplyLong.result]
  rw [longLane l.layout (IndexedMultiplyLong.lane l.layout none true (sourceHalf v (UmullElement.wide x) (UmullElement.src x)) (extendedLane true (element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits)) 0) i lt]
  simp only [IndexedMultiplyLong.lane, IndexedMultiplyLong.product, MultiplyLongVector.operand,
     elem _ _ pos]

def smullEltV (v : Bank) (x : SmullElement.Fields) : BitVec 128 :=
  match SmullElement.selected x with
  | none => 0
  | some l => (IndexedMultiplyLong.result l.layout none false (sourceHalf v (SmullElement.wide x) (SmullElement.src x)) (extendedLane false (element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits)) 0).zeroExtend 128

theorem smullElt_program (x : SmullElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : SmullElement.selected x = some l) :
    SmullElement.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (IndexedMultiplyLongForms.draws none) x.rd.toFin
      (IndexedMultiplyLong.value l.layout l.source none false (SmullElement.wide x) (SmullElement.dst x) (SmullElement.src x)) := by
  simp only [SmullElement.exec, IndexedMultiplyLongForms.execFor, ok]
  rfl

theorem smullEltV_value (s : State) (x : SmullElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : SmullElement.selected x = some l) :
    (IndexedMultiplyLong.value l.layout l.source none false (SmullElement.wide x) (SmullElement.dst x) (SmullElement.src x) s.regs).zeroExtend 128 = smullEltV (bank s) x := by
  simp only [smullEltV, ok, IndexedMultiplyLong.value, readPart, readSlice]

theorem smullEltV_lane (v : Bank) (x : SmullElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : SmullElement.selected x = some l)
    (i : Nat) (lt : i < l.layout.lanes) :
    (smullEltV v x).extractLsb' (i * (2 * l.layout.bits)) (2 * l.layout.bits) =
      lowBits (2 * l.layout.bits)
        (extendedLane false ((sourceHalf v (SmullElement.wide x) (SmullElement.src x)).extractLsb' (i * l.layout.bits) l.layout.bits) *
         extendedLane false ((sliceV v l.source.register l.source.wide).extractLsb' (l.source.index * l.layout.bits) l.layout.bits)) := by
  have pos : 0 < l.layout.bits := (dims (.vector l.layout)).1
  simp only [smullEltV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, IndexedMultiplyLong.result]
  rw [longLane l.layout (IndexedMultiplyLong.lane l.layout none false (sourceHalf v (SmullElement.wide x) (SmullElement.src x)) (extendedLane false (element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits)) 0) i lt]
  simp only [IndexedMultiplyLong.lane, IndexedMultiplyLong.product, MultiplyLongVector.operand,
     elem _ _ pos]

def umlalEltV (v : Bank) (x : UmlalElement.Fields) : BitVec 128 :=
  match UmlalElement.selected x with
  | none => 0
  | some l => (IndexedMultiplyLong.result l.layout (some false) true (sourceHalf v (UmlalElement.wide x) (UmlalElement.src x)) (extendedLane true (element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits)) (v (UmlalElement.dst x))).zeroExtend 128

theorem umlalElt_program (x : UmlalElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : UmlalElement.selected x = some l) :
    UmlalElement.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (IndexedMultiplyLongForms.draws (some false)) x.rd.toFin
      (IndexedMultiplyLong.value l.layout l.source (some false) true (UmlalElement.wide x) (UmlalElement.dst x) (UmlalElement.src x)) := by
  simp only [UmlalElement.exec, IndexedMultiplyLongForms.execFor, ok]
  rfl

theorem umlalEltV_value (s : State) (x : UmlalElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : UmlalElement.selected x = some l) :
    (IndexedMultiplyLong.value l.layout l.source (some false) true (UmlalElement.wide x) (UmlalElement.dst x) (UmlalElement.src x) s.regs).zeroExtend 128 = umlalEltV (bank s) x := by
  simp only [umlalEltV, ok, IndexedMultiplyLong.value, readPart, readSlice, readQ]

theorem umlalEltV_lane (v : Bank) (x : UmlalElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : UmlalElement.selected x = some l)
    (i : Nat) (lt : i < l.layout.lanes) :
    (umlalEltV v x).extractLsb' (i * (2 * l.layout.bits)) (2 * l.layout.bits) =
      (v (UmlalElement.dst x)).extractLsb' (i * (2 * l.layout.bits)) (2 * l.layout.bits) + lowBits (2 * l.layout.bits)
        (extendedLane true ((sourceHalf v (UmlalElement.wide x) (UmlalElement.src x)).extractLsb' (i * l.layout.bits) l.layout.bits) *
         extendedLane true ((sliceV v l.source.register l.source.wide).extractLsb' (l.source.index * l.layout.bits) l.layout.bits)) := by
  have pos : 0 < l.layout.bits := (dims (.vector l.layout)).1
  simp only [umlalEltV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, IndexedMultiplyLong.result]
  rw [longLane l.layout (IndexedMultiplyLong.lane l.layout (some false) true (sourceHalf v (UmlalElement.wide x) (UmlalElement.src x)) (extendedLane true (element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits)) (v (UmlalElement.dst x))) i lt]
  simp only [IndexedMultiplyLong.lane, IndexedMultiplyLong.product, MultiplyLongVector.operand,
    MultiplyLongAccumulateVector.accumulate, Bool.false_eq_true, ↓reduceIte, elem _ _ (show 0 < 2 * l.layout.bits by omega), elem _ _ pos]

def smlalEltV (v : Bank) (x : SmlalElement.Fields) : BitVec 128 :=
  match SmlalElement.selected x with
  | none => 0
  | some l => (IndexedMultiplyLong.result l.layout (some false) false (sourceHalf v (SmlalElement.wide x) (SmlalElement.src x)) (extendedLane false (element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits)) (v (SmlalElement.dst x))).zeroExtend 128

theorem smlalElt_program (x : SmlalElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : SmlalElement.selected x = some l) :
    SmlalElement.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (IndexedMultiplyLongForms.draws (some false)) x.rd.toFin
      (IndexedMultiplyLong.value l.layout l.source (some false) false (SmlalElement.wide x) (SmlalElement.dst x) (SmlalElement.src x)) := by
  simp only [SmlalElement.exec, IndexedMultiplyLongForms.execFor, ok]
  rfl

theorem smlalEltV_value (s : State) (x : SmlalElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : SmlalElement.selected x = some l) :
    (IndexedMultiplyLong.value l.layout l.source (some false) false (SmlalElement.wide x) (SmlalElement.dst x) (SmlalElement.src x) s.regs).zeroExtend 128 = smlalEltV (bank s) x := by
  simp only [smlalEltV, ok, IndexedMultiplyLong.value, readPart, readSlice, readQ]

theorem smlalEltV_lane (v : Bank) (x : SmlalElement.Fields) {l : IndexedMultiplyAccumulate.Selection false}
    (ok : SmlalElement.selected x = some l)
    (i : Nat) (lt : i < l.layout.lanes) :
    (smlalEltV v x).extractLsb' (i * (2 * l.layout.bits)) (2 * l.layout.bits) =
      (v (SmlalElement.dst x)).extractLsb' (i * (2 * l.layout.bits)) (2 * l.layout.bits) + lowBits (2 * l.layout.bits)
        (extendedLane false ((sourceHalf v (SmlalElement.wide x) (SmlalElement.src x)).extractLsb' (i * l.layout.bits) l.layout.bits) *
         extendedLane false ((sliceV v l.source.register l.source.wide).extractLsb' (l.source.index * l.layout.bits) l.layout.bits)) := by
  have pos : 0 < l.layout.bits := (dims (.vector l.layout)).1
  simp only [smlalEltV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, IndexedMultiplyLong.result]
  rw [longLane l.layout (IndexedMultiplyLong.lane l.layout (some false) false (sourceHalf v (SmlalElement.wide x) (SmlalElement.src x)) (extendedLane false (element (sliceV v l.source.register l.source.wide) l.source.index l.layout.bits)) (v (SmlalElement.dst x))) i lt]
  simp only [IndexedMultiplyLong.lane, IndexedMultiplyLong.product, MultiplyLongVector.operand,
    MultiplyLongAccumulateVector.accumulate, Bool.false_eq_true, ↓reduceIte, elem _ _ (show 0 < 2 * l.layout.bits by omega), elem _ _ pos]

private theorem scalarRead (s : State) (i : Fin 32) :
    IsaWitness.Forms.Impl.SimdReg.readV i (width true false) s.regs = sliceV (bank s) i false :=
  readSlice s i false

def absDV (v : Bank) (x : AbsScalar.Fields) : BitVec 128 :=
  let wide := AbsScalar.wide x
  match AbsScalar.geometry x with
  | none => 0
  | some g =>
    (g.packed (unaryLane g false (sliceV v (AbsScalar.src x) wide))).zeroExtend 128

theorem absD_program (x : AbsScalar.Fields) (h : (AbsScalar.geometry x).isSome = true) :
    AbsScalar.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [3911,3912] x.rd.toFin (AbsScalar.result x) := by
  simp only [AbsScalar.exec, h, ↓reduceIte]
  rfl

theorem absDV_value (s : State) (x : AbsScalar.Fields) :
    (AbsScalar.result x s.regs).zeroExtend 128 = absDV (bank s) x := by
  cases h : AbsScalar.geometry x <;>
    simp [absDV, AbsScalar.result, h, unaryValue, AbsScalar.wide, scalarRead]

theorem absDV_lane (v : Bank) (f : AbsScalar.Fields) {g : Shape (width true (AbsScalar.wide f))}
    (ok : AbsScalar.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (absDV v f).extractLsb' (i * g.bits) g.bits =
      lowBits g.bits (↑((v f.rn.toFin).extractLsb' (i * g.bits) g.bits).toInt.natAbs) := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width true (AbsScalar.wide f) ≤ 128 := by
    cases AbsScalar.wide f <;> decide
  simp only [absDV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (AbsScalar.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  simp only [unaryLane, unaryInt, Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun a : BitVec g.bits => lowBits g.bits (↑a.toInt.natAbs)) (one f.rn.toFin)

theorem absDV_high (v : Bank) (x : AbsScalar.Fields) :
    (absDV v x).extractLsb' 64 64 = 0 := by
  have le : width true (AbsScalar.wide x) ≤ 64 := Nat.le_refl 64
  unfold absDV
  cases AbsScalar.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le


private theorem variableRead (s : State) (z : BitVec 2) (r : Fin 32) :
    IsaWitness.Forms.Impl.SimdReg.readV r (8 <<< z.toNat) s.regs =
      (bank s r).extractLsb' 0 (8 <<< z.toNat) := by
  have hs : z = 0#2 ∨ z = 1#2 ∨ z = 2#2 ∨ z = 3#2 :=
    (by decide : ∀ z : BitVec 2, z = 0#2 ∨ z = 1#2 ∨ z = 2#2 ∨ z = 3#2) z
  have slice (b : Nat) (h : b ≤ 128) : (bank s r).extractLsb' 0 b = (s.regs._Z[r]).extractLsb' 0 b := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [bank, hj, show j < 128 by omega]
  rw [slice _ (by rcases hs with rfl | rfl | rfl | rfl <;> decide)]
  rcases hs with rfl | rfl | rfl | rfl <;> rfl

private theorem variableWidth (z : BitVec 2) : 8 <<< z.toNat ≤ 64 :=
  (by decide : ∀ z : BitVec 2, 8 <<< z.toNat ≤ 64) z

def ushlDV (v : Bank) (x : UshlScalar.Fields) : BitVec 128 :=
  match UshlScalar.geometry x with
  | none => 0
  | some l => (SaturatingResult.pack l (VariableShift.lane l false false true
      ((v (UshlScalar.src x)).extractLsb' 0 (8 <<< x.size.toNat)) ((v (UshlScalar.rhs x)).extractLsb' 0 (8 <<< x.size.toNat)))).1.zeroExtend 128

theorem ushlD_program (x : UshlScalar.Fields) {l : SaturatingResult.LaneShape (8 <<< x.size.toNat)}
    (ok : UshlScalar.geometry x = some l) :
    UshlScalar.exec.prog x = SaturatingResult.prog (VariableShift.sites l false false true) x.rd.toFin
      (VariableShift.value l false false true (UshlScalar.src x) (UshlScalar.rhs x)) := by
  simp only [UshlScalar.exec, SaturatingResult.guardedExec, ok]
  rfl

theorem ushlDV_value (s : State) (x : UshlScalar.Fields) {l : SaturatingResult.LaneShape (8 <<< x.size.toNat)}
    (ok : UshlScalar.geometry x = some l) :
    (VariableShift.value l false false true (UshlScalar.src x) (UshlScalar.rhs x) s.regs).1.zeroExtend 128 = ushlDV (bank s) x := by
  simp only [ushlDV, ok, VariableShift.value, variableRead]

theorem ushlDV_lane (v : Bank) (x : UshlScalar.Fields) {l : SaturatingResult.LaneShape (8 <<< x.size.toNat)}
    (ok : UshlScalar.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    (ushlDV v x).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (VariableShift.shiftValue false
        (extendedLane true (((v (UshlScalar.src x)).extractLsb' 0 (8 <<< x.size.toNat)).extractLsb' (i * l.bits) l.bits))
        ((((v (UshlScalar.rhs x)).extractLsb' 0 (8 <<< x.size.toNat)).extractLsb' (i * l.bits) l.bits).extractLsb' 0 8).toInt) := by
  have fit := Nat.mul_le_mul_right l.bits lt
  rw [Nat.succ_mul, l.covers] at fit
  have le : (8 <<< x.size.toNat) ≤ 128 := Nat.le_trans (variableWidth x.size) (by decide)
  simp only [ushlDV, ok, SaturatingResult.pack]
  rw [extendLane _ _ fit le, unpack _ l.positive i _ lt fit]
  simp only [VariableShift.lane, Bool.false_eq_true, ↓reduceIte, VariableShift.input,
    VariableShift.arithmetic, elem _ _ l.positive]
  rfl

theorem ushlDV_high (v : Bank) (x : UshlScalar.Fields) :
    (ushlDV v x).extractLsb' 64 64 = 0 := by
  have le : (8 <<< x.size.toNat) ≤ 64 := variableWidth x.size
  unfold ushlDV
  cases UshlScalar.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def sshlDV (v : Bank) (x : SshlScalar.Fields) : BitVec 128 :=
  match SshlScalar.geometry x with
  | none => 0
  | some l => (SaturatingResult.pack l (VariableShift.lane l false false false
      ((v (SshlScalar.src x)).extractLsb' 0 (8 <<< x.size.toNat)) ((v (SshlScalar.rhs x)).extractLsb' 0 (8 <<< x.size.toNat)))).1.zeroExtend 128

theorem sshlD_program (x : SshlScalar.Fields) {l : SaturatingResult.LaneShape (8 <<< x.size.toNat)}
    (ok : SshlScalar.geometry x = some l) :
    SshlScalar.exec.prog x = SaturatingResult.prog (VariableShift.sites l false false false) x.rd.toFin
      (VariableShift.value l false false false (SshlScalar.src x) (SshlScalar.rhs x)) := by
  simp only [SshlScalar.exec, SaturatingResult.guardedExec, ok]
  rfl

theorem sshlDV_value (s : State) (x : SshlScalar.Fields) {l : SaturatingResult.LaneShape (8 <<< x.size.toNat)}
    (ok : SshlScalar.geometry x = some l) :
    (VariableShift.value l false false false (SshlScalar.src x) (SshlScalar.rhs x) s.regs).1.zeroExtend 128 = sshlDV (bank s) x := by
  simp only [sshlDV, ok, VariableShift.value, variableRead]

theorem sshlDV_lane (v : Bank) (x : SshlScalar.Fields) {l : SaturatingResult.LaneShape (8 <<< x.size.toNat)}
    (ok : SshlScalar.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    (sshlDV v x).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (VariableShift.shiftValue false
        (extendedLane false (((v (SshlScalar.src x)).extractLsb' 0 (8 <<< x.size.toNat)).extractLsb' (i * l.bits) l.bits))
        ((((v (SshlScalar.rhs x)).extractLsb' 0 (8 <<< x.size.toNat)).extractLsb' (i * l.bits) l.bits).extractLsb' 0 8).toInt) := by
  have fit := Nat.mul_le_mul_right l.bits lt
  rw [Nat.succ_mul, l.covers] at fit
  have le : (8 <<< x.size.toNat) ≤ 128 := Nat.le_trans (variableWidth x.size) (by decide)
  simp only [sshlDV, ok, SaturatingResult.pack]
  rw [extendLane _ _ fit le, unpack _ l.positive i _ lt fit]
  simp only [VariableShift.lane, Bool.false_eq_true, ↓reduceIte, VariableShift.input,
    VariableShift.arithmetic, elem _ _ l.positive]
  rfl

theorem sshlDV_high (v : Bank) (x : SshlScalar.Fields) :
    (sshlDV v x).extractLsb' 64 64 = 0 := by
  have le : (8 <<< x.size.toNat) ≤ 64 := variableWidth x.size
  unfold sshlDV
  cases SshlScalar.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le


end IsaWitness.Release.Export.TwoRunVectorRest
end

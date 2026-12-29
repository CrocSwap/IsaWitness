/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.ModelIface.Decode.Export.FormsStepSimd

/-! Vector comparisons of whole numbers (CMEQ, CMGT, CMGE, CMHI, CMHS, CMTST, CMLT, CMLE), and the larger or smaller number of each pair or of one register
(UMAX, UMIN, SMAX, SMIN, UMAXV, UMINV): which value each instruction writes, and that the model's program writes it. Facts about Arm alone. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunCompare
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.TwoRunSimdSteps
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
open TwoRunVectorLane
open VectorArithmetic VectorLogical
open IsaWitness.Forms.Impl.VectorLanes

private theorem packedLane {w : Nat} (g : Shape w) (d : Nat → BitVec g.bits)
    (le : w ≤ 128) (i : Nat) (lt : i < g.lanes) :
    ((g.packed d).zeroExtend 128).extractLsb' (i * g.bits) g.bits = d i := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  unfold Shape.packed
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]

private theorem getLane {wide : Bool} (g : Shape (dataSize wide)) (v : Bank)
    (r : Fin 32) (i : Nat) (lt : i < g.lanes) :
    element (sliceV v r wide) i g.bits = (v r).extractLsb' (i * g.bits) g.bits := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  exact (elem _ _ hb).trans (sliceLane (v r) _ fit)

private theorem layoutBound {w : Bool} (l : VectorPermute.Layout w) : l.bits ≤ 64 := by
  cases w <;> cases l <;> decide

def cmeqRegV (v : Bank) (f : CmeqReg.Fields) : BitVec 128 :=
  match CmeqReg.geometry f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (BitwiseLane (.vector l) false (sliceV v f.rn.toFin (CmeqReg.wide f))
      (sliceV v f.rm.toFin (CmeqReg.wide f)))).zeroExtend 128

theorem cmeqReg_program (f : CmeqReg.Fields) {l : VectorPermute.Layout (CmeqReg.wide f)}
    (ok : CmeqReg.geometry f = some l) :
    CmeqReg.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4043,4044,4045,4046] f.rd.toFin (bitwiseValue l false f.rn.toFin f.rm.toFin) := by
  simp only [CmeqReg.exec, PairSpec.exec, ok]
  rfl

theorem cmeqRegV_value (s : State) (f : CmeqReg.Fields) {l : VectorPermute.Layout (CmeqReg.wide f)}
    (ok : CmeqReg.geometry f = some l) :
    ((bitwiseValue l false f.rn.toFin f.rm.toFin) s.regs).zeroExtend 128 = cmeqRegV (bank s) f := by
  simp only [cmeqRegV, ok, bitwiseValue, bitwiseShapeValue, readSlice]

theorem cmeqRegV_lane (v : Bank) (f : CmeqReg.Fields) {l : VectorPermute.Layout (CmeqReg.wide f)}
    (ok : CmeqReg.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmeqRegV v f).extractLsb' (i * l.bits) l.bits =
      if (v f.rn.toFin).extractLsb' (i * l.bits) l.bits == (v f.rm.toFin).extractLsb' (i * l.bits) l.bits
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmeqReg.wide f) ≤ 128 := by cases CmeqReg.wide f <;> decide
  simp only [cmeqRegV, ok]
  have e := packedLane (.vector l) (BitwiseLane (.vector l) false (sliceV v f.rn.toFin (CmeqReg.wide f))
      (sliceV v f.rm.toFin (CmeqReg.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmeqReg.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmeqReg.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmeqRegV_high (v : Bank) (f : CmeqReg.Fields) (h : CmeqReg.wide f = false) :
    (cmeqRegV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmeqReg.wide f) ≤ 64 := by rw [h]; decide
  unfold cmeqRegV
  cases CmeqReg.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmeqZeroV (v : Bank) (f : CmeqZero.Fields) : BitVec 128 :=
  match CmeqZero.geometry f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (ZeroLane (.vector l) .CompareOp_EQ (sliceV v f.rn.toFin (CmeqZero.wide f)))).zeroExtend 128

theorem cmeqZero_program (f : CmeqZero.Fields) {l : VectorPermute.Layout (CmeqZero.wide f)}
    (ok : CmeqZero.geometry f = some l) :
    CmeqZero.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4032,4033,4034] f.rd.toFin (zeroValue l .CompareOp_EQ f.rn.toFin) := by
  simp only [CmeqZero.exec, PairSpec.exec, ok]
  rfl

theorem cmeqZeroV_value (s : State) (f : CmeqZero.Fields) {l : VectorPermute.Layout (CmeqZero.wide f)}
    (ok : CmeqZero.geometry f = some l) :
    ((zeroValue l .CompareOp_EQ f.rn.toFin) s.regs).zeroExtend 128 = cmeqZeroV (bank s) f := by
  simp only [cmeqZeroV, ok, zeroValue, zeroShapeValue, readSlice]

theorem cmeqZeroV_lane (v : Bank) (f : CmeqZero.Fields) {l : VectorPermute.Layout (CmeqZero.wide f)}
    (ok : CmeqZero.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmeqZeroV v f).extractLsb' (i * l.bits) l.bits =
      if testZero .CompareOp_EQ ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits).toInt
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmeqZero.wide f) ≤ 128 := by cases CmeqZero.wide f <;> decide
  simp only [cmeqZeroV, ok]
  have e := packedLane (.vector l) (ZeroLane (.vector l) .CompareOp_EQ (sliceV v f.rn.toFin (CmeqZero.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmeqZero.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmeqZero.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin]
  exact e

theorem cmeqZeroV_high (v : Bank) (f : CmeqZero.Fields) (h : CmeqZero.wide f = false) :
    (cmeqZeroV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmeqZero.wide f) ≤ 64 := by rw [h]; decide
  unfold cmeqZeroV
  cases CmeqZero.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmhiV (v : Bank) (f : Cmhi.Fields) : BitVec 128 :=
  match Cmhi.geometry f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (OrderedLane (.vector l) false true (sliceV v f.rn.toFin (Cmhi.wide f))
      (sliceV v f.rm.toFin (Cmhi.wide f)))).zeroExtend 128

theorem cmhi_program (f : Cmhi.Fields) {l : VectorPermute.Layout (Cmhi.wide f)}
    (ok : Cmhi.geometry f = some l) :
    Cmhi.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4047,4048,4049,4050] f.rd.toFin (orderedValue l false true f.rn.toFin f.rm.toFin) := by
  simp only [Cmhi.exec, PairSpec.exec, ok]
  rfl

theorem cmhiV_value (s : State) (f : Cmhi.Fields) {l : VectorPermute.Layout (Cmhi.wide f)}
    (ok : Cmhi.geometry f = some l) :
    ((orderedValue l false true f.rn.toFin f.rm.toFin) s.regs).zeroExtend 128 = cmhiV (bank s) f := by
  simp only [cmhiV, ok, orderedValue, orderedShapeValue, readSlice]

theorem cmhiV_lane (v : Bank) (f : Cmhi.Fields) {l : VectorPermute.Layout (Cmhi.wide f)}
    (ok : Cmhi.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmhiV v f).extractLsb' (i * l.bits) l.bits =
      if extendedLane true ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits) >b extendedLane true ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (Cmhi.wide f) ≤ 128 := by cases Cmhi.wide f <;> decide
  simp only [cmhiV, ok]
  have e := packedLane (.vector l) (OrderedLane (.vector l) false true (sliceV v f.rn.toFin (Cmhi.wide f))
      (sliceV v f.rm.toFin (Cmhi.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (Cmhi.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (Cmhi.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmhiV_high (v : Bank) (f : Cmhi.Fields) (h : Cmhi.wide f = false) :
    (cmhiV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (Cmhi.wide f) ≤ 64 := by rw [h]; decide
  unfold cmhiV
  cases Cmhi.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmhsV (v : Bank) (f : Cmhs.Fields) : BitVec 128 :=
  match Cmhs.geometry f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (OrderedLane (.vector l) true true (sliceV v f.rn.toFin (Cmhs.wide f))
      (sliceV v f.rm.toFin (Cmhs.wide f)))).zeroExtend 128

theorem cmhs_program (f : Cmhs.Fields) {l : VectorPermute.Layout (Cmhs.wide f)}
    (ok : Cmhs.geometry f = some l) :
    Cmhs.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4047,4048,4049,4050] f.rd.toFin (orderedValue l true true f.rn.toFin f.rm.toFin) := by
  simp only [Cmhs.exec, PairSpec.exec, ok]
  rfl

theorem cmhsV_value (s : State) (f : Cmhs.Fields) {l : VectorPermute.Layout (Cmhs.wide f)}
    (ok : Cmhs.geometry f = some l) :
    ((orderedValue l true true f.rn.toFin f.rm.toFin) s.regs).zeroExtend 128 = cmhsV (bank s) f := by
  simp only [cmhsV, ok, orderedValue, orderedShapeValue, readSlice]

theorem cmhsV_lane (v : Bank) (f : Cmhs.Fields) {l : VectorPermute.Layout (Cmhs.wide f)}
    (ok : Cmhs.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmhsV v f).extractLsb' (i * l.bits) l.bits =
      if extendedLane true ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits) ≥b extendedLane true ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (Cmhs.wide f) ≤ 128 := by cases Cmhs.wide f <;> decide
  simp only [cmhsV, ok]
  have e := packedLane (.vector l) (OrderedLane (.vector l) true true (sliceV v f.rn.toFin (Cmhs.wide f))
      (sliceV v f.rm.toFin (Cmhs.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (Cmhs.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (Cmhs.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmhsV_high (v : Bank) (f : Cmhs.Fields) (h : Cmhs.wide f = false) :
    (cmhsV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (Cmhs.wide f) ≤ 64 := by rw [h]; decide
  unfold cmhsV
  cases Cmhs.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmgtRegV (v : Bank) (f : CmgtReg.Fields) : BitVec 128 :=
  match CmgtReg.geometry f with
  | none => 0
  | some l =>
    (l.packed (OrderedLane l false false (sliceV v f.rn.toFin (CmgtReg.wide f))
      (sliceV v f.rm.toFin (CmgtReg.wide f)))).zeroExtend 128

theorem cmgtReg_program (f : CmgtReg.Fields) {l : Shape (width false (CmgtReg.wide f))}
    (ok : CmgtReg.geometry f = some l) :
    CmgtReg.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4047,4048,4049,4050] f.rd.toFin (CmgtReg.result f) := by
  have good : (CmgtReg.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmgtReg.exec, good, ↓reduceIte]
  rfl

theorem cmgtRegV_value (s : State) (f : CmgtReg.Fields) {l : Shape (width false (CmgtReg.wide f))}
    (ok : CmgtReg.geometry f = some l) :
    ((CmgtReg.result f) s.regs).zeroExtend 128 = cmgtRegV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width false (CmgtReg.wide f)) s.regs =
        sliceV (bank s) r (CmgtReg.wide f) := readSlice s r (CmgtReg.wide f)
  simp only [cmgtRegV, CmgtReg.result, ok, orderedShapeValue, read]
  rfl

theorem cmgtRegV_lane (v : Bank) (f : CmgtReg.Fields) {l : Shape (width false (CmgtReg.wide f))}
    (ok : CmgtReg.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmgtRegV v f).extractLsb' (i * l.bits) l.bits =
      if extendedLane false ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits) >b extendedLane false ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmgtReg.wide f) ≤ 128 := by cases CmgtReg.wide f <;> decide
  simp only [cmgtRegV, ok]
  have e := packedLane l (OrderedLane l false false (sliceV v f.rn.toFin (CmgtReg.wide f))
      (sliceV v f.rm.toFin (CmgtReg.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmgtReg.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmgtReg.wide f)) l v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmgtRegV_high (v : Bank) (f : CmgtReg.Fields) (h : CmgtReg.wide f = false) :
    (cmgtRegV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmgtReg.wide f) ≤ 64 := by rw [h]; decide
  unfold cmgtRegV
  cases CmgtReg.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmgeRegV (v : Bank) (f : CmgeReg.Fields) : BitVec 128 :=
  match CmgeReg.geometry f with
  | none => 0
  | some l =>
    (l.packed (OrderedLane l true false (sliceV v f.rn.toFin (CmgeReg.wide f))
      (sliceV v f.rm.toFin (CmgeReg.wide f)))).zeroExtend 128

theorem cmgeReg_program (f : CmgeReg.Fields) {l : Shape (width false (CmgeReg.wide f))}
    (ok : CmgeReg.geometry f = some l) :
    CmgeReg.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4047,4048,4049,4050] f.rd.toFin (CmgeReg.result f) := by
  have good : (CmgeReg.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmgeReg.exec, good, ↓reduceIte]
  rfl

theorem cmgeRegV_value (s : State) (f : CmgeReg.Fields) {l : Shape (width false (CmgeReg.wide f))}
    (ok : CmgeReg.geometry f = some l) :
    ((CmgeReg.result f) s.regs).zeroExtend 128 = cmgeRegV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width false (CmgeReg.wide f)) s.regs =
        sliceV (bank s) r (CmgeReg.wide f) := readSlice s r (CmgeReg.wide f)
  simp only [cmgeRegV, CmgeReg.result, ok, orderedShapeValue, read]
  rfl

theorem cmgeRegV_lane (v : Bank) (f : CmgeReg.Fields) {l : Shape (width false (CmgeReg.wide f))}
    (ok : CmgeReg.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmgeRegV v f).extractLsb' (i * l.bits) l.bits =
      if extendedLane false ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits) ≥b extendedLane false ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmgeReg.wide f) ≤ 128 := by cases CmgeReg.wide f <;> decide
  simp only [cmgeRegV, ok]
  have e := packedLane l (OrderedLane l true false (sliceV v f.rn.toFin (CmgeReg.wide f))
      (sliceV v f.rm.toFin (CmgeReg.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmgeReg.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmgeReg.wide f)) l v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmgeRegV_high (v : Bank) (f : CmgeReg.Fields) (h : CmgeReg.wide f = false) :
    (cmgeRegV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmgeReg.wide f) ≤ 64 := by rw [h]; decide
  unfold cmgeRegV
  cases CmgeReg.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmgtZeroV (v : Bank) (f : CmgtZero.Fields) : BitVec 128 :=
  match CmgtZero.geometry f with
  | none => 0
  | some l =>
    (l.packed (ZeroLane l .CompareOp_GT (sliceV v f.rn.toFin (CmgtZero.wide f)))).zeroExtend 128

theorem cmgtZero_program (f : CmgtZero.Fields) {l : Shape (width false (CmgtZero.wide f))}
    (ok : CmgtZero.geometry f = some l) :
    CmgtZero.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4032,4033,4034] f.rd.toFin (CmgtZero.result f) := by
  have good : (CmgtZero.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmgtZero.exec, good, ↓reduceIte]
  rfl

theorem cmgtZeroV_value (s : State) (f : CmgtZero.Fields) {l : Shape (width false (CmgtZero.wide f))}
    (ok : CmgtZero.geometry f = some l) :
    ((CmgtZero.result f) s.regs).zeroExtend 128 = cmgtZeroV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width false (CmgtZero.wide f)) s.regs =
        sliceV (bank s) r (CmgtZero.wide f) := readSlice s r (CmgtZero.wide f)
  simp only [cmgtZeroV, CmgtZero.result, ok, zeroShapeValue, read]
  rfl

theorem cmgtZeroV_lane (v : Bank) (f : CmgtZero.Fields) {l : Shape (width false (CmgtZero.wide f))}
    (ok : CmgtZero.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmgtZeroV v f).extractLsb' (i * l.bits) l.bits =
      if testZero .CompareOp_GT ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits).toInt
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmgtZero.wide f) ≤ 128 := by cases CmgtZero.wide f <;> decide
  simp only [cmgtZeroV, ok]
  have e := packedLane l (ZeroLane l .CompareOp_GT (sliceV v f.rn.toFin (CmgtZero.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmgtZero.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmgtZero.wide f)) l v r i lt
  rw [← one f.rn.toFin]
  exact e

theorem cmgtZeroV_high (v : Bank) (f : CmgtZero.Fields) (h : CmgtZero.wide f = false) :
    (cmgtZeroV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmgtZero.wide f) ≤ 64 := by rw [h]; decide
  unfold cmgtZeroV
  cases CmgtZero.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmgeZeroV (v : Bank) (f : CmgeZero.Fields) : BitVec 128 :=
  match CmgeZero.geometry f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (ZeroLane (.vector l) .CompareOp_GE (sliceV v f.rn.toFin (CmgeZero.wide f)))).zeroExtend 128

theorem cmgeZero_program (f : CmgeZero.Fields) {l : VectorPermute.Layout (CmgeZero.wide f)}
    (ok : CmgeZero.geometry f = some l) :
    CmgeZero.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4032,4033,4034] f.rd.toFin (zeroValue l .CompareOp_GE f.rn.toFin) := by
  simp only [CmgeZero.exec, PairSpec.exec, ok]
  rfl

theorem cmgeZeroV_value (s : State) (f : CmgeZero.Fields) {l : VectorPermute.Layout (CmgeZero.wide f)}
    (ok : CmgeZero.geometry f = some l) :
    ((zeroValue l .CompareOp_GE f.rn.toFin) s.regs).zeroExtend 128 = cmgeZeroV (bank s) f := by
  simp only [cmgeZeroV, ok, zeroValue, zeroShapeValue, readSlice]

theorem cmgeZeroV_lane (v : Bank) (f : CmgeZero.Fields) {l : VectorPermute.Layout (CmgeZero.wide f)}
    (ok : CmgeZero.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmgeZeroV v f).extractLsb' (i * l.bits) l.bits =
      if testZero .CompareOp_GE ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits).toInt
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmgeZero.wide f) ≤ 128 := by cases CmgeZero.wide f <;> decide
  simp only [cmgeZeroV, ok]
  have e := packedLane (.vector l) (ZeroLane (.vector l) .CompareOp_GE (sliceV v f.rn.toFin (CmgeZero.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmgeZero.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmgeZero.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin]
  exact e

theorem cmgeZeroV_high (v : Bank) (f : CmgeZero.Fields) (h : CmgeZero.wide f = false) :
    (cmgeZeroV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmgeZero.wide f) ≤ 64 := by rw [h]; decide
  unfold cmgeZeroV
  cases CmgeZero.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmtstV (v : Bank) (f : Cmtst.Fields) : BitVec 128 :=
  match Cmtst.geometry f with
  | none => 0
  | some l =>
    (l.packed (BitwiseLane l true (sliceV v f.rn.toFin (Cmtst.wide f))
      (sliceV v f.rm.toFin (Cmtst.wide f)))).zeroExtend 128

theorem cmtst_program (f : Cmtst.Fields) {l : Shape (width false (Cmtst.wide f))}
    (ok : Cmtst.geometry f = some l) :
    Cmtst.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4043,4044,4045,4046] f.rd.toFin (Cmtst.result f) := by
  have good : (Cmtst.geometry f).isSome = true := by rw [ok]; rfl
  simp only [Cmtst.exec, good, ↓reduceIte]
  rfl

theorem cmtstV_value (s : State) (f : Cmtst.Fields) {l : Shape (width false (Cmtst.wide f))}
    (ok : Cmtst.geometry f = some l) :
    ((Cmtst.result f) s.regs).zeroExtend 128 = cmtstV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width false (Cmtst.wide f)) s.regs =
        sliceV (bank s) r (Cmtst.wide f) := readSlice s r (Cmtst.wide f)
  simp only [cmtstV, Cmtst.result, ok, bitwiseShapeValue, read]
  rfl

theorem cmtstV_lane (v : Bank) (f : Cmtst.Fields) {l : Shape (width false (Cmtst.wide f))}
    (ok : Cmtst.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmtstV v f).extractLsb' (i * l.bits) l.bits =
      if !Functions.IsZero ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits &&& (v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (Cmtst.wide f) ≤ 128 := by cases Cmtst.wide f <;> decide
  simp only [cmtstV, ok]
  have e := packedLane l (BitwiseLane l true (sliceV v f.rn.toFin (Cmtst.wide f))
      (sliceV v f.rm.toFin (Cmtst.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (Cmtst.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (Cmtst.wide f)) l v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmtstV_high (v : Bank) (f : Cmtst.Fields) (h : Cmtst.wide f = false) :
    (cmtstV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (Cmtst.wide f) ≤ 64 := by rw [h]; decide
  unfold cmtstV
  cases Cmtst.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmltZeroV (v : Bank) (f : CmltZero.Fields) : BitVec 128 :=
  match CmltZero.geometry f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (ZeroLane (.vector l) .CompareOp_LT (sliceV v f.rn.toFin (CmltZero.wide f)))).zeroExtend 128

theorem cmltZero_program (f : CmltZero.Fields) {l : VectorPermute.Layout (CmltZero.wide f)}
    (ok : CmltZero.geometry f = some l) :
    CmltZero.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4051,4052,4053] f.rd.toFin (zeroValue l .CompareOp_LT f.rn.toFin) := by
  simp only [CmltZero.exec, PairSpec.exec, ok]
  rfl

theorem cmltZeroV_value (s : State) (f : CmltZero.Fields) {l : VectorPermute.Layout (CmltZero.wide f)}
    (ok : CmltZero.geometry f = some l) :
    ((zeroValue l .CompareOp_LT f.rn.toFin) s.regs).zeroExtend 128 = cmltZeroV (bank s) f := by
  simp only [cmltZeroV, ok, zeroValue, zeroShapeValue, readSlice]

theorem cmltZeroV_lane (v : Bank) (f : CmltZero.Fields) {l : VectorPermute.Layout (CmltZero.wide f)}
    (ok : CmltZero.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmltZeroV v f).extractLsb' (i * l.bits) l.bits =
      if testZero .CompareOp_LT ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits).toInt
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmltZero.wide f) ≤ 128 := by cases CmltZero.wide f <;> decide
  simp only [cmltZeroV, ok]
  have e := packedLane (.vector l) (ZeroLane (.vector l) .CompareOp_LT (sliceV v f.rn.toFin (CmltZero.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmltZero.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmltZero.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin]
  exact e

theorem cmltZeroV_high (v : Bank) (f : CmltZero.Fields) (h : CmltZero.wide f = false) :
    (cmltZeroV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmltZero.wide f) ≤ 64 := by rw [h]; decide
  unfold cmltZeroV
  cases CmltZero.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmleZeroV (v : Bank) (f : CmleZero.Fields) : BitVec 128 :=
  match CmleZero.geometry f with
  | none => 0
  | some l =>
    (l.packed (ZeroLane l .CompareOp_LE (sliceV v f.rn.toFin (CmleZero.wide f)))).zeroExtend 128

theorem cmleZero_program (f : CmleZero.Fields) {l : Shape (width false (CmleZero.wide f))}
    (ok : CmleZero.geometry f = some l) :
    CmleZero.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4032,4033,4034] f.rd.toFin (CmleZero.result f) := by
  have good : (CmleZero.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmleZero.exec, good, ↓reduceIte]
  rfl

theorem cmleZeroV_value (s : State) (f : CmleZero.Fields) {l : Shape (width false (CmleZero.wide f))}
    (ok : CmleZero.geometry f = some l) :
    ((CmleZero.result f) s.regs).zeroExtend 128 = cmleZeroV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width false (CmleZero.wide f)) s.regs =
        sliceV (bank s) r (CmleZero.wide f) := readSlice s r (CmleZero.wide f)
  simp only [cmleZeroV, CmleZero.result, ok, zeroShapeValue, read]
  rfl

theorem cmleZeroV_lane (v : Bank) (f : CmleZero.Fields) {l : Shape (width false (CmleZero.wide f))}
    (ok : CmleZero.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmleZeroV v f).extractLsb' (i * l.bits) l.bits =
      if testZero .CompareOp_LE ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits).toInt
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmleZero.wide f) ≤ 128 := by cases CmleZero.wide f <;> decide
  simp only [cmleZeroV, ok]
  have e := packedLane l (ZeroLane l .CompareOp_LE (sliceV v f.rn.toFin (CmleZero.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmleZero.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmleZero.wide f)) l v r i lt
  rw [← one f.rn.toFin]
  exact e

theorem cmleZeroV_high (v : Bank) (f : CmleZero.Fields) (h : CmleZero.wide f = false) :
    (cmleZeroV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmleZero.wide f) ≤ 64 := by rw [h]; decide
  unfold cmleZeroV
  cases CmleZero.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def umaxVectorV (v : Bank) (f : UmaxVector.Fields) : BitVec 128 :=
  match UmaxVector.selected f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (Extrema.laneValue (.vector l) false true (sliceV v f.rn.toFin (UmaxVector.wide f))
      (sliceV v f.rm.toFin (UmaxVector.wide f)))).zeroExtend 128

theorem umaxVector_program (f : UmaxVector.Fields) {l : VectorPermute.Layout (UmaxVector.wide f)}
    (ok : UmaxVector.selected f = some l) :
    UmaxVector.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4821,4822,4823,4824] f.rd.toFin (Extrema.value (.vector l) false true f.rn.toFin f.rm.toFin) := by
  simp only [UmaxVector.exec, PairSpec.exec, ok]
  rfl

theorem umaxVectorV_value (s : State) (f : UmaxVector.Fields) {l : VectorPermute.Layout (UmaxVector.wide f)}
    (ok : UmaxVector.selected f = some l) :
    ((Extrema.value (.vector l) false true f.rn.toFin f.rm.toFin) s.regs).zeroExtend 128 = umaxVectorV (bank s) f := by
  simp only [umaxVectorV, ok, Extrema.value, packBinary, Shape.packed, readSlice]

theorem umaxVectorV_lane (v : Bank) (f : UmaxVector.Fields) {l : VectorPermute.Layout (UmaxVector.wide f)}
    (ok : UmaxVector.selected f = some l) (i : Nat) (lt : i < l.lanes) :
    (umaxVectorV v f).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (Extrema.math false (extendedLane true ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits)) (extendedLane true ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits))) := by
  have le : dataSize (UmaxVector.wide f) ≤ 128 := by cases UmaxVector.wide f <;> decide
  simp only [umaxVectorV, ok]
  have e := packedLane (.vector l) (Extrema.laneValue (.vector l) false true (sliceV v f.rn.toFin (UmaxVector.wide f))
      (sliceV v f.rm.toFin (UmaxVector.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (UmaxVector.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (UmaxVector.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem umaxVectorV_high (v : Bank) (f : UmaxVector.Fields) (h : UmaxVector.wide f = false) :
    (umaxVectorV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (UmaxVector.wide f) ≤ 64 := by rw [h]; decide
  unfold umaxVectorV
  cases UmaxVector.selected f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def uminVectorV (v : Bank) (f : UminVector.Fields) : BitVec 128 :=
  match UminVector.selected f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (Extrema.laneValue (.vector l) true true (sliceV v f.rn.toFin (UminVector.wide f))
      (sliceV v f.rm.toFin (UminVector.wide f)))).zeroExtend 128

theorem uminVector_program (f : UminVector.Fields) {l : VectorPermute.Layout (UminVector.wide f)}
    (ok : UminVector.selected f = some l) :
    UminVector.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4821,4822,4823,4824] f.rd.toFin (Extrema.value (.vector l) true true f.rn.toFin f.rm.toFin) := by
  simp only [UminVector.exec, PairSpec.exec, ok]
  rfl

theorem uminVectorV_value (s : State) (f : UminVector.Fields) {l : VectorPermute.Layout (UminVector.wide f)}
    (ok : UminVector.selected f = some l) :
    ((Extrema.value (.vector l) true true f.rn.toFin f.rm.toFin) s.regs).zeroExtend 128 = uminVectorV (bank s) f := by
  simp only [uminVectorV, ok, Extrema.value, packBinary, Shape.packed, readSlice]

theorem uminVectorV_lane (v : Bank) (f : UminVector.Fields) {l : VectorPermute.Layout (UminVector.wide f)}
    (ok : UminVector.selected f = some l) (i : Nat) (lt : i < l.lanes) :
    (uminVectorV v f).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (Extrema.math true (extendedLane true ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits)) (extendedLane true ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits))) := by
  have le : dataSize (UminVector.wide f) ≤ 128 := by cases UminVector.wide f <;> decide
  simp only [uminVectorV, ok]
  have e := packedLane (.vector l) (Extrema.laneValue (.vector l) true true (sliceV v f.rn.toFin (UminVector.wide f))
      (sliceV v f.rm.toFin (UminVector.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (UminVector.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (UminVector.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem uminVectorV_high (v : Bank) (f : UminVector.Fields) (h : UminVector.wide f = false) :
    (uminVectorV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (UminVector.wide f) ≤ 64 := by rw [h]; decide
  unfold uminVectorV
  cases UminVector.selected f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def smaxVectorV (v : Bank) (f : SmaxVector.Fields) : BitVec 128 :=
  match SmaxVector.selected f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (Extrema.laneValue (.vector l) false false (sliceV v f.rn.toFin (SmaxVector.wide f))
      (sliceV v f.rm.toFin (SmaxVector.wide f)))).zeroExtend 128

theorem smaxVector_program (f : SmaxVector.Fields) {l : VectorPermute.Layout (SmaxVector.wide f)}
    (ok : SmaxVector.selected f = some l) :
    SmaxVector.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4821,4822,4823,4824] f.rd.toFin (Extrema.value (.vector l) false false f.rn.toFin f.rm.toFin) := by
  simp only [SmaxVector.exec, PairSpec.exec, ok]
  rfl

theorem smaxVectorV_value (s : State) (f : SmaxVector.Fields) {l : VectorPermute.Layout (SmaxVector.wide f)}
    (ok : SmaxVector.selected f = some l) :
    ((Extrema.value (.vector l) false false f.rn.toFin f.rm.toFin) s.regs).zeroExtend 128 = smaxVectorV (bank s) f := by
  simp only [smaxVectorV, ok, Extrema.value, packBinary, Shape.packed, readSlice]

theorem smaxVectorV_lane (v : Bank) (f : SmaxVector.Fields) {l : VectorPermute.Layout (SmaxVector.wide f)}
    (ok : SmaxVector.selected f = some l) (i : Nat) (lt : i < l.lanes) :
    (smaxVectorV v f).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (Extrema.math false (extendedLane false ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits)) (extendedLane false ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits))) := by
  have le : dataSize (SmaxVector.wide f) ≤ 128 := by cases SmaxVector.wide f <;> decide
  simp only [smaxVectorV, ok]
  have e := packedLane (.vector l) (Extrema.laneValue (.vector l) false false (sliceV v f.rn.toFin (SmaxVector.wide f))
      (sliceV v f.rm.toFin (SmaxVector.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (SmaxVector.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (SmaxVector.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem smaxVectorV_high (v : Bank) (f : SmaxVector.Fields) (h : SmaxVector.wide f = false) :
    (smaxVectorV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (SmaxVector.wide f) ≤ 64 := by rw [h]; decide
  unfold smaxVectorV
  cases SmaxVector.selected f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def sminVectorV (v : Bank) (f : SminVector.Fields) : BitVec 128 :=
  match SminVector.selected f with
  | none => 0
  | some l =>
    ((Shape.vector l).packed (Extrema.laneValue (.vector l) true false (sliceV v f.rn.toFin (SminVector.wide f))
      (sliceV v f.rm.toFin (SminVector.wide f)))).zeroExtend 128

theorem sminVector_program (f : SminVector.Fields) {l : VectorPermute.Layout (SminVector.wide f)}
    (ok : SminVector.selected f = some l) :
    SminVector.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4821,4822,4823,4824] f.rd.toFin (Extrema.value (.vector l) true false f.rn.toFin f.rm.toFin) := by
  simp only [SminVector.exec, PairSpec.exec, ok]
  rfl

theorem sminVectorV_value (s : State) (f : SminVector.Fields) {l : VectorPermute.Layout (SminVector.wide f)}
    (ok : SminVector.selected f = some l) :
    ((Extrema.value (.vector l) true false f.rn.toFin f.rm.toFin) s.regs).zeroExtend 128 = sminVectorV (bank s) f := by
  simp only [sminVectorV, ok, Extrema.value, packBinary, Shape.packed, readSlice]

theorem sminVectorV_lane (v : Bank) (f : SminVector.Fields) {l : VectorPermute.Layout (SminVector.wide f)}
    (ok : SminVector.selected f = some l) (i : Nat) (lt : i < l.lanes) :
    (sminVectorV v f).extractLsb' (i * l.bits) l.bits =
      lowBits l.bits (Extrema.math true (extendedLane false ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits)) (extendedLane false ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits))) := by
  have le : dataSize (SminVector.wide f) ≤ 128 := by cases SminVector.wide f <;> decide
  simp only [sminVectorV, ok]
  have e := packedLane (.vector l) (Extrema.laneValue (.vector l) true false (sliceV v f.rn.toFin (SminVector.wide f))
      (sliceV v f.rm.toFin (SminVector.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (SminVector.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (SminVector.wide f)) (.vector l) v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem sminVectorV_high (v : Bank) (f : SminVector.Fields) (h : SminVector.wide f = false) :
    (sminVectorV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (SminVector.wide f) ≤ 64 := by rw [h]; decide
  unfold sminVectorV
  cases SminVector.selected f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

/-- Start with lane zero. Visit the other lanes once in increasing order. -/
def unsignedFold {wide : Bool} (l : VectorPermute.Layout wide) (minimum : Bool)
    (x : BitVec (dataSize wide)) : Int :=
  let lane := fun i => ((x.extractLsb' (i * l.bits) l.bits).toNat : Int)
  (List.range' 1 (l.lanes - 1)).foldl
    (fun best i => if minimum then min best (lane i) else max best (lane i)) (lane 0)

theorem unsignedFold_eq {wide : Bool} (l : VectorPermute.Layout wide) (minimum : Bool)
    (x : BitVec (dataSize wide)) :
    foldExtremum l minimum true x (extendedLane true (element x 0 l.bits)) =
      unsignedFold l minimum x := by
  have hb : 0 < l.bits := (dims (.vector l)).1
  have step : extremumLane l minimum true x = fun best i =>
      let y := ((x.extractLsb' (i * l.bits) l.bits).toNat : Int)
      if minimum then min best y else max best y := by
    funext best i
    unfold extremumLane
    rw [elem _ _ hb]
    rfl
  unfold unsignedFold foldExtremum
  rw [step, elem _ _ hb]
  rfl

def umaxvV (v : Bank) (f : Umaxv.Fields) : BitVec 128 :=
  match Umaxv.geometry f with
  | none => 0
  | some l =>
    (lowBits l.bits (foldExtremum l false true (sliceV v f.rn.toFin (Umaxv.wide f))
      (extendedLane true (element (sliceV v f.rn.toFin (Umaxv.wide f)) 0 l.bits)))).zeroExtend 128

theorem umaxv_program (f : Umaxv.Fields) {l : VectorPermute.Layout (Umaxv.wide f)}
    (ok : Umaxv.geometry f = some l) :
    Umaxv.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4829] f.rd.toFin (extremumValue l false true f.rn.toFin) := by
  simp only [Umaxv.exec, PairSpec.exec, ok]
  rfl

theorem umaxvV_value (s : State) (f : Umaxv.Fields) {l : VectorPermute.Layout (Umaxv.wide f)}
    (ok : Umaxv.geometry f = some l) :
    ((extremumValue l false true f.rn.toFin) s.regs).zeroExtend 128 = umaxvV (bank s) f := by
  simp only [umaxvV, ok, extremumValue, readSlice]

theorem umaxvV_lane (v : Bank) (f : Umaxv.Fields) {l : VectorPermute.Layout (Umaxv.wide f)}
    (ok : Umaxv.geometry f = some l) :
    (umaxvV v f).extractLsb' 0 l.bits =
      lowBits l.bits (unsignedFold l false (sliceV v f.rn.toFin (Umaxv.wide f))) := by
  rw [← unsignedFold_eq]
  have le : l.bits ≤ 128 := Nat.le_trans (layoutBound l) (by decide)
  simp only [umaxvV, ok]
  rw [extendLane _ 0 (by omega) le]
  simp

theorem umaxvV_high (v : Bank) (f : Umaxv.Fields) :
    (umaxvV v f).extractLsb' 64 64 = 0 := by
  unfold umaxvV
  cases Umaxv.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ (layoutBound l)

def uminvV (v : Bank) (f : Uminv.Fields) : BitVec 128 :=
  match Uminv.geometry f with
  | none => 0
  | some l =>
    (lowBits l.bits (foldExtremum l true true (sliceV v f.rn.toFin (Uminv.wide f))
      (extendedLane true (element (sliceV v f.rn.toFin (Uminv.wide f)) 0 l.bits)))).zeroExtend 128

theorem uminv_program (f : Uminv.Fields) {l : VectorPermute.Layout (Uminv.wide f)}
    (ok : Uminv.geometry f = some l) :
    Uminv.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4829] f.rd.toFin (extremumValue l true true f.rn.toFin) := by
  simp only [Uminv.exec, PairSpec.exec, ok]
  rfl

theorem uminvV_value (s : State) (f : Uminv.Fields) {l : VectorPermute.Layout (Uminv.wide f)}
    (ok : Uminv.geometry f = some l) :
    ((extremumValue l true true f.rn.toFin) s.regs).zeroExtend 128 = uminvV (bank s) f := by
  simp only [uminvV, ok, extremumValue, readSlice]

theorem uminvV_lane (v : Bank) (f : Uminv.Fields) {l : VectorPermute.Layout (Uminv.wide f)}
    (ok : Uminv.geometry f = some l) :
    (uminvV v f).extractLsb' 0 l.bits =
      lowBits l.bits (unsignedFold l true (sliceV v f.rn.toFin (Uminv.wide f))) := by
  rw [← unsignedFold_eq]
  have le : l.bits ≤ 128 := Nat.le_trans (layoutBound l) (by decide)
  simp only [uminvV, ok]
  rw [extendLane _ 0 (by omega) le]
  simp

theorem uminvV_high (v : Bank) (f : Uminv.Fields) :
    (uminvV v f).extractLsb' 64 64 = 0 := by
  unfold uminvV
  cases Uminv.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ (layoutBound l)

def cmeqRegScalarV (v : Bank) (f : CmeqRegScalar.Fields) : BitVec 128 :=
  match CmeqRegScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (BitwiseLane l false (sliceV v f.rn.toFin (CmeqRegScalar.wide f))
      (sliceV v f.rm.toFin (CmeqRegScalar.wide f)))).zeroExtend 128

theorem cmeqRegScalar_program (f : CmeqRegScalar.Fields) {l : Shape (width true (CmeqRegScalar.wide f))}
    (ok : CmeqRegScalar.geometry f = some l) :
    CmeqRegScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4043,4044,4045,4046] f.rd.toFin (CmeqRegScalar.result f) := by
  have good : (CmeqRegScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmeqRegScalar.exec, good, ↓reduceIte]
  rfl

theorem cmeqRegScalarV_value (s : State) (f : CmeqRegScalar.Fields) {l : Shape (width true (CmeqRegScalar.wide f))}
    (ok : CmeqRegScalar.geometry f = some l) :
    ((CmeqRegScalar.result f) s.regs).zeroExtend 128 = cmeqRegScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmeqRegScalar.wide f)) s.regs =
        sliceV (bank s) r (CmeqRegScalar.wide f) := readSlice s r (CmeqRegScalar.wide f)
  simp only [cmeqRegScalarV, CmeqRegScalar.result, ok, bitwiseShapeValue, read]
  rfl

theorem cmeqRegScalarV_lane (v : Bank) (f : CmeqRegScalar.Fields) {l : Shape (width true (CmeqRegScalar.wide f))}
    (ok : CmeqRegScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmeqRegScalarV v f).extractLsb' (i * l.bits) l.bits =
      if (v f.rn.toFin).extractLsb' (i * l.bits) l.bits == (v f.rm.toFin).extractLsb' (i * l.bits) l.bits
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmeqRegScalar.wide f) ≤ 128 := by cases CmeqRegScalar.wide f <;> decide
  simp only [cmeqRegScalarV, ok]
  have e := packedLane l (BitwiseLane l false (sliceV v f.rn.toFin (CmeqRegScalar.wide f))
      (sliceV v f.rm.toFin (CmeqRegScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmeqRegScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmeqRegScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmeqRegScalarV_high (v : Bank) (f : CmeqRegScalar.Fields) :
    (cmeqRegScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmeqRegScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmeqRegScalarV
  cases CmeqRegScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmeqZeroScalarV (v : Bank) (f : CmeqZeroScalar.Fields) : BitVec 128 :=
  match CmeqZeroScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (ZeroLane l .CompareOp_EQ (sliceV v f.rn.toFin (CmeqZeroScalar.wide f)))).zeroExtend 128

theorem cmeqZeroScalar_program (f : CmeqZeroScalar.Fields) {l : Shape (width true (CmeqZeroScalar.wide f))}
    (ok : CmeqZeroScalar.geometry f = some l) :
    CmeqZeroScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4032,4033,4034] f.rd.toFin (CmeqZeroScalar.result f) := by
  have good : (CmeqZeroScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmeqZeroScalar.exec, good, ↓reduceIte]
  rfl

theorem cmeqZeroScalarV_value (s : State) (f : CmeqZeroScalar.Fields) {l : Shape (width true (CmeqZeroScalar.wide f))}
    (ok : CmeqZeroScalar.geometry f = some l) :
    ((CmeqZeroScalar.result f) s.regs).zeroExtend 128 = cmeqZeroScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmeqZeroScalar.wide f)) s.regs =
        sliceV (bank s) r (CmeqZeroScalar.wide f) := readSlice s r (CmeqZeroScalar.wide f)
  simp only [cmeqZeroScalarV, CmeqZeroScalar.result, ok, zeroShapeValue, read]
  rfl

theorem cmeqZeroScalarV_lane (v : Bank) (f : CmeqZeroScalar.Fields) {l : Shape (width true (CmeqZeroScalar.wide f))}
    (ok : CmeqZeroScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmeqZeroScalarV v f).extractLsb' (i * l.bits) l.bits =
      if testZero .CompareOp_EQ ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits).toInt
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmeqZeroScalar.wide f) ≤ 128 := by cases CmeqZeroScalar.wide f <;> decide
  simp only [cmeqZeroScalarV, ok]
  have e := packedLane l (ZeroLane l .CompareOp_EQ (sliceV v f.rn.toFin (CmeqZeroScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmeqZeroScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmeqZeroScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin]
  exact e

theorem cmeqZeroScalarV_high (v : Bank) (f : CmeqZeroScalar.Fields) :
    (cmeqZeroScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmeqZeroScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmeqZeroScalarV
  cases CmeqZeroScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmhiScalarV (v : Bank) (f : CmhiScalar.Fields) : BitVec 128 :=
  match CmhiScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (OrderedLane l false true (sliceV v f.rn.toFin (CmhiScalar.wide f))
      (sliceV v f.rm.toFin (CmhiScalar.wide f)))).zeroExtend 128

theorem cmhiScalar_program (f : CmhiScalar.Fields) {l : Shape (width true (CmhiScalar.wide f))}
    (ok : CmhiScalar.geometry f = some l) :
    CmhiScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4047,4048,4049,4050] f.rd.toFin (CmhiScalar.result f) := by
  have good : (CmhiScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmhiScalar.exec, good, ↓reduceIte]
  rfl

theorem cmhiScalarV_value (s : State) (f : CmhiScalar.Fields) {l : Shape (width true (CmhiScalar.wide f))}
    (ok : CmhiScalar.geometry f = some l) :
    ((CmhiScalar.result f) s.regs).zeroExtend 128 = cmhiScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmhiScalar.wide f)) s.regs =
        sliceV (bank s) r (CmhiScalar.wide f) := readSlice s r (CmhiScalar.wide f)
  simp only [cmhiScalarV, CmhiScalar.result, ok, orderedShapeValue, read]
  rfl

theorem cmhiScalarV_lane (v : Bank) (f : CmhiScalar.Fields) {l : Shape (width true (CmhiScalar.wide f))}
    (ok : CmhiScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmhiScalarV v f).extractLsb' (i * l.bits) l.bits =
      if extendedLane true ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits) >b extendedLane true ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmhiScalar.wide f) ≤ 128 := by cases CmhiScalar.wide f <;> decide
  simp only [cmhiScalarV, ok]
  have e := packedLane l (OrderedLane l false true (sliceV v f.rn.toFin (CmhiScalar.wide f))
      (sliceV v f.rm.toFin (CmhiScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmhiScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmhiScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmhiScalarV_high (v : Bank) (f : CmhiScalar.Fields) :
    (cmhiScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmhiScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmhiScalarV
  cases CmhiScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmhsScalarV (v : Bank) (f : CmhsScalar.Fields) : BitVec 128 :=
  match CmhsScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (OrderedLane l true true (sliceV v f.rn.toFin (CmhsScalar.wide f))
      (sliceV v f.rm.toFin (CmhsScalar.wide f)))).zeroExtend 128

theorem cmhsScalar_program (f : CmhsScalar.Fields) {l : Shape (width true (CmhsScalar.wide f))}
    (ok : CmhsScalar.geometry f = some l) :
    CmhsScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4047,4048,4049,4050] f.rd.toFin (CmhsScalar.result f) := by
  have good : (CmhsScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmhsScalar.exec, good, ↓reduceIte]
  rfl

theorem cmhsScalarV_value (s : State) (f : CmhsScalar.Fields) {l : Shape (width true (CmhsScalar.wide f))}
    (ok : CmhsScalar.geometry f = some l) :
    ((CmhsScalar.result f) s.regs).zeroExtend 128 = cmhsScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmhsScalar.wide f)) s.regs =
        sliceV (bank s) r (CmhsScalar.wide f) := readSlice s r (CmhsScalar.wide f)
  simp only [cmhsScalarV, CmhsScalar.result, ok, orderedShapeValue, read]
  rfl

theorem cmhsScalarV_lane (v : Bank) (f : CmhsScalar.Fields) {l : Shape (width true (CmhsScalar.wide f))}
    (ok : CmhsScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmhsScalarV v f).extractLsb' (i * l.bits) l.bits =
      if extendedLane true ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits) ≥b extendedLane true ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmhsScalar.wide f) ≤ 128 := by cases CmhsScalar.wide f <;> decide
  simp only [cmhsScalarV, ok]
  have e := packedLane l (OrderedLane l true true (sliceV v f.rn.toFin (CmhsScalar.wide f))
      (sliceV v f.rm.toFin (CmhsScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmhsScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmhsScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmhsScalarV_high (v : Bank) (f : CmhsScalar.Fields) :
    (cmhsScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmhsScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmhsScalarV
  cases CmhsScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmgtRegScalarV (v : Bank) (f : CmgtRegScalar.Fields) : BitVec 128 :=
  match CmgtRegScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (OrderedLane l false false (sliceV v f.rn.toFin (CmgtRegScalar.wide f))
      (sliceV v f.rm.toFin (CmgtRegScalar.wide f)))).zeroExtend 128

theorem cmgtRegScalar_program (f : CmgtRegScalar.Fields) {l : Shape (width true (CmgtRegScalar.wide f))}
    (ok : CmgtRegScalar.geometry f = some l) :
    CmgtRegScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4047,4048,4049,4050] f.rd.toFin (CmgtRegScalar.result f) := by
  have good : (CmgtRegScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmgtRegScalar.exec, good, ↓reduceIte]
  rfl

theorem cmgtRegScalarV_value (s : State) (f : CmgtRegScalar.Fields) {l : Shape (width true (CmgtRegScalar.wide f))}
    (ok : CmgtRegScalar.geometry f = some l) :
    ((CmgtRegScalar.result f) s.regs).zeroExtend 128 = cmgtRegScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmgtRegScalar.wide f)) s.regs =
        sliceV (bank s) r (CmgtRegScalar.wide f) := readSlice s r (CmgtRegScalar.wide f)
  simp only [cmgtRegScalarV, CmgtRegScalar.result, ok, orderedShapeValue, read]
  rfl

theorem cmgtRegScalarV_lane (v : Bank) (f : CmgtRegScalar.Fields) {l : Shape (width true (CmgtRegScalar.wide f))}
    (ok : CmgtRegScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmgtRegScalarV v f).extractLsb' (i * l.bits) l.bits =
      if extendedLane false ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits) >b extendedLane false ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmgtRegScalar.wide f) ≤ 128 := by cases CmgtRegScalar.wide f <;> decide
  simp only [cmgtRegScalarV, ok]
  have e := packedLane l (OrderedLane l false false (sliceV v f.rn.toFin (CmgtRegScalar.wide f))
      (sliceV v f.rm.toFin (CmgtRegScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmgtRegScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmgtRegScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmgtRegScalarV_high (v : Bank) (f : CmgtRegScalar.Fields) :
    (cmgtRegScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmgtRegScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmgtRegScalarV
  cases CmgtRegScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmgeRegScalarV (v : Bank) (f : CmgeRegScalar.Fields) : BitVec 128 :=
  match CmgeRegScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (OrderedLane l true false (sliceV v f.rn.toFin (CmgeRegScalar.wide f))
      (sliceV v f.rm.toFin (CmgeRegScalar.wide f)))).zeroExtend 128

theorem cmgeRegScalar_program (f : CmgeRegScalar.Fields) {l : Shape (width true (CmgeRegScalar.wide f))}
    (ok : CmgeRegScalar.geometry f = some l) :
    CmgeRegScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4047,4048,4049,4050] f.rd.toFin (CmgeRegScalar.result f) := by
  have good : (CmgeRegScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmgeRegScalar.exec, good, ↓reduceIte]
  rfl

theorem cmgeRegScalarV_value (s : State) (f : CmgeRegScalar.Fields) {l : Shape (width true (CmgeRegScalar.wide f))}
    (ok : CmgeRegScalar.geometry f = some l) :
    ((CmgeRegScalar.result f) s.regs).zeroExtend 128 = cmgeRegScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmgeRegScalar.wide f)) s.regs =
        sliceV (bank s) r (CmgeRegScalar.wide f) := readSlice s r (CmgeRegScalar.wide f)
  simp only [cmgeRegScalarV, CmgeRegScalar.result, ok, orderedShapeValue, read]
  rfl

theorem cmgeRegScalarV_lane (v : Bank) (f : CmgeRegScalar.Fields) {l : Shape (width true (CmgeRegScalar.wide f))}
    (ok : CmgeRegScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmgeRegScalarV v f).extractLsb' (i * l.bits) l.bits =
      if extendedLane false ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits) ≥b extendedLane false ((v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmgeRegScalar.wide f) ≤ 128 := by cases CmgeRegScalar.wide f <;> decide
  simp only [cmgeRegScalarV, ok]
  have e := packedLane l (OrderedLane l true false (sliceV v f.rn.toFin (CmgeRegScalar.wide f))
      (sliceV v f.rm.toFin (CmgeRegScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmgeRegScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmgeRegScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmgeRegScalarV_high (v : Bank) (f : CmgeRegScalar.Fields) :
    (cmgeRegScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmgeRegScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmgeRegScalarV
  cases CmgeRegScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmgtZeroScalarV (v : Bank) (f : CmgtZeroScalar.Fields) : BitVec 128 :=
  match CmgtZeroScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (ZeroLane l .CompareOp_GT (sliceV v f.rn.toFin (CmgtZeroScalar.wide f)))).zeroExtend 128

theorem cmgtZeroScalar_program (f : CmgtZeroScalar.Fields) {l : Shape (width true (CmgtZeroScalar.wide f))}
    (ok : CmgtZeroScalar.geometry f = some l) :
    CmgtZeroScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4032,4033,4034] f.rd.toFin (CmgtZeroScalar.result f) := by
  have good : (CmgtZeroScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmgtZeroScalar.exec, good, ↓reduceIte]
  rfl

theorem cmgtZeroScalarV_value (s : State) (f : CmgtZeroScalar.Fields) {l : Shape (width true (CmgtZeroScalar.wide f))}
    (ok : CmgtZeroScalar.geometry f = some l) :
    ((CmgtZeroScalar.result f) s.regs).zeroExtend 128 = cmgtZeroScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmgtZeroScalar.wide f)) s.regs =
        sliceV (bank s) r (CmgtZeroScalar.wide f) := readSlice s r (CmgtZeroScalar.wide f)
  simp only [cmgtZeroScalarV, CmgtZeroScalar.result, ok, zeroShapeValue, read]
  rfl

theorem cmgtZeroScalarV_lane (v : Bank) (f : CmgtZeroScalar.Fields) {l : Shape (width true (CmgtZeroScalar.wide f))}
    (ok : CmgtZeroScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmgtZeroScalarV v f).extractLsb' (i * l.bits) l.bits =
      if testZero .CompareOp_GT ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits).toInt
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmgtZeroScalar.wide f) ≤ 128 := by cases CmgtZeroScalar.wide f <;> decide
  simp only [cmgtZeroScalarV, ok]
  have e := packedLane l (ZeroLane l .CompareOp_GT (sliceV v f.rn.toFin (CmgtZeroScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmgtZeroScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmgtZeroScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin]
  exact e

theorem cmgtZeroScalarV_high (v : Bank) (f : CmgtZeroScalar.Fields) :
    (cmgtZeroScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmgtZeroScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmgtZeroScalarV
  cases CmgtZeroScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmgeZeroScalarV (v : Bank) (f : CmgeZeroScalar.Fields) : BitVec 128 :=
  (Shape.scalar.packed (ZeroLane .scalar .CompareOp_GE (sliceV v f.rn.toFin false))).zeroExtend 128

theorem cmgeZeroScalar_program (f : CmgeZeroScalar.Fields) (ok : (f.size == 3#2) = true) :
    CmgeZeroScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4032,4033,4034] f.rd.toFin
      (zeroShapeValue .scalar .CompareOp_GE f.rn.toFin) := by
  simp only [CmgeZeroScalar.exec, ok, ↓reduceIte]
  rfl

theorem cmgeZeroScalarV_value (s : State) (f : CmgeZeroScalar.Fields) :
    (zeroShapeValue .scalar .CompareOp_GE f.rn.toFin s.regs).zeroExtend 128 = cmgeZeroScalarV (bank s) f := by
  have h : IsaWitness.Forms.Impl.SimdReg.readV f.rn.toFin 64 s.regs =
      sliceV (bank s) f.rn.toFin false := readSlice s _ false
  simp only [zeroShapeValue, cmgeZeroScalarV, h]

theorem cmgeZeroScalarV_lane (v : Bank) (f : CmgeZeroScalar.Fields) :
    (cmgeZeroScalarV v f).extractLsb' 0 64 =
      if testZero .CompareOp_GE ((v f.rn.toFin).extractLsb' 0 64).toInt then Functions.Ones else Functions.Zeros := by
  have h : element (sliceV v f.rn.toFin false) 0 64 = (v f.rn.toFin).extractLsb' 0 64 :=
    getLane (wide := false) .scalar v f.rn.toFin 0 (by decide)
  rw [← h]
  exact packedLane .scalar (ZeroLane .scalar .CompareOp_GE (sliceV v f.rn.toFin false)) (by decide) 0 (by decide)

theorem cmgeZeroScalarV_high (v : Bank) (f : CmgeZeroScalar.Fields) :
    (cmgeZeroScalarV v f).extractLsb' 64 64 = 0 := narrow_high (Shape.scalar.packed
      (ZeroLane .scalar .CompareOp_GE (sliceV v f.rn.toFin false))) (by decide)

def cmtstScalarV (v : Bank) (f : CmtstScalar.Fields) : BitVec 128 :=
  match CmtstScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (BitwiseLane l true (sliceV v f.rn.toFin (CmtstScalar.wide f))
      (sliceV v f.rm.toFin (CmtstScalar.wide f)))).zeroExtend 128

theorem cmtstScalar_program (f : CmtstScalar.Fields) {l : Shape (width true (CmtstScalar.wide f))}
    (ok : CmtstScalar.geometry f = some l) :
    CmtstScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4043,4044,4045,4046] f.rd.toFin (CmtstScalar.result f) := by
  have good : (CmtstScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmtstScalar.exec, good, ↓reduceIte]
  rfl

theorem cmtstScalarV_value (s : State) (f : CmtstScalar.Fields) {l : Shape (width true (CmtstScalar.wide f))}
    (ok : CmtstScalar.geometry f = some l) :
    ((CmtstScalar.result f) s.regs).zeroExtend 128 = cmtstScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmtstScalar.wide f)) s.regs =
        sliceV (bank s) r (CmtstScalar.wide f) := readSlice s r (CmtstScalar.wide f)
  simp only [cmtstScalarV, CmtstScalar.result, ok, bitwiseShapeValue, read]
  rfl

theorem cmtstScalarV_lane (v : Bank) (f : CmtstScalar.Fields) {l : Shape (width true (CmtstScalar.wide f))}
    (ok : CmtstScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmtstScalarV v f).extractLsb' (i * l.bits) l.bits =
      if !Functions.IsZero ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits &&& (v f.rm.toFin).extractLsb' (i * l.bits) l.bits)
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmtstScalar.wide f) ≤ 128 := by cases CmtstScalar.wide f <;> decide
  simp only [cmtstScalarV, ok]
  have e := packedLane l (BitwiseLane l true (sliceV v f.rn.toFin (CmtstScalar.wide f))
      (sliceV v f.rm.toFin (CmtstScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmtstScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmtstScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin, ← one f.rm.toFin]
  exact e

theorem cmtstScalarV_high (v : Bank) (f : CmtstScalar.Fields) :
    (cmtstScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmtstScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmtstScalarV
  cases CmtstScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmltZeroScalarV (v : Bank) (f : CmltZeroScalar.Fields) : BitVec 128 :=
  match CmltZeroScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (ZeroLane l .CompareOp_LT (sliceV v f.rn.toFin (CmltZeroScalar.wide f)))).zeroExtend 128

theorem cmltZeroScalar_program (f : CmltZeroScalar.Fields) {l : Shape (width true (CmltZeroScalar.wide f))}
    (ok : CmltZeroScalar.geometry f = some l) :
    CmltZeroScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4051,4052,4053] f.rd.toFin (CmltZeroScalar.result f) := by
  have good : (CmltZeroScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmltZeroScalar.exec, good, ↓reduceIte]
  rfl

theorem cmltZeroScalarV_value (s : State) (f : CmltZeroScalar.Fields) {l : Shape (width true (CmltZeroScalar.wide f))}
    (ok : CmltZeroScalar.geometry f = some l) :
    ((CmltZeroScalar.result f) s.regs).zeroExtend 128 = cmltZeroScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmltZeroScalar.wide f)) s.regs =
        sliceV (bank s) r (CmltZeroScalar.wide f) := readSlice s r (CmltZeroScalar.wide f)
  simp only [cmltZeroScalarV, CmltZeroScalar.result, ok, zeroShapeValue, read]
  rfl

theorem cmltZeroScalarV_lane (v : Bank) (f : CmltZeroScalar.Fields) {l : Shape (width true (CmltZeroScalar.wide f))}
    (ok : CmltZeroScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmltZeroScalarV v f).extractLsb' (i * l.bits) l.bits =
      if testZero .CompareOp_LT ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits).toInt
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmltZeroScalar.wide f) ≤ 128 := by cases CmltZeroScalar.wide f <;> decide
  simp only [cmltZeroScalarV, ok]
  have e := packedLane l (ZeroLane l .CompareOp_LT (sliceV v f.rn.toFin (CmltZeroScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmltZeroScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmltZeroScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin]
  exact e

theorem cmltZeroScalarV_high (v : Bank) (f : CmltZeroScalar.Fields) :
    (cmltZeroScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmltZeroScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmltZeroScalarV
  cases CmltZeroScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def cmleZeroScalarV (v : Bank) (f : CmleZeroScalar.Fields) : BitVec 128 :=
  match CmleZeroScalar.geometry f with
  | none => 0
  | some l =>
    (l.packed (ZeroLane l .CompareOp_LE (sliceV v f.rn.toFin (CmleZeroScalar.wide f)))).zeroExtend 128

theorem cmleZeroScalar_program (f : CmleZeroScalar.Fields) {l : Shape (width true (CmleZeroScalar.wide f))}
    (ok : CmleZeroScalar.geometry f = some l) :
    CmleZeroScalar.exec.prog f = IsaWitness.Forms.Impl.VectorResult.prog [4032,4033,4034] f.rd.toFin (CmleZeroScalar.result f) := by
  have good : (CmleZeroScalar.geometry f).isSome = true := by rw [ok]; rfl
  simp only [CmleZeroScalar.exec, good, ↓reduceIte]
  rfl

theorem cmleZeroScalarV_value (s : State) (f : CmleZeroScalar.Fields) {l : Shape (width true (CmleZeroScalar.wide f))}
    (ok : CmleZeroScalar.geometry f = some l) :
    ((CmleZeroScalar.result f) s.regs).zeroExtend 128 = cmleZeroScalarV (bank s) f := by
  have read (r : Fin 32) :
      IsaWitness.Forms.Impl.SimdReg.readV r (width true (CmleZeroScalar.wide f)) s.regs =
        sliceV (bank s) r (CmleZeroScalar.wide f) := readSlice s r (CmleZeroScalar.wide f)
  simp only [cmleZeroScalarV, CmleZeroScalar.result, ok, zeroShapeValue, read]
  rfl

theorem cmleZeroScalarV_lane (v : Bank) (f : CmleZeroScalar.Fields) {l : Shape (width true (CmleZeroScalar.wide f))}
    (ok : CmleZeroScalar.geometry f = some l) (i : Nat) (lt : i < l.lanes) :
    (cmleZeroScalarV v f).extractLsb' (i * l.bits) l.bits =
      if testZero .CompareOp_LE ((v f.rn.toFin).extractLsb' (i * l.bits) l.bits).toInt
      then Functions.Ones else Functions.Zeros := by
  have le : dataSize (CmleZeroScalar.wide f) ≤ 128 := by cases CmleZeroScalar.wide f <;> decide
  simp only [cmleZeroScalarV, ok]
  have e := packedLane l (ZeroLane l .CompareOp_LE (sliceV v f.rn.toFin (CmleZeroScalar.wide f))) le i lt
  have one (r : Fin 32) : element (sliceV v r (CmleZeroScalar.wide f)) i l.bits =
      (v r).extractLsb' (i * l.bits) l.bits := getLane (wide := (CmleZeroScalar.wide f)) l v r i lt
  rw [← one f.rn.toFin]
  exact e

theorem cmleZeroScalarV_high (v : Bank) (f : CmleZeroScalar.Fields) :
    (cmleZeroScalarV v f).extractLsb' 64 64 = 0 := by
  have le : dataSize (CmleZeroScalar.wide f) ≤ 64 := by change 64 ≤ 64; decide
  unfold cmleZeroScalarV
  cases CmleZeroScalar.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

end IsaWitness.Release.Export.TwoRunCompare
end

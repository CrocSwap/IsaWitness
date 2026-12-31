/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.Release.Export.TwoRunVectorLane

/-! Scalar integer ADD writes a single 64-bit lane and clears the upper half. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
open VectorArithmetic VectorLogical
open IsaWitness.Forms.Impl.VectorLanes
open TwoRunVectorLane
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

private theorem scalarRead (s : State) (i : Fin 32) :
    IsaWitness.Forms.Impl.SimdReg.readV i (width true false) s.regs = sliceV (bank s) i false :=
  readSlice s i false

/-- The scalar ADD value packs the sum in one lane or returns zero for an invalid size. -/
def addDV (v : Bank) (x : AddScalar.Fields) : BitVec 128 :=
  let wide := AddScalar.wide x
  match AddScalar.geometry x with
  | none => 0
  | some g =>
    (g.packed (binaryLane g false (sliceV v (AddScalar.src x) wide)
      (sliceV v (AddScalar.srcM x) wide))).zeroExtend 128

/-- A valid scalar ADD uses the vector write program with the three ADD sites. -/
theorem addD_program (x : AddScalar.Fields) (h : (AddScalar.geometry x).isSome = true) :
    AddScalar.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [3915,3916,3917] x.rd.toFin (AddScalar.result x) := by
  simp only [AddScalar.exec, h, ↓reduceIte]
  rfl

/-- The model result for scalar ADD agrees with the value computed from the vector bank. -/
theorem addDV_value (s : State) (x : AddScalar.Fields) :
    (AddScalar.result x s.regs).zeroExtend 128 = addDV (bank s) x := by
  cases h : AddScalar.geometry x <;>
    simp [addDV, AddScalar.result, h, binaryValue, AddScalar.wide, scalarRead]

/-- Each active scalar ADD lane is the sum of its source lanes modulo the lane width. -/
theorem addDV_lane (v : Bank) (f : AddScalar.Fields) {g : Shape (width true (AddScalar.wide f))}
    (ok : AddScalar.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (addDV v f).extractLsb' (i * g.bits) g.bits =
      (v f.rn.toFin).extractLsb' (i * g.bits) g.bits + (v f.rm.toFin).extractLsb' (i * g.bits) g.bits := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width true (AddScalar.wide f) ≤ 128 := by
    cases AddScalar.wide f <;> decide
  simp only [addDV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (AddScalar.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  exact congr (congrArg (fun a : BitVec g.bits => (a + ·)) (one f.rn.toFin)) (one f.rm.toFin)

/-- Scalar ADD clears bits 64 through 127 of the result. -/
theorem addDV_high (v : Bank) (x : AddScalar.Fields) :
    (addDV v x).extractLsb' 64 64 = 0 := by
  have le : width true (AddScalar.wide x) ≤ 64 := Nat.le_refl 64
  unfold addDV
  cases AddScalar.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

end IsaWitness.Release.Export.TwoRunSimdSteps
end

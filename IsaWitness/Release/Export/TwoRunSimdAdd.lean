/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.Release.Export.TwoRunVectorLane

/-! Packing preserves each active lane and vector ADD sums without carry between lanes. -/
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

/-- Each in-range lane of a packed shape up to 128 bits survives zero extension. -/
theorem shapeLane {w : Nat} (g : Shape w) (d : Nat → BitVec g.bits) (i : Nat)
    (lt : i < g.lanes) (le : w ≤ 128) :
    ((g.packed d).zeroExtend 128).extractLsb' (i * g.bits) g.bits = d i := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  rw [extendLane _ _ fit le]
  exact unpack d hb i _ lt fit

/-- Each valid ADD lane sums the corresponding source lanes at their own width. -/
theorem addV_lane (v : Bank) (f : AddVector.Fields) {g : Shape (width false (AddVector.wide f))}
    (ok : AddVector.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (addV v f).extractLsb' (i * g.bits) g.bits =
      (v f.rn.toFin).extractLsb' (i * g.bits) g.bits + (v f.rm.toFin).extractLsb' (i * g.bits) g.bits := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width false (AddVector.wide f) ≤ 128 := by
    cases AddVector.wide f <;> decide
  simp only [addV, ok, shapeLane g _ i lt le]
  have one (r : Fin 32) :
      element (sliceV v r (AddVector.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  exact congr (congrArg (fun a : BitVec g.bits => (a + ·)) (one f.rn.toFin)) (one f.rm.toFin)

/-- The 64-bit vector ADD value has a zero upper half. -/
theorem addV_high (v : Bank) (f : AddVector.Fields) (narrow : AddVector.wide f = false) :
    (addV v f).extractLsb' 64 64 = 0 := by
  have le : width false (AddVector.wide f) ≤ 64 := by rw [narrow]; decide
  unfold addV
  cases AddVector.geometry f with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

end IsaWitness.Release.Export.TwoRunSimdSteps
end

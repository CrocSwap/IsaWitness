/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorKit
public import IsaWitness.ModelIface.Decode.Export.FormsStepSurge
public import IsaWitness.ModelIface.Decode.Export.FormsStepSurge2

/-! # Release.FormsStep.VectorArithKit: shared `satProg_eq`, `pack_eq`, `shape_packed_eq`,
    and geometry bridges for all 227 VectorArithmetic forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit

public theorem satProg_eq {w : Nat} (sites : List Nat) (dst : Fin 32)
    {v1 v2 : IsaWitness.ModelIface.Model.Regs → BitVec w × Bool}
    (hv : ∀ r, v1 r = v2 r) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.prog sites dst v1 =
    VectorArithSatResult.satProg sites dst v2 := by
  have h : v1 = v2 := funext hv
  subst h
  rfl

@[expose] public def toLayout {wide : Bool} :
    IsaWitness.Forms.Impl.Forms.VectorPermute.Layout wide → VectorPermute.Layout wide
  | .byte w => .byte w
  | .half w => .half w
  | .word w => .word w
  | .doubleword => .doubleword

public theorem layout_eq (size : BitVec 2) (wide : Bool) :
    (IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding size wide).map toLayout =
    VectorPermute.Layout.fromEncoding size wide := by
  cases wide <;> rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl

@[expose] public def toShape {w : Nat} :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.Shape w → VectorArithWrap.Shape w
  | .scalar => .scalar
  | .vector l => .vector (toLayout l)

public theorem shape_bits_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.Shape w) :
    (toShape g).bits = g.bits := by
  cases g with
  | scalar => rfl
  | vector l => cases l <;> rfl

public theorem shape_packed_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.Shape w)
    (f1 : Nat → BitVec g.bits) (f2 : Nat → BitVec (toShape g).bits)
    (hf : ∀ i, f1 i = shape_bits_eq g ▸ f2 i) :
    g.packed f1 = (toShape g).packed f2 := by
  cases g with
  | scalar =>
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.Shape.packed VectorArithWrap.Shape.packed
    exact list_foldl_congr (fun acc j => by rw [vectorLanes_insert_eq, hf j]; rfl) 0 _
  | vector l =>
    cases l <;> (
      unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.Shape.packed VectorArithWrap.Shape.packed
      exact list_foldl_congr (fun acc j => by rw [vectorLanes_insert_eq, hf j]; rfl) 0 _)

@[expose] public def toLaneShape {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w) :
    VectorArithSatResult.LaneShape w :=
  ⟨g.bits, g.lanes, g.positive, g.covers, g.legal⟩

public theorem pack_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (f1 f2 : Nat → BitVec g.bits × Bool) (hf : ∀ i, f1 i = f2 i) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.pack g f1 =
    VectorArithSatResult.pack (toLaneShape g) f2 := by
  have h : f1 = f2 := funext hf
  subst h
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.pack
    VectorArithSatResult.pack
  refine Prod.ext ?_ rfl
  exact list_foldl_congr (fun acc i => vectorLanes_insert_eq acc i g.bits (f1 i).1) 0 _

public theorem laneShape_scalar_eq (size : BitVec 2) :
    toLaneShape
      (IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape.scalar size) =
    VectorArithSatResult.LaneShape.scalar size := rfl

public theorem laneShape_vector_eq {wide : Bool}
    (l : IsaWitness.Forms.Impl.Forms.VectorPermute.Layout wide) :
    toLaneShape
      (IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape.vector l) =
    VectorArithSatResult.LaneShape.vector (toLayout l) := by
  cases l <;> rfl

public theorem lowBits_eq (size : Nat) (x : Int) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.lowBits size x =
    VectorArithWrap.lowBits size x := rfl

public theorem extendedLane_eq {n : Nat} (unsigned : Bool) (x : BitVec n) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.extendedLane unsigned x =
    VectorArithSatResult.extendedLane unsigned x := rfl

public theorem clip_eq (w : Nat) (unsigned : Bool) (x : Int) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.clip w unsigned x =
    VectorArithSatResult.clip w unsigned x := rfl

public theorem roundRight_eq (x : Int) (w : Nat) (r : Bool) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.roundRight x w r =
    VectorArithSatResult.roundRight x w r := rfl

public theorem bareSites_eq (unsigned : Bool) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.bareSites unsigned =
    VectorArithSatResult.bareSites unsigned := rfl

public theorem satSites_eq (unsigned : Bool) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.satSites unsigned =
    VectorArithSatResult.satSites unsigned := rfl

end IsaWitness.Release.FormsStep.VectorArithKit

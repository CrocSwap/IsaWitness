/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit

/-! # Release.FormsStep.VectorArithSatKit2: `value_eq` lemmas for
    `SatIndexedHigh`, `SatLong`, `SatNarrow` kernels (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatKit2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit

@[expose] public def toIndexSource {esize : Nat}
    (s : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingIndex.Source esize) :
    VectorArithSatIndexedHighKernel.SaturatingIndex.Source esize :=
  ⟨s.wide, s.index, s.within, s.register⟩

public theorem indexSourceValue_eq {esize : Nat}
    (s : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingIndex.Source esize)
    (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingIndex.sourceValue s r =
    VectorArithSatIndexedHighKernel.SaturatingIndex.sourceValue (toIndexSource s) r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingIndex.sourceValue
    VectorArithSatIndexedHighKernel.SaturatingIndex.sourceValue
  exact congrArg BitVec.toInt (vectorLanes_element_eq _ _ _)

public theorem indexedMulHigh_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (round : Bool)
    (src : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingIndex.Source g.bits)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.IndexedMulHigh.value g round src d n r =
    VectorArithSatIndexedHighKernel.IndexedMulHigh.value
      (toLaneShape g) round (toIndexSource src) d n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.IndexedMulHigh.value
    VectorArithSatIndexedHighKernel.IndexedMulHigh.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.IndexedMulHigh.lane
    VectorArithSatIndexedHighKernel.IndexedMulHigh.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.IndexedMulHigh.calculate
    VectorArithSatIndexedHighKernel.IndexedMulHigh.calculate
  rw [vectorLanes_element_eq, indexSourceValue_eq, clip_eq]
  rfl

public theorem indexedMulHighAcc_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (rounding sub_op : Bool)
    (src : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingIndex.Source g.bits)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.IndexedMulHighAcc.value
      g rounding sub_op src d n r =
    VectorArithSatIndexedHighKernel.IndexedMulHighAcc.value
      (toLaneShape g) rounding sub_op (toIndexSource src) d n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.IndexedMulHighAcc.value
    VectorArithSatIndexedHighKernel.IndexedMulHighAcc.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.IndexedMulHighAcc.lane
    VectorArithSatIndexedHighKernel.IndexedMulHighAcc.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.IndexedMulHighAcc.calculate
    VectorArithSatIndexedHighKernel.IndexedMulHighAcc.calculate
  rw [vectorLanes_element_eq, vectorLanes_element_eq, indexSourceValue_eq, clip_eq]
  rfl

@[expose] public def toLongGeom {w : Nat} :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingLong.Geometry w →
    VectorArithSatLongKernel.SaturatingLong.Geometry w
  | .scalarHalf => .scalarHalf
  | .scalarWord => .scalarWord
  | .vectorHalf h => .vectorHalf h
  | .vectorWord h => .vectorWord h

private theorem longRead_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingLong.Geometry w)
    (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    g.read n r = (toLongGeom g).read n r := by
  cases g with
  | scalarHalf | scalarWord => rfl
  | vectorHalf h | vectorWord h =>
    cases h <;> (
      unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingLong.Geometry.read
        VectorArithSatLongKernel.SaturatingLong.Geometry.read
      first | rfl | exact vectorLanes_element_eq _ _ _)

public theorem longMul_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingLong.Geometry w)
    (mReg d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMul.value g mReg d n r =
    VectorArithSatLongKernel.LongMul.value (toLongGeom g) mReg d n r := by
  cases g <;> (
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMul.value
      VectorArithSatLongKernel.LongMul.value
    refine pack_eq _ _ _ (fun i => ?_)
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMul.lane
      VectorArithSatLongKernel.LongMul.lane
    rw [longRead_eq, longRead_eq, vectorLanes_element_eq, vectorLanes_element_eq]; dsimp only;
      rw [clip_eq]
    rfl)

public theorem longMulAcc_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingLong.Geometry w)
    (sub_op : Bool) (mReg d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMulAcc.value g sub_op mReg d n r =
    VectorArithSatLongKernel.LongMulAcc.value (toLongGeom g) sub_op mReg d n r := by
  cases g <;> (
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMulAcc.value
      VectorArithSatLongKernel.LongMulAcc.value
    refine pack_eq _ _ _ (fun i => ?_)
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMulAcc.lane
      VectorArithSatLongKernel.LongMulAcc.lane
    rw [longRead_eq, longRead_eq, vectorLanes_element_eq, vectorLanes_element_eq,
      vectorLanes_element_eq]; dsimp only; rw [clip_eq]
    rfl)

public theorem longMulIndexed_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingLong.Geometry w)
    (src : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingIndex.Source g.bits)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMulIndexed.value g src d n r =
    VectorArithSatLongKernel.LongMulIndexed.value
      (toLongGeom g) (by cases g <;> exact toIndexSource src) d n r := by
  cases g <;> (
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMulIndexed.value
      VectorArithSatLongKernel.LongMulIndexed.value
    refine pack_eq _ _ _ (fun i => ?_)
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMulIndexed.lane
      VectorArithSatLongKernel.LongMulIndexed.lane
    rw [longRead_eq, indexSourceValue_eq, vectorLanes_element_eq]; dsimp only; rw [clip_eq]
    rfl)

public theorem longMulAccIndexed_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingLong.Geometry w)
    (sub_op : Bool)
    (src : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingIndex.Source g.bits)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMulAccIndexed.value g sub_op src d n r =
    VectorArithSatLongKernel.LongMulAccIndexed.value
      (toLongGeom g) sub_op (by cases g <;> exact toIndexSource src) d n r := by
  cases g <;> (
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMulAccIndexed.value
      VectorArithSatLongKernel.LongMulAccIndexed.value
    refine pack_eq _ _ _ (fun i => ?_)
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.LongMulAccIndexed.lane
      VectorArithSatLongKernel.LongMulAccIndexed.lane
    rw [longRead_eq, indexSourceValue_eq, vectorLanes_element_eq, vectorLanes_element_eq];
      dsimp only; rw [clip_eq]
    rfl)

@[expose] public def toPlacement {s f : Nat} :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Placement s f →
    VectorArithSatNarrowKernel.Placement s f
  | .low legal bound => .low legal bound
  | .high => .high

@[expose] public def toNarrowGeom {f : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Geometry f) :
    VectorArithSatNarrowKernel.Geometry f :=
  ⟨g.small, toLaneShape g.lanes, g.sourceWidth, toPlacement g.placement, g.legal⟩

private theorem placementValue_eq {s f : Nat}
    (p : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Placement s f)
    (d : Fin 32) (v : BitVec s) (r : IsaWitness.ModelIface.Model.Regs) :
    p.value d v r = (toPlacement p).value d v r := by
  cases p <;> rfl

public theorem extract_value_eq {f : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Geometry f)
    (is_unsigned : Bool) (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Extract.value
      g is_unsigned d n r =
    VectorArithSatNarrowKernel.Extract.value (toNarrowGeom g) is_unsigned d n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Extract.value
    VectorArithSatNarrowKernel.Extract.value
  have hp : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.pack g.lanes
      (IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Extract.lane
        g.lanes.bits is_unsigned (IsaWitness.Forms.Impl.SimdReg.readV n (2 * g.small) r)) =
      VectorArithSatResult.pack (toLaneShape g.lanes)
      (VectorArithSatNarrowKernel.Extract.lane
        (toLaneShape g.lanes).bits is_unsigned
        (IsaWitness.Std.SimdReg.readV n (2 * g.small) r)) := by
    refine pack_eq g.lanes _ _ (fun i => ?_)
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Extract.lane
      VectorArithSatNarrowKernel.Extract.lane
    rw [vectorLanes_element_eq]; dsimp only; rw [extendedLane_eq, clip_eq]
    rfl
  dsimp only [toNarrowGeom]
  rw [hp, placementValue_eq]

public theorem extractUnsigned_value_eq {f : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Geometry f)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.ExtractUnsigned.value
      g d n r =
    VectorArithSatNarrowKernel.ExtractUnsigned.value (toNarrowGeom g) d n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.ExtractUnsigned.value
    VectorArithSatNarrowKernel.ExtractUnsigned.value
  have hp : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.pack g.lanes
      (IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.ExtractUnsigned.lane
        g.lanes.bits (IsaWitness.Forms.Impl.SimdReg.readV n (2 * g.small) r)) =
      VectorArithSatResult.pack (toLaneShape g.lanes)
      (VectorArithSatNarrowKernel.ExtractUnsigned.lane
        (toLaneShape g.lanes).bits (IsaWitness.Std.SimdReg.readV n (2 * g.small) r)) := by
    refine pack_eq g.lanes _ _ (fun i => ?_)
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.ExtractUnsigned.lane
      VectorArithSatNarrowKernel.ExtractUnsigned.lane
    rw [vectorLanes_element_eq]; dsimp only; rw [clip_eq]
    rfl
  dsimp only [toNarrowGeom]
  rw [hp, placementValue_eq]


public theorem shift_value_eq {f : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Geometry f)
    (round : Bool) (shift : VectorArithSatNarrowKernel.Shift) (is_unsigned : Bool)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Shift.value
      g round shift is_unsigned d n r =
    VectorArithSatNarrowKernel.Shift.value (toNarrowGeom g) round shift is_unsigned d n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Shift.value
    VectorArithSatNarrowKernel.Shift.value
  have hp : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.pack g.lanes
      (IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Shift.lane
        g.lanes.bits round shift is_unsigned
        (IsaWitness.Forms.Impl.SimdReg.readV n (g.small * 2) r)) =
      VectorArithSatResult.pack (toLaneShape g.lanes)
      (VectorArithSatNarrowKernel.Shift.lane
        (toLaneShape g.lanes).bits round shift is_unsigned
        (IsaWitness.Std.SimdReg.readV n (g.small * 2) r)) := by
    refine pack_eq g.lanes _ _ (fun i => ?_)
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Shift.lane
      VectorArithSatNarrowKernel.Shift.lane
    rw [vectorLanes_element_eq]; dsimp only; rw [extendedLane_eq, clip_eq]
    rfl
  dsimp only [toNarrowGeom]
  rw [hp, placementValue_eq]

public theorem shiftUnsigned_value_eq {f : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Geometry f)
    (round : Bool) (shift : VectorArithSatNarrowKernel.Shift)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.ShiftUnsigned.value
      g round shift d n r =
    VectorArithSatNarrowKernel.ShiftUnsigned.value (toNarrowGeom g) round shift d n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.ShiftUnsigned.value
    VectorArithSatNarrowKernel.ShiftUnsigned.value
  have hp : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.pack g.lanes
      (IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.ShiftUnsigned.lane
        g.lanes.bits round shift
        (IsaWitness.Forms.Impl.SimdReg.readV n (g.small * 2) r)) =
      VectorArithSatResult.pack (toLaneShape g.lanes)
      (VectorArithSatNarrowKernel.ShiftUnsigned.lane
        (toLaneShape g.lanes).bits round shift
        (IsaWitness.Std.SimdReg.readV n (g.small * 2) r)) := by
    refine pack_eq g.lanes _ _ (fun i => ?_)
    unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.ShiftUnsigned.lane
      VectorArithSatNarrowKernel.ShiftUnsigned.lane
    rw [vectorLanes_element_eq]; dsimp only; rw [clip_eq]
    rfl
  dsimp only [toNarrowGeom]
  rw [hp, placementValue_eq]


public theorem narrowGeom_scalar_eq (sz : BitVec 2) :
    toNarrowGeom
      (IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Geometry.scalar sz) =
    VectorArithSatNarrowKernel.Geometry.scalar sz := rfl

public theorem narrowGeom_vector_eq (high : Bool)
    (l : IsaWitness.Forms.Impl.Forms.VectorPermute.Layout false) :
    toNarrowGeom
      (IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingNarrow.Geometry.vector high l) =
    VectorArithSatNarrowKernel.Geometry.vector high (toLayout l) := by
  cases high <;> cases l <;> rfl

end IsaWitness.Release.FormsStep.VectorArithSatKit2

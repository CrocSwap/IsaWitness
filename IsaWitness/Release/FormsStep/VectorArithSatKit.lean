/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithKit

/-! # Release.FormsStep.VectorArithSatKit: `value_eq` / `sites_eq` lemmas for
    `VectorArithSatKernelA` and `VectorArithSatKernelB` (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatKit
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit

public theorem satNegAbs_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (neg : Bool) (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatNegAbs.value g neg n r =
    VectorArithSatKernelA.SatNegAbs.value (toLaneShape g) neg n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatNegAbs.value
    VectorArithSatKernelA.SatNegAbs.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatNegAbs.lane
    VectorArithSatKernelA.SatNegAbs.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatNegAbs.input
    VectorArithSatKernelA.SatNegAbs.input
  rw [vectorLanes_element_eq, clip_eq]
  rfl

public theorem satAdd_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (is_unsigned : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatAdd.value g is_unsigned n m r =
    VectorArithSatKernelA.SatAdd.value (toLaneShape g) is_unsigned n m r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatAdd.value
    VectorArithSatKernelA.SatAdd.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatAdd.lane
    VectorArithSatKernelA.SatAdd.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatAdd.input
    VectorArithSatKernelA.SatAdd.input
  rw [vectorLanes_element_eq, vectorLanes_element_eq, extendedLane_eq, extendedLane_eq, clip_eq]
  rfl

public theorem satSub_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (is_unsigned : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatSub.value g is_unsigned n m r =
    VectorArithSatKernelA.SatSub.value (toLaneShape g) is_unsigned n m r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatSub.value
    VectorArithSatKernelA.SatSub.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatSub.lane
    VectorArithSatKernelA.SatSub.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatSub.input
    VectorArithSatKernelA.SatSub.input
  rw [vectorLanes_element_eq, vectorLanes_element_eq, extendedLane_eq, extendedLane_eq, clip_eq]
  rfl

public theorem satMixedAdd_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (is_unsigned : Bool) (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatMixedAdd.value g is_unsigned d n r =
    VectorArithSatKernelA.SatMixedAdd.value (toLaneShape g) is_unsigned d n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatMixedAdd.value
    VectorArithSatKernelA.SatMixedAdd.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatMixedAdd.lane
    VectorArithSatKernelA.SatMixedAdd.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatMixedAdd.input
    VectorArithSatKernelA.SatMixedAdd.input
  rw [vectorLanes_element_eq, vectorLanes_element_eq, extendedLane_eq, extendedLane_eq, clip_eq]
  rfl

public theorem variableShift_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (rounding saturating is_unsigned : Bool) (n m : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.VariableShift.value g rounding saturating
      is_unsigned n m r =
    VectorArithSatKernelB.VariableShift.value (toLaneShape g) rounding saturating
      is_unsigned n m r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.VariableShift.value
    VectorArithSatKernelB.VariableShift.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.VariableShift.lane
    VectorArithSatKernelB.VariableShift.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.VariableShift.input
    VectorArithSatKernelB.VariableShift.input
  rw [vectorLanes_element_eq, vectorLanes_element_eq, extendedLane_eq]
  cases saturating <;> (simp only [clip_eq, lowBits_eq]; rfl)

public theorem mulHigh_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (rounding : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.MulHigh.value g rounding n m r =
    VectorArithSatKernelB.MulHigh.value (toLaneShape g) rounding n m r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.MulHigh.value
    VectorArithSatKernelB.MulHigh.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.MulHigh.lane
    VectorArithSatKernelB.MulHigh.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.MulHigh.input
    VectorArithSatKernelB.MulHigh.input
  rw [vectorLanes_element_eq, vectorLanes_element_eq, clip_eq]
  rfl

public theorem mulHighAcc_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (rounding sub_op : Bool) (d n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.MulHighAcc.value g rounding sub_op d n m r =
    VectorArithSatKernelB.MulHighAcc.value (toLaneShape g) rounding sub_op d n m r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.MulHighAcc.value
    VectorArithSatKernelB.MulHighAcc.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.MulHighAcc.lane
    VectorArithSatKernelB.MulHighAcc.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.MulHighAcc.input
    VectorArithSatKernelB.MulHighAcc.input
  rw [vectorLanes_element_eq, vectorLanes_element_eq, vectorLanes_element_eq, clip_eq]
  rfl

public theorem satImmLeft_value_eq {w : Nat}
    (g : IsaWitness.Forms.Impl.Forms.VectorArithmetic.SaturatingResult.LaneShape w)
    (shift : Int) (src_unsigned dst_unsigned : Bool) (n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatImmediateLeft.value g shift src_unsigned
      dst_unsigned n r =
    VectorArithSatKernelB.SatImmediateLeft.value (toLaneShape g) shift src_unsigned
      dst_unsigned n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatImmediateLeft.value
    VectorArithSatKernelB.SatImmediateLeft.value
  refine pack_eq g _ _ (fun i => ?_)
  unfold IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatImmediateLeft.lane
    VectorArithSatKernelB.SatImmediateLeft.lane
    IsaWitness.Forms.Impl.Forms.VectorArithmetic.SatImmediateLeft.input
    VectorArithSatKernelB.SatImmediateLeft.input
  rw [vectorLanes_element_eq, extendedLane_eq, clip_eq]
  rfl

end IsaWitness.Release.FormsStep.VectorArithSatKit

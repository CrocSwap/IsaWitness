/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithBasicKit

/-! # Release.FormsStep.VectorArithMulKit: shared value/geometry bridges for Wave 2A
    non-Sat VectorArithmetic Mul forms (19 forms: MulVec, MulElt, MulLongVec,
    MulLongElt1, MulLongElt2) (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithMulKit
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit

public theorem mulVecIntValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.Multiply.value (.vector l) (.integer l.bits) n m r =
    VectorArithMulVec.Multiply.value (.vector (toLayout l)) (.integer (toLayout l).bits) n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.Multiply.value VectorArithMulVec.Multiply.value
    exact shape_packed_eq (.vector _) _ _ (fun i => by
      unfold Forms.VectorArithmetic.Multiply.lane VectorArithMulVec.Multiply.lane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem mulVecPolyValue_eq (wide : Bool)
    (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.Multiply.value (.vector (.byte wide)) .polynomial n m r =
    VectorArithMulVec.Multiply.value (.vector (.byte wide)) .polynomial n m r := by
  unfold Forms.VectorArithmetic.Multiply.value VectorArithMulVec.Multiply.value
  exact shape_packed_eq (.vector (.byte wide)) _ _ (fun i => by
    unfold Forms.VectorArithmetic.Multiply.lane VectorArithMulVec.Multiply.lane
    rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl)

public theorem mlaVecValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (sub : Bool) (d n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.MultiplyAccumulate.value (.vector l) sub d n m r =
    VectorArithMulVec.MultiplyAccumulate.value (.vector (toLayout l)) sub d n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.MultiplyAccumulate.value
      VectorArithMulVec.MultiplyAccumulate.value
    exact shape_packed_eq (.vector _) _ _ (fun i => by
      unfold Forms.VectorArithmetic.MultiplyAccumulate.lane
        Forms.VectorArithmetic.MultiplyAccumulate.product
        VectorArithMulVec.MultiplyAccumulate.lane
        VectorArithMulVec.MultiplyAccumulate.product
      rw [vectorLanes_element_eq, vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

@[expose] public def toMulSource {w : Nat} {g : Forms.VectorArithmetic.Shape w}
    (s : Forms.VectorArithmetic.IndexedMultiplyAccumulate.Source g) :
    VectorArithMulEltKernel.IndexedMultiplyAccumulate.Source (toShape g) where
  wide := s.wide
  index := s.index
  within := by rw [shape_bits_eq]; exact s.within
  register := s.register

public theorem mulEltValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (src : Forms.VectorArithmetic.IndexedMultiplyAccumulate.Source (.vector l))
    (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.IndexedMultiply.value (.vector l) src n r =
    VectorArithMulEltKernel.IndexedMultiply.value (.vector (toLayout l)) (toMulSource src) n r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.IndexedMultiply.value
      VectorArithMulEltKernel.IndexedMultiply.value
    exact shape_packed_eq (.vector _) _ _ (fun i => by
      unfold Forms.VectorArithmetic.IndexedMultiply.product
        Forms.VectorArithmetic.IndexedMultiply.sourceValue
        VectorArithMulEltKernel.IndexedMultiply.product
        VectorArithMulEltKernel.IndexedMultiply.sourceValue
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem mlaEltValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (src : Forms.VectorArithmetic.IndexedMultiplyAccumulate.Source (.vector l))
    (sub : Bool) (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.IndexedMultiplyAccumulate.value (.vector l) src sub d n r =
    VectorArithMulEltKernel.IndexedMultiplyAccumulate.value (.vector (toLayout l))
      (toMulSource src) sub d n r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.IndexedMultiplyAccumulate.value
      VectorArithMulEltKernel.IndexedMultiplyAccumulate.value
    exact shape_packed_eq (.vector _) _ _ (fun i => by
      unfold Forms.VectorArithmetic.IndexedMultiplyAccumulate.lane
        Forms.VectorArithmetic.IndexedMultiplyAccumulate.product
        Forms.VectorArithmetic.IndexedMultiplyAccumulate.sourceValue
        VectorArithMulEltKernel.IndexedMultiplyAccumulate.lane
        VectorArithMulEltKernel.IndexedMultiplyAccumulate.product
        VectorArithMulEltKernel.IndexedMultiplyAccumulate.sourceValue
      rw [vectorLanes_element_eq, vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem mulLongVecValue_eq (l : Forms.VectorPermute.Layout false)
    (uns high : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.MultiplyLongVector.value l uns high n m r =
    VectorArithMulLongVec.MultiplyLongVector.value (toLayout l) uns high n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.MultiplyLongVector.value
      Forms.VectorArithmetic.MultiplyLongVector.result
      VectorArithMulLongVec.MultiplyLongVector.value
      VectorArithMulLongVec.MultiplyLongVector.result
    exact list_foldl_congr (fun acc i => by
      rw [vectorLanes_insert_eq]
      unfold Forms.VectorArithmetic.MultiplyLongVector.laneValue
        Forms.VectorArithmetic.MultiplyLongVector.operand
        VectorArithMulLongVec.MultiplyLongVector.laneValue
        VectorArithMulLongVec.MultiplyLongVector.operand
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl) 0 _)

public theorem mlaLongVecValue_eq (l : Forms.VectorPermute.Layout false)
    (sub uns high : Bool) (d n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.MultiplyLongAccumulateVector.value l sub uns high d n m r =
    VectorArithMulLongVec.MultiplyLongAccumulateVector.value (toLayout l) sub uns high d n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.MultiplyLongAccumulateVector.value
      Forms.VectorArithmetic.MultiplyLongAccumulateVector.result
      VectorArithMulLongVec.MultiplyLongAccumulateVector.value
      VectorArithMulLongVec.MultiplyLongAccumulateVector.result
    exact list_foldl_congr (fun acc i => by
      rw [vectorLanes_insert_eq]
      unfold Forms.VectorArithmetic.MultiplyLongAccumulateVector.lane
        Forms.VectorArithmetic.MultiplyLongVector.laneValue
        Forms.VectorArithmetic.MultiplyLongVector.operand
        VectorArithMulLongVec.MultiplyLongAccumulateVector.lane
        VectorArithMulLongVec.MultiplyLongVector.laneValue
        VectorArithMulLongVec.MultiplyLongVector.operand
      rw [vectorLanes_element_eq, vectorLanes_element_eq, vectorLanes_element_eq]; rfl) 0 _)

public theorem mulLongEltValue_eq (l : Forms.VectorPermute.Layout false)
    (src : Forms.VectorArithmetic.IndexedMultiplyAccumulate.Source (.vector l))
    (mode : Option Bool) (uns high : Bool) (d n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.IndexedMultiplyLong.value l src mode uns high d n r =
    VectorArithMulEltKernel.IndexedMultiplyLong.value (toLayout l) (toMulSource src)
      mode uns high d n r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.IndexedMultiplyLong.value
      Forms.VectorArithmetic.IndexedMultiplyLong.result
      VectorArithMulEltKernel.IndexedMultiplyLong.value
      VectorArithMulEltKernel.IndexedMultiplyLong.result
    exact list_foldl_congr (fun acc i => by
      rw [vectorLanes_insert_eq]
      unfold Forms.VectorArithmetic.IndexedMultiplyLong.lane
        Forms.VectorArithmetic.IndexedMultiplyLong.product
        Forms.VectorArithmetic.MultiplyLongVector.operand
        VectorArithMulEltKernel.IndexedMultiplyLong.lane
        VectorArithMulEltKernel.IndexedMultiplyLong.product
        VectorArithMulLongVec.MultiplyLongVector.operand
      rw [vectorLanes_element_eq, vectorLanes_element_eq, vectorLanes_element_eq]; rfl) 0 _)

end IsaWitness.Release.FormsStep.VectorArithMulKit

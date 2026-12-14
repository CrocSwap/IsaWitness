/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithBasicKit

/-! # Release.FormsStep.VectorArithReduceDispKit: shared value/geometry bridges for Wave 2B
    non-Sat VectorArithmetic forms (30 forms: Reduce 6, ReduceMax 4, Resize 6, Disparate 12,
    ShiftLong 2) (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithReduceDispKit
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit

public theorem partsRead_eq (high : Bool) (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.Parts.read high n r =
    VectorArithResize.Parts.read high n r := by
  cases high <;> rfl

public theorem partsWrite_eq (high : Bool) (d : Fin 32) (v : BitVec 64)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.Parts.write high d v r =
    VectorArithResize.Parts.write high d v r := by
  cases high <;> rfl

public theorem readPart_eq (high : Bool) (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.Parts.read high n r =
    VectorArithDisparateKernel.readPart high n r := by
  cases high <;> rfl

public theorem longReduceValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (uns : Bool) (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    (by cases l <;> rfl : BitVec (2 * l.bits) = BitVec (2 * (toLayout l).bits)) ▸
      Forms.VectorArithmetic.longReduceValue l uns n r =
    VectorArithReduce.longReduceValue (toLayout l) uns n r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.longReduceValue Forms.VectorArithmetic.wideSum
      VectorArithReduce.longReduceValue VectorArithReduce.wideSum
    dsimp only [toLayout, Forms.VectorPermute.Layout.bits, VectorPermute.Layout.bits,
      Forms.VectorPermute.Layout.lanes, VectorPermute.Layout.lanes]
    rw [lowBits_eq, vectorLanes_element_eq]
    congr 1)

public theorem widenPairValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (acc uns : Bool) (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.widenPairValue l acc uns d n r =
    VectorArithReduce.widenPairValue (toLayout l) acc uns d n r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.widenPairValue Forms.VectorArithmetic.widenFold
      VectorArithReduce.widenPairValue VectorArithReduce.widenFold
    exact list_foldl_congr (fun out i => by
      unfold Forms.VectorArithmetic.updatePair Forms.VectorArithmetic.widenLane
        Forms.VectorArithmetic.widenInput
        VectorArithReduce.updatePair VectorArithReduce.widenLane
        VectorArithReduce.widenInput
      rw [vectorLanes_element_eq, vectorLanes_element_eq, vectorLanes_element_eq,
        vectorLanes_insert_eq]; rfl) _ _)

public theorem extremumValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (min uns : Bool) (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    (by cases l <;> rfl : BitVec l.bits = BitVec (toLayout l).bits) ▸
      Forms.VectorArithmetic.extremumValue l min uns n r =
    VectorArithReduceMax.extremumValue (toLayout l) min uns n r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.extremumValue Forms.VectorArithmetic.foldExtremum
      VectorArithReduceMax.extremumValue VectorArithReduceMax.foldExtremum
    dsimp only [toLayout, Forms.VectorPermute.Layout.bits, VectorPermute.Layout.bits,
      Forms.VectorPermute.Layout.lanes, VectorPermute.Layout.lanes]
    rw [lowBits_eq, vectorLanes_element_eq]
    congr 1)

public theorem widenShiftValue_eq (l : Forms.VectorPermute.Layout false)
    (shift : Int) (uns high : Bool) (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.WidenShift.value l shift uns high d n r =
    VectorArithResize.WidenShift.value (toLayout l) shift uns high d n r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.WidenShift.value Forms.VectorArithmetic.WidenShift.packedResult
      VectorArithResize.WidenShift.value VectorArithResize.WidenShift.packedResult
    rw [partsRead_eq]
    exact list_foldl_congr (fun out i => by
      rw [vectorLanes_insert_eq]
      unfold Forms.VectorArithmetic.WidenShift.laneValue
        Forms.VectorArithmetic.WidenShift.elementValue
        VectorArithResize.WidenShift.laneValue
        VectorArithResize.WidenShift.elementValue
      rw [vectorLanes_element_eq]; rfl) 0 _)

public theorem widenShiftBySizeValue_eq (l : Forms.VectorPermute.Layout false)
    (uns high : Bool) (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.WidenShiftBySize.value l l.bits uns high d n r =
    VectorArithResize.WidenShift.value (toLayout l) (toLayout l).bits uns high d n r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.WidenShiftBySize.value
      Forms.VectorArithmetic.WidenShiftBySize.packedResult
      VectorArithResize.WidenShift.value VectorArithResize.WidenShift.packedResult
    rw [partsRead_eq]
    exact list_foldl_congr (fun out i => by
      rw [vectorLanes_insert_eq]
      unfold Forms.VectorArithmetic.WidenShiftBySize.laneValue
        Forms.VectorArithmetic.WidenShiftBySize.elementValue
        VectorArithResize.WidenShift.laneValue
        VectorArithResize.WidenShift.elementValue
      rw [vectorLanes_element_eq]; rfl) 0 _)

public theorem narrowValue_eq (l : Forms.VectorPermute.Layout false)
    (high : Bool) (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.Narrow.value l high d n r =
    VectorArithResize.Narrow.value (toLayout l) high d n r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.Narrow.value VectorArithResize.Narrow.value
    rw [partsWrite_eq]; congr 1)

public theorem highNarrowValue_eq (l : Forms.VectorPermute.Layout false)
    (round sub high : Bool) (d n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.HighNarrow.value l round sub high d n m r =
    VectorArithResize.HighNarrow.value (toLayout l) round sub high d n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.HighNarrow.value VectorArithResize.HighNarrow.value
    rw [partsWrite_eq]; congr 1)

public theorem absDiffLongValue_eq (l : Forms.VectorPermute.Layout false)
    (acc uns high : Bool) (d n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.AbsDiffLong.value l acc uns high d n m r =
    VectorArithDisparateKernel.absDiffLongValue (toLayout l) acc uns high d n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.AbsDiffLong.value Forms.VectorArithmetic.AbsDiffLong.result
      VectorArithDisparateKernel.absDiffLongValue VectorArithDisparateKernel.absDiffLongResult
    rw [readPart_eq, readPart_eq]
    exact list_foldl_congr (fun out i => by
      unfold Forms.VectorArithmetic.AbsDiffLong.update Forms.VectorArithmetic.AbsDiffLong.difference
        Forms.VectorArithmetic.AbsDiffLong.operands
        VectorArithDisparateKernel.absDiffLongUpdate VectorArithDisparateKernel.absDiffLongDiff
      rw [vectorLanes_element_eq, vectorLanes_element_eq, vectorLanes_element_eq,
        vectorLanes_insert_eq]; rfl) _ _)

public theorem addLongValue_eq (l : Forms.VectorPermute.Layout false)
    (sub uns high : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.WidenAdd.Long.value l sub uns high n m r =
    VectorArithDisparateKernel.addLongValue (toLayout l) sub uns high n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.WidenAdd.Long.value
        Forms.VectorArithmetic.WidenAdd.Long.packedResult
      VectorArithDisparateKernel.addLongValue
    rw [readPart_eq, readPart_eq]
    exact list_foldl_congr (fun out i => by
      rw [vectorLanes_insert_eq]
      unfold Forms.VectorArithmetic.WidenAdd.Long.laneValue
        Forms.VectorArithmetic.WidenAdd.Long.first
        Forms.VectorArithmetic.WidenAdd.Long.second Forms.VectorArithmetic.WidenAdd.Long.signedSum
        VectorArithDisparateKernel.addLongLane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl) 0 _)

public theorem addLongSignedValue_eq (l : Forms.VectorPermute.Layout false)
    (high : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.WidenAdd.LongSigned.value l high n m r =
    VectorArithDisparateKernel.addLongValue (toLayout l) false false high n m r :=
  addLongValue_eq l false false high n m r

public theorem addWideValue_eq (l : Forms.VectorPermute.Layout false)
    (sub uns high : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.WidenAdd.Wide.value l sub uns high n m r =
    VectorArithDisparateKernel.addWideValue (toLayout l) sub uns high n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.WidenAdd.Wide.value
        Forms.VectorArithmetic.WidenAdd.Wide.packedResult
      VectorArithDisparateKernel.addWideValue
    rw [readPart_eq]
    exact list_foldl_congr (fun out i => by
      rw [vectorLanes_insert_eq]
      unfold Forms.VectorArithmetic.WidenAdd.Wide.laneValue
        Forms.VectorArithmetic.WidenAdd.Wide.first
        Forms.VectorArithmetic.WidenAdd.Wide.second Forms.VectorArithmetic.WidenAdd.Wide.signedSum
        VectorArithDisparateKernel.addWideLane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl) 0 _)

end IsaWitness.Release.FormsStep.VectorArithReduceDispKit

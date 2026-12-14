/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithKit
public import IsaWitness.ModelIface.Decode.Export.FormsStepSimd

/-! # Release.FormsStep.VectorArithBasicKit: shared value/geometry bridges for Wave 1
    non-Sat VectorArithmetic forms (59 forms: Wrap, CompareReg, CompareZero, MaxDiff,
    Halving, Count, Rev, RbitAddp, UshlVec) (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit

public theorem shape_eq (scalar wide : Bool) (size : BitVec 2) :
    (Forms.VectorArithmetic.shape scalar wide size).map toShape =
    VectorArithWrap.shapeOf scalar wide size := by
  cases scalar <;> cases wide <;> rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl

public theorem pairSpec_layout_eq (wide : Bool) (size : BitVec 2) :
    (Forms.VectorArithmetic.PairSpec.layout wide size).map toLayout =
    VectorPermute.Layout.fromEncoding size wide := by
  cases wide <;> rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl

public theorem wideningLayout_eq (wide : Bool) (size : BitVec 2) :
    (Forms.VectorArithmetic.PairSpec.wideningLayout wide size).map toLayout =
    VectorArithMaxDiffKernel.wideningLayout wide size := by
  cases wide <;> rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl

public theorem reduceLayout_eq (wide : Bool) (size : BitVec 2) :
    (Forms.VectorArithmetic.PairSpec.reduceLayout wide size).map toLayout =
    VectorArithReduce.reduceLayout wide size := by
  cases wide <;> rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl

public theorem layout_packed_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (f1 : Nat → BitVec l.bits) (f2 : Nat → BitVec (toLayout l).bits)
    (hf : ∀ i, f1 i = (by cases l <;> rfl : (toLayout l).bits = l.bits) ▸ f2 i) :
    Forms.VectorPermute.packed l f1 = VectorPermute.packed (toLayout l) f2 := by
  cases l <;> (
    unfold Forms.VectorPermute.packed VectorPermute.packed
    exact list_foldl_congr (fun acc j => by rw [vectorLanes_insert_eq, hf j]; rfl) 0 _)

public theorem unaryValue_eq {w : Nat} (g : Forms.VectorArithmetic.Shape w)
    (neg : Bool) (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.unaryValue g neg n r =
    VectorArithWrap.unaryValue (toShape g) neg n r := by
  cases g with
  | scalar =>
    unfold Forms.VectorArithmetic.unaryValue VectorArithWrap.unaryValue
    exact shape_packed_eq .scalar _ _ (fun i => by
      unfold Forms.VectorArithmetic.unaryLane VectorArithWrap.unaryLane
      rw [vectorLanes_element_eq]; rfl)
  | vector l =>
    cases l <;> (
      unfold Forms.VectorArithmetic.unaryValue VectorArithWrap.unaryValue
      exact shape_packed_eq (.vector _) _ _ (fun i => by
        unfold Forms.VectorArithmetic.unaryLane VectorArithWrap.unaryLane
        rw [vectorLanes_element_eq]; rfl))

public theorem binaryValue_eq {w : Nat} (g : Forms.VectorArithmetic.Shape w)
    (sub : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.binaryValue g sub n m r =
    VectorArithWrap.binaryValue (toShape g) sub n m r := by
  cases g with
  | scalar =>
    unfold Forms.VectorArithmetic.binaryValue VectorArithWrap.binaryValue
    exact shape_packed_eq .scalar _ _ (fun i => by
      unfold Forms.VectorArithmetic.binaryLane VectorArithWrap.binaryLane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl)
  | vector l =>
    cases l <;> (
      unfold Forms.VectorArithmetic.binaryValue VectorArithWrap.binaryValue
      exact shape_packed_eq (.vector _) _ _ (fun i => by
        unfold Forms.VectorArithmetic.binaryLane VectorArithWrap.binaryLane
        rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem bitwiseShapeValue_eq {w : Nat} (g : Forms.VectorArithmetic.Shape w)
    (andTest : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.bitwiseShapeValue g andTest n m r =
    VectorArithCompareKernel.bitwiseShapeValue (toShape g) andTest n m r := by
  cases g with
  | scalar =>
    unfold Forms.VectorArithmetic.bitwiseShapeValue VectorArithCompareKernel.bitwiseShapeValue
    exact shape_packed_eq .scalar _ _ (fun i => by
      unfold Forms.VectorArithmetic.BitwiseLane Forms.VectorArithmetic.BitwiseTest
        VectorArithCompareKernel.bitwiseLane 
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl)
  | vector l =>
    cases l <;> (
      unfold Forms.VectorArithmetic.bitwiseShapeValue VectorArithCompareKernel.bitwiseShapeValue
      exact shape_packed_eq (.vector _) _ _ (fun i => by
        unfold Forms.VectorArithmetic.BitwiseLane Forms.VectorArithmetic.BitwiseTest
          VectorArithCompareKernel.bitwiseLane 
        rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem bitwiseValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (andTest : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.bitwiseValue l andTest n m r =
    VectorArithCompareKernel.bitwiseShapeValue (.vector (toLayout l)) andTest n m r := by
  exact bitwiseShapeValue_eq (.vector l) andTest n m r

public theorem orderedShapeValue_eq {w : Nat} (g : Forms.VectorArithmetic.Shape w)
    (cmpEq isUnsigned : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.orderedShapeValue g cmpEq isUnsigned n m r =
    VectorArithCompareKernel.orderedShapeValue (toShape g) cmpEq isUnsigned n m r := by
  cases g with
  | scalar =>
    unfold Forms.VectorArithmetic.orderedShapeValue VectorArithCompareKernel.orderedShapeValue
    exact shape_packed_eq .scalar _ _ (fun i => by
      unfold Forms.VectorArithmetic.OrderedLane Forms.VectorArithmetic.OrderedTest
        VectorArithCompareKernel.orderedLane 
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl)
  | vector l =>
    cases l <;> (
      unfold Forms.VectorArithmetic.orderedShapeValue VectorArithCompareKernel.orderedShapeValue
      exact shape_packed_eq (.vector _) _ _ (fun i => by
        unfold Forms.VectorArithmetic.OrderedLane Forms.VectorArithmetic.OrderedTest
          VectorArithCompareKernel.orderedLane 
        rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem orderedValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (cmpEq isUnsigned : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.orderedValue l cmpEq isUnsigned n m r =
    VectorArithCompareKernel.orderedShapeValue (.vector (toLayout l)) cmpEq isUnsigned n m r := by
  exact orderedShapeValue_eq (.vector l) cmpEq isUnsigned n m r

public theorem zeroShapeValue_eq {w : Nat} (g : Forms.VectorArithmetic.Shape w)
    (cmp : IsaWitness.ModelIface.Model.CompareOp) (n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.zeroShapeValue g cmp n r =
    VectorArithCompareKernel.zeroShapeValue (toShape g) cmp n r := by
  cases g with
  | scalar =>
    unfold Forms.VectorArithmetic.zeroShapeValue VectorArithCompareKernel.zeroShapeValue
    exact shape_packed_eq .scalar _ _ (fun i => by
      unfold Forms.VectorArithmetic.ZeroLane Forms.VectorArithmetic.ZeroTest
        VectorArithCompareKernel.zeroLane 
      rw [vectorLanes_element_eq]; rfl)
  | vector l =>
    cases l <;> (
      unfold Forms.VectorArithmetic.zeroShapeValue VectorArithCompareKernel.zeroShapeValue
      exact shape_packed_eq (.vector _) _ _ (fun i => by
        unfold Forms.VectorArithmetic.ZeroLane Forms.VectorArithmetic.ZeroTest
          VectorArithCompareKernel.zeroLane 
        rw [vectorLanes_element_eq]; rfl))

public theorem zeroValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (cmp : IsaWitness.ModelIface.Model.CompareOp) (n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.zeroValue l cmp n r =
    VectorArithCompareKernel.zeroShapeValue (.vector (toLayout l)) cmp n r := by
  exact zeroShapeValue_eq (.vector l) cmp n r

public theorem extremaValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (minimum isUnsigned : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.Extrema.value (.vector l) minimum isUnsigned n m r =
    VectorArithMaxDiffKernel.extremaValue (.vector (toLayout l)) minimum isUnsigned n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.Extrema.value Forms.VectorArithmetic.packBinary
      VectorArithMaxDiffKernel.extremaValue
    exact shape_packed_eq (.vector _) _ _ (fun i => by
      unfold Forms.VectorArithmetic.Extrema.laneValue VectorArithMaxDiffKernel.extremaLane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem maxPairValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (minimum isUnsigned : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.MaxPair.pairValue l minimum isUnsigned n m r =
    VectorArithMaxDiffKernel.pairValue (toLayout l) minimum isUnsigned n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.MaxPair.pairValue VectorArithMaxDiffKernel.pairValue
    exact layout_packed_eq _ _ _ (fun i => by
      unfold Forms.VectorArithmetic.MaxPair.pairLane Forms.VectorArithmetic.MaxPair.pairChoice
        Forms.VectorArithmetic.MaxPair.pairArgs VectorArithMaxDiffKernel.pairLane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem absDiffValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (accumulate isUnsigned : Bool) (d n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.AbsDiff.value (.vector l) accumulate isUnsigned d n m r =
    VectorArithMaxDiffKernel.absDiffValue (.vector (toLayout l)) accumulate isUnsigned d n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.AbsDiff.value Forms.VectorArithmetic.AbsDiff.result
      VectorArithMaxDiffKernel.absDiffValue VectorArithMaxDiffKernel.absDiffResult
    exact list_foldl_congr (fun acc j => by
      unfold Forms.VectorArithmetic.AbsDiff.update Forms.VectorArithmetic.AbsDiff.difference
        Forms.VectorArithmetic.AbsDiff.operands
        VectorArithMaxDiffKernel.absDiffUpdate VectorArithMaxDiffKernel.absDiffDiff
      rw [vectorLanes_element_eq, vectorLanes_element_eq, vectorLanes_element_eq,
        vectorLanes_insert_eq]; rfl) _ _)

public theorem halvingAddValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (isUnsigned : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.HalvingAdd.value (.vector l) isUnsigned n m r =
    VectorArithHalvingKernel.halvingAddValue (.vector (toLayout l)) isUnsigned n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.HalvingAdd.value Forms.VectorArithmetic.packBinary
      VectorArithHalvingKernel.halvingAddValue
    exact shape_packed_eq (.vector _) _ _ (fun i => by
      unfold Forms.VectorArithmetic.HalvingAdd.laneValue VectorArithHalvingKernel.halvingAddLane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem halvingSubValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (isUnsigned : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.HalvingSub.value (.vector l) isUnsigned n m r =
    VectorArithHalvingKernel.halvingSubValue (.vector (toLayout l)) isUnsigned n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.HalvingSub.value Forms.VectorArithmetic.packBinary
      VectorArithHalvingKernel.halvingSubValue
    exact shape_packed_eq (.vector _) _ _ (fun i => by
      unfold Forms.VectorArithmetic.HalvingSub.laneValue VectorArithHalvingKernel.halvingSubLane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem roundHalvingAddValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (isUnsigned : Bool) (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.RoundingHalvingAdd.value (.vector l) isUnsigned n m r =
    VectorArithHalvingKernel.roundHalvingAddValue (.vector (toLayout l)) isUnsigned n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.RoundingHalvingAdd.value Forms.VectorArithmetic.packBinary
      VectorArithHalvingKernel.roundHalvingAddValue
    exact shape_packed_eq (.vector _) _ _ (fun i => by
      unfold Forms.VectorArithmetic.RoundingHalvingAdd.laneValue
        VectorArithHalvingKernel.roundHalvingAddLane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

public theorem addPairValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.pairValue l n m r =
    VectorArithHalvingKernel.addPairValue (toLayout l) n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.pairValue VectorArithHalvingKernel.addPairValue
    exact layout_packed_eq _ _ _ (fun i => by
      unfold Forms.VectorArithmetic.pairLane VectorArithHalvingKernel.addPairLane
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl))

@[expose] public def toCountMode : Forms.VectorArithmetic.CountMode → VectorArithCount.CountMode
  | .sign => .sign
  | .zero => .zero
  | .set => .set

public theorem countValue_eq {w : Nat} (g : Forms.VectorArithmetic.Shape w)
    (mode : Forms.VectorArithmetic.CountMode) (n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.countValue g mode n r =
    VectorArithCount.countValue (toShape g) (toCountMode mode) n r := by
  cases mode <;> cases g with
  | scalar =>
    unfold Forms.VectorArithmetic.countValue VectorArithCount.countValue
    exact shape_packed_eq .scalar _ _ (fun i => by
      unfold Forms.VectorArithmetic.countLane VectorArithCount.countLane
      rw [vectorLanes_element_eq]; rfl)
  | vector l =>
    cases l <;> (
      unfold Forms.VectorArithmetic.countValue VectorArithCount.countValue
      exact shape_packed_eq (.vector _) _ _ (fun i => by
        unfold Forms.VectorArithmetic.countLane VectorArithCount.countLane
        rw [vectorLanes_element_eq]; rfl))

@[expose] public def toRevKind : Forms.VectorArithmetic.RevKind → VectorArithRev.RevKind
  | .half => .half
  | .word => .word
  | .double => .double

@[expose] public def toRevLayout {k : Forms.VectorArithmetic.RevKind} {wide : Bool} :
    Forms.VectorArithmetic.RevLayout k wide → VectorArithRev.RevLayout (toRevKind k) wide
  | .halfByte w => .halfByte w
  | .wordByte w => .wordByte w
  | .wordHalf w => .wordHalf w
  | .doubleByte w => .doubleByte w
  | .doubleHalf w => .doubleHalf w
  | .doubleWord w => .doubleWord w

public theorem revLayout_eq (k : Forms.VectorArithmetic.RevKind) (wide : Bool) (size : BitVec 2) :
    (Forms.VectorArithmetic.RevLayout.fromEncoding k wide size).map toRevLayout =
    VectorArithRev.RevLayout.fromEncoding (toRevKind k) wide size := by
  cases k <;> cases wide <;> rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rfl

public theorem revValue_eq {k : Forms.VectorArithmetic.RevKind} {wide : Bool}
    (g : Forms.VectorArithmetic.RevLayout k wide) (n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.revValue g n r =
    VectorArithRev.revValue (toRevLayout g) n r := by
  cases g <;> (
    unfold Forms.VectorArithmetic.revValue VectorArithRev.revValue
      Forms.VectorArithmetic.RevLayout.compute VectorArithRev.RevLayout.compute
    exact list_foldl_congr (fun acc p => by
      unfold Forms.VectorArithmetic.RevLayout.put VectorArithRev.RevLayout.put
      rw [vectorLanes_element_eq, vectorLanes_insert_eq]; rfl) 0 _)

public theorem rbitValue_eq (wide : Bool) (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.rbitValue wide n r =
    VectorArithRbitAddp.rbitValue wide n r := by
  cases wide <;> (
    unfold Forms.VectorArithmetic.rbitValue VectorArithRbitAddp.rbitValue
    exact shape_packed_eq (Forms.VectorArithmetic.byteShape _) _ _ (fun i => by
      unfold Forms.VectorArithmetic.rbitLane VectorArithRbitAddp.rbitLane
      rw [vectorLanes_element_eq]; rfl))

public theorem reduceSites_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide) :
    Forms.VectorArithmetic.reduceSites l = VectorArithRbitAddp.reduceSites (toLayout l) := by
  cases l <;> rfl

public theorem reduceValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    (by cases l <;> rfl : BitVec l.bits = BitVec (toLayout l).bits) ▸
      Forms.VectorArithmetic.reduceValue l n r =
    VectorArithRbitAddp.reduceValue (toLayout l) n r := by
  cases l with
  | byte => cases wide <;> rfl
  | half => cases wide <;> rfl
  | word => cases wide <;> rfl
  | doubleword => rfl

public theorem ushlValue_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (n m : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.UnsignedShift.value l n m r =
    VectorLogicalFmovUshl.UnsignedShift.value (toLayout l) n m r := by
  cases l <;> (
    unfold Forms.VectorArithmetic.UnsignedShift.value
      Forms.VectorArithmetic.UnsignedShift.packedResult
      VectorLogicalFmovUshl.UnsignedShift.value
      VectorLogicalFmovUshl.UnsignedShift.packedResult
    exact list_foldl_congr (fun acc j => by
      rw [vectorLanes_insert_eq]
      unfold Forms.VectorArithmetic.UnsignedShift.laneValue
        VectorLogicalFmovUshl.UnsignedShift.laneValue
      rw [vectorLanes_element_eq, vectorLanes_element_eq]; rfl) 0 _)


public theorem shapeProg_eq {w : Nat}
    (o1 : Option (Forms.VectorArithmetic.Shape w)) (o2 : Option (VectorArithWrap.Shape w))
    (ho : o1.map toShape = o2) (sites : List Nat) (d : Fin 32)
    (v1 : Forms.VectorArithmetic.Shape w → IsaWitness.ModelIface.Model.Regs → BitVec w)
    (v2 : VectorArithWrap.Shape w → IsaWitness.ModelIface.Model.Regs → BitVec w)
    (hv : ∀ g r, v1 g r = v2 (toShape g) r) :
    (if o1.isSome then
      Forms.Impl.VectorResult.prog sites d (fun r => match o1 with | none => 0 | some g => v1 g r)
    else Prog.raise (fun _ => .Error_Undefined ())) =
    (if o2.isSome then
      Std.VectorResult.prog sites d (fun r => match o2 with | none => 0 | some g => v2 g r)
    else Prog.raise (fun _ => .Error_Undefined ())) := by
  subst ho
  cases o1 with
  | none => rfl
  | some g =>
    simp only [Option.map, Option.isSome_some, ↓reduceIte]
    exact vectorResult_prog_eq sites d (fun r => hv g r)

public theorem pairShapeProg_eq {wide : Bool}
    (o1 : Option (Forms.VectorPermute.Layout wide))
    (o2 : Option (VectorArithWrap.Shape (VectorLogical.dataSize wide)))
    (ho : o1.map (fun l => VectorArithWrap.Shape.vector (toLayout l)) = o2)
    (sites : List Nat) (d : Fin 32)
    (v1 : Forms.VectorPermute.Layout wide →
      IsaWitness.ModelIface.Model.Regs → BitVec (VectorLogical.dataSize wide))
    (v2 : VectorArithWrap.Shape (VectorLogical.dataSize wide) →
      IsaWitness.ModelIface.Model.Regs → BitVec (VectorLogical.dataSize wide))
    (hv : ∀ l r, v1 l r = v2 (.vector (toLayout l)) r) :
    (match o1 with
    | none => Prog.raise (fun _ => .Error_Undefined ())
    | some l => Forms.Impl.VectorResult.prog sites d (v1 l)) =
    (if o2.isSome then
      Std.VectorResult.prog sites d (fun r => match o2 with | none => 0 | some g => v2 g r)
    else Prog.raise (fun _ => .Error_Undefined ())) := by
  subst ho
  cases o1 with
  | none => rfl
  | some l =>
    simp only [Option.map, Option.isSome_some, ↓reduceIte]
    exact vectorResult_prog_eq sites d (fun r => hv l r)

public theorem pairLayoutProg_eq {wide : Bool}
    (o1 : Option (Forms.VectorPermute.Layout wide))
    (o2 : Option (VectorPermute.Layout wide))
    (ho : o1.map toLayout = o2)
    (sites : List Nat) (d : Fin 32)
    (v1 : Forms.VectorPermute.Layout wide →
      IsaWitness.ModelIface.Model.Regs → BitVec (VectorLogical.dataSize wide))
    (v2 : VectorPermute.Layout wide →
      IsaWitness.ModelIface.Model.Regs → BitVec (VectorLogical.dataSize wide))
    (hv : ∀ l r, v1 l r = v2 (toLayout l) r) :
    (match o1 with
    | none => Prog.raise (fun _ => .Error_Undefined ())
    | some l => Forms.Impl.VectorResult.prog sites d (v1 l)) =
    (match o2 with
    | none => Prog.raise (fun _ => .Error_Undefined ())
    | some l => Std.VectorResult.prog sites d (v2 l)) := by
  subst ho
  cases o1 with
  | none => rfl
  | some l =>
    simp only [Option.map]
    exact vectorResult_prog_eq sites d (fun r => hv l r)

end IsaWitness.Release.FormsStep.VectorArithBasicKit

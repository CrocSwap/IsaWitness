/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithBasicKit

/-! # Release.FormsStep.VectorArithWave3Kit: shared value/geometry bridges for
    VectorArithmetic Wave 3 (ShiftLeft, ShiftRight, ShiftNarrow, Dot, MatRecip; D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithWave3Kit
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit

public theorem bit4_cases (v : BitVec 4) :
    v = 0#4 ∨ v = 1#4 ∨ v = 2#4 ∨ v = 3#4 ∨ v = 4#4 ∨ v = 5#4 ∨ v = 6#4 ∨ v = 7#4 ∨
    v = 8#4 ∨ v = 9#4 ∨ v = 10#4 ∨ v = 11#4 ∨ v = 12#4 ∨ v = 13#4 ∨ v = 14#4 ∨ v = 15#4 := by
  have h : v.toNat < 16 := v.isLt
  match hv : v.toNat with
  | 0 => exact Or.inl (BitVec.eq_of_toNat_eq hv)
  | 1 => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv))
  | 2 => exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv)))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv))))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv)))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv))))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (BitVec.eq_of_toNat_eq hv)))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (BitVec.eq_of_toNat_eq hv))))))))
  | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (BitVec.eq_of_toNat_eq hv)))))))))
  | 9 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (BitVec.eq_of_toNat_eq hv))))))))))
  | 10 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (BitVec.eq_of_toNat_eq hv)))))))))))
  | 11 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv))))))))))))
  | 12 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv)))))))))))))
  | 13 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv))))))))))))))
  | 14 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv)))))))))))))))
  | 15 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq hv)))))))))))))))
  | n + 16 => omega

public theorem shiftLeftScalar_value_eq {w : Nat}
    (g : Forms.VectorArithmetic.Shape w) (sh : Int) (n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.ShiftLeftScalar.value g sh n r =
      VectorArithShiftLeftKernel.ShiftLeftScalar.value (toShape g) sh n r := by
  unfold Forms.VectorArithmetic.ShiftLeftScalar.value
    VectorArithShiftLeftKernel.ShiftLeftScalar.value
  refine shape_packed_eq g _ _ (fun i => ?_)
  cases g with
  | scalar =>
    unfold Forms.VectorArithmetic.ShiftLeftScalar.lane
      VectorArithShiftLeftKernel.ShiftLeftScalar.lane
    simp only [vectorLanes_element_eq]; rfl
  | vector l =>
    cases l <;> (
      unfold Forms.VectorArithmetic.ShiftLeftScalar.lane
        VectorArithShiftLeftKernel.ShiftLeftScalar.lane
      simp only [vectorLanes_element_eq]; rfl)

public theorem shiftLeft_value_eq {wide : Bool}
    (l : Forms.VectorPermute.Layout wide) (sh : Int) (n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.ShiftLeft.value l sh n r =
      VectorArithShiftLeftKernel.ShiftLeft.value (toLayout l) sh n r := by
  unfold Forms.VectorArithmetic.ShiftLeft.value VectorArithShiftLeftKernel.ShiftLeft.value
  cases l <;> (
    refine layout_packed_eq _ _ _ (fun i => ?_)
    unfold Forms.VectorArithmetic.ShiftLeft.lane VectorArithShiftLeftKernel.ShiftLeft.lane
    simp only [vectorLanes_element_eq]; rfl)

public theorem shiftInsert_value_eq {w : Nat}
    (g : Forms.VectorArithmetic.Shape w) (right : Bool) (sh : Int) (d n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.ShiftInsert.value g right sh d n r =
      VectorArithShiftLeftKernel.ShiftInsert.value (toShape g) right sh d n r := by
  unfold Forms.VectorArithmetic.ShiftInsert.value VectorArithShiftLeftKernel.ShiftInsert.value
  refine shape_packed_eq g _ _ (fun i => ?_)
  cases g with
  | scalar =>
    unfold Forms.VectorArithmetic.ShiftInsert.lane VectorArithShiftLeftKernel.ShiftInsert.lane
      Forms.VectorArithmetic.ShiftInsert.mask VectorArithShiftLeftKernel.ShiftInsert.mask
      Forms.VectorArithmetic.ShiftInsert.shiftBits VectorArithShiftLeftKernel.ShiftInsert.shiftBits
    simp only [vectorLanes_element_eq]; rfl
  | vector l =>
    cases l <;> (
      unfold Forms.VectorArithmetic.ShiftInsert.lane VectorArithShiftLeftKernel.ShiftInsert.lane
        Forms.VectorArithmetic.ShiftInsert.mask VectorArithShiftLeftKernel.ShiftInsert.mask
        Forms.VectorArithmetic.ShiftInsert.shiftBits
          VectorArithShiftLeftKernel.ShiftInsert.shiftBits
      simp only [vectorLanes_element_eq]; rfl)

private theorem shifted_eq (x : Int) (sh : Forms.VectorArithmetic.UnsignedRightShift.Shift)
    (round : Bool) :
    Forms.VectorArithmetic.UnsignedRightShift.shifted x sh round =
      VectorArithShiftRightKernel.shiftedInt x sh.1 round := by
  unfold Forms.VectorArithmetic.UnsignedRightShift.shifted
    VectorArithShiftRightKernel.shiftedInt
  cases round <;> rfl

public theorem shiftRight_value_eq {w : Nat}
    (g : Forms.VectorArithmetic.Shape w)
    (sh : Forms.VectorArithmetic.UnsignedRightShift.Shift) (acc round unsign : Bool)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.UnsignedRightShift.valueFor g sh acc round unsign d n r =
      VectorArithShiftRightKernel.shiftRightValue (toShape g) sh.1 acc round unsign d n r := by
  unfold Forms.VectorArithmetic.UnsignedRightShift.valueFor
    Forms.VectorArithmetic.UnsignedRightShift.packed
    VectorArithShiftRightKernel.shiftRightValue
  cases g with
  | scalar =>
    unfold VectorArithWrap.Shape.packed
    refine list_foldl_congr (fun a j => ?_) 0 _
    rw [vectorLanes_insert_eq]
    congr 1
    unfold Forms.VectorArithmetic.UnsignedRightShift.laneValue
      Forms.VectorArithmetic.UnsignedRightShift.elementValue
      VectorArithShiftRightKernel.shiftRightLane
    rw [lowBits_eq, shifted_eq]
    simp only [vectorLanes_element_eq, extendedLane_eq];
      unfold VectorArithSatResult.extendedLane VectorArithCompareKernel.extendedLane;
      cases unsign <;> rfl
  | vector l =>
    cases l <;> (
      unfold VectorArithWrap.Shape.packed
      refine list_foldl_congr (fun a j => ?_) 0 _
      rw [vectorLanes_insert_eq]
      congr 1
      unfold Forms.VectorArithmetic.UnsignedRightShift.laneValue
        Forms.VectorArithmetic.UnsignedRightShift.elementValue
        VectorArithShiftRightKernel.shiftRightLane
      rw [lowBits_eq, shifted_eq]
      simp only [vectorLanes_element_eq, extendedLane_eq];
        unfold VectorArithSatResult.extendedLane VectorArithCompareKernel.extendedLane;
        cases unsign <;> rfl)

public theorem shiftRight_uvalue_eq {w : Nat}
    (g : Forms.VectorArithmetic.Shape w)
    (sh : Forms.VectorArithmetic.UnsignedRightShift.Shift)
    (d n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    Forms.VectorArithmetic.UnsignedRightShift.value g sh n r =
      VectorArithShiftRightKernel.shiftRightValue (toShape g) sh.1 false false true d n r := by
  exact shiftRight_value_eq g sh false false true d n r

end IsaWitness.Release.FormsStep.VectorArithWave3Kit

-- Geometry and shift-amount bridges for ShiftLeft / ShiftRight (2-case dispatch!)
namespace Wave3Bridges
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithWave3Kit

public theorem bit3_cases (v : BitVec 3) :
    v = 0#3 ∨ v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by
  have h : v.toNat < 8 := v.isLt
  match hv : v.toNat with
  | 0 => exact Or.inl (BitVec.eq_of_toNat_eq hv)
  | 1 => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv))
  | 2 => exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv)))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv))))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv)))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hv))))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (BitVec.eq_of_toNat_eq hv)))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (BitVec.eq_of_toNat_eq hv)))))))
  | n + 8 => omega

public theorem immhLayout_eq (immh : BitVec 4) (wide : Bool) (hnz : immh ≠ 0#4) :
    (Forms.VectorArithmetic.ShlVector.selected immh wide).map toLayout =
      VectorArithShiftLeftKernel.immhLayout immh wide := by
  cases wide <;>
    rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hnz | rfl

public theorem slVec_selected_eq (immh : BitVec 4) (q : BitVec 1) (hnz : immh ≠ 0#4) :
    (Forms.VectorArithmetic.SliVector.selected immh q).map toShape =
      (VectorArithShiftLeftKernel.immhLayout immh (q == 1#1)).map VectorArithWrap.Shape.vector := by
  rcases bit1_cases q with rfl | rfl <;>
    rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hnz | rfl

public theorem sriVec_selected_eq (immh : BitVec 4) (q : BitVec 1) (hnz : immh ≠ 0#4) :
    (Forms.VectorArithmetic.SriVector.selected immh q).map toShape =
      (VectorArithShiftLeftKernel.immhLayout immh (q == 1#1)).map VectorArithWrap.Shape.vector := by
  rcases bit1_cases q with rfl | rfl <;>
    rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hnz | rfl

public theorem shlVec_amount_eq {wide : Bool} (l : Forms.VectorPermute.Layout wide)
    (immh : BitVec 4) (immb : BitVec 3) (hnz : immh ≠ 0#4)
    (hl : Forms.VectorArithmetic.ShlVector.selected immh wide = some l) :
    Forms.VectorArithmetic.ShlVector.amount l immh immb =
      VectorArithShiftLeftKernel.leftAmount immh immb := by
  cases wide <;>
    rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (try exact absurd rfl hnz)
  all_goals (simp [Forms.VectorArithmetic.ShlVector.selected] at hl)
  all_goals subst hl
  all_goals unfold Forms.VectorArithmetic.ShlVector.amount VectorArithShiftLeftKernel.leftAmount
  all_goals congr 1
  all_goals decide +kernel

public theorem sr_amount_eq (immh : BitVec 4) (immb : BitVec 3) :
    (Forms.VectorArithmetic.ImmediateRightShiftForms.amount immh immb).1 =
      VectorArithShiftRightKernel.shiftAmount immh immb := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold Forms.VectorArithmetic.ImmediateRightShiftForms.amount
      Forms.VectorArithmetic.ImmediateRightShiftForms.laneWidth
      VectorArithShiftRightKernel.shiftAmount VectorArithShiftRightKernel.laneWidth; rfl)

public theorem sr_uamount_eq (immh : BitVec 4) (immb : BitVec 3) :
    (Forms.VectorArithmetic.UnsignedRightShiftForms.amount immh immb).1 =
      VectorArithShiftRightKernel.shiftAmount immh immb := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold Forms.VectorArithmetic.UnsignedRightShiftForms.amount
      Forms.VectorArithmetic.UnsignedRightShiftForms.laneWidth
      VectorArithShiftRightKernel.shiftAmount VectorArithShiftRightKernel.laneWidth; rfl)

public theorem sr_scalarShape_eq (immh : BitVec 4) :
    (Forms.VectorArithmetic.SshrScalar.selected immh).map toShape =
      VectorArithShiftRightKernel.scalarShape immh := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem sr_vectorShape_eq (immh : BitVec 4) (q : BitVec 1) (hnz : immh ≠ 0#4) :
    (Forms.VectorArithmetic.SshrVector.selected immh q).map toShape =
      VectorArithShiftRightKernel.vectorShape immh q := by
  rcases bit1_cases q with rfl | rfl <;>
    rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hnz | rfl

public theorem immh_getLsbD3_eq_not_lt (immh : BitVec 4) :
    immh.getLsbD 3 = !decide (immh.toNat < 8) := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

public theorem leftAmount_eq (immh : BitVec 4) (immb : BitVec 3) (hnz : immh ≠ 0#4) :
    Forms.VectorArithmetic.leftAmount immh immb =
      VectorArithShiftLeftKernel.leftAmount immh immb := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (try exact absurd rfl hnz)
  all_goals unfold Forms.VectorArithmetic.leftAmount VectorArithShiftLeftKernel.leftAmount
  all_goals congr 1
  all_goals decide +kernel

public theorem shiftInsert_amount_eq (immh : BitVec 4) (immb : BitVec 3) (hnz : immh ≠ 0#4) :
    (Forms.VectorArithmetic.ShiftInsertForms.amount immh immb).1 =
      VectorArithShiftLeftKernel.rightAmount immh immb := by
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (try exact absurd rfl hnz)
  all_goals dsimp only [Forms.VectorArithmetic.ShiftInsertForms.amount,
      Forms.VectorArithmetic.ShiftInsertForms.laneWidth,
      VectorArithShiftLeftKernel.rightAmount]
  all_goals congr 1
  all_goals decide +kernel

end Wave3Bridges

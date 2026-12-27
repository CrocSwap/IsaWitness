/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FaultVectorKit

open IsaWitness.Release.Export.Faults (CheckedFaults)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false

def formsVectorShiftCompare : List Form :=
  [VectorArithmetic.CmeqZeroScalar.form, VectorArithmetic.CmgtZeroScalar.form,
      VectorArithmetic.CmgtZero.form, VectorArithmetic.CmleZeroScalar.form,
      VectorArithmetic.CmleZero.form, VectorArithmetic.CmeqRegScalar.form,
      VectorArithmetic.CmtstScalar.form, VectorArithmetic.Cmtst.form,
      VectorArithmetic.CmgeRegScalar.form, VectorArithmetic.CmgeReg.form,
      VectorArithmetic.CmgtRegScalar.form, VectorArithmetic.CmgtReg.form,
      VectorArithmetic.CmhiScalar.form, VectorArithmetic.CmhsScalar.form,
      VectorArithmetic.CmltZeroScalar.form, VectorArithmetic.ShlScalar.form,
      VectorArithmetic.SliScalar.form, VectorArithmetic.SliVector.form,
      VectorArithmetic.SriScalar.form, VectorArithmetic.SriVector.form,
      VectorArithmetic.SrshrScalar.form, VectorArithmetic.SrshrVector.form,
      VectorArithmetic.SrsraScalar.form, VectorArithmetic.SrsraVector.form,
      VectorArithmetic.SshrScalar.form, VectorArithmetic.SshrVector.form,
      VectorArithmetic.SsraScalar.form, VectorArithmetic.SsraVector.form,
      VectorArithmetic.UrshrScalar.form, VectorArithmetic.UrshrVector.form,
      VectorArithmetic.UrsraScalar.form, VectorArithmetic.UrsraVector.form,
      VectorArithmetic.UshrScalar.form, VectorArithmetic.UshrVector.form,
      VectorArithmetic.UsraScalar.form, VectorArithmetic.UsraVector.form]

theorem checkedVectorShiftCompare : CheckedFaults formsVectorShiftCompare := by
  refine
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmeqZeroScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmgtZeroScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmgtZero.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmleZeroScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmleZero.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmeqRegScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmtstScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Cmtst.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmgeRegScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmgeReg.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmgtRegScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmgtReg.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmhiScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmhsScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.CmltZeroScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.ShlScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SliScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SliVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SriScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SriVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SrshrScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SrshrVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SrsraScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SrsraVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SshrScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SshrVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SsraScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SsraVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UrshrScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UrshrVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UrsraScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UrsraVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UshrScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UshrVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UsraScalar.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UsraVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    first | apply IsaWitness.Release.Export.Faults.FaultOrder.cases | apply IsaWitness.Release.Export.Faults.FaultOrder.fieldCases
    intro x
    first
    | apply IsaWitness.Release.Export.Faults.FaultOrder.pairSpec
    | apply IsaWitness.Release.Export.Faults.FaultOrder.vector
    | exact IsaWitness.Release.Export.Faults.FaultOrder.guarded (IsaWitness.Release.Export.Faults.FaultOrder.vector _ _ _) IsaWitness.Release.Export.Faults.FaultOrder.fail

end IsaWitness.Release.Export.Faults

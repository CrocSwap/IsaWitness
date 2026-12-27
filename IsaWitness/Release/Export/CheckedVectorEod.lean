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

def formsVectorEod : List Form :=
  [VectorArithmetic.Smmla.form, VectorArithmetic.Ummla.form, VectorArithmetic.Usmmla.form,
      VectorArithmetic.Rshrn.form, VectorArithmetic.SudotElement.form,
      VectorArithmetic.UsdotElement.form, VectorArithmetic.UsdotVector.form]

theorem checkedVectorEod : CheckedFaults formsVectorEod := by
  refine
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Smmla.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Ummla.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Usmmla.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.Rshrn.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.SudotElement.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UsdotElement.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.of_data VectorArithmetic.UsdotVector.data rfl ?_ <|
    IsaWitness.Release.Export.Faults.CheckedFaults.nil
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.eodCases
        intro b x
        apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
        · apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps
          apply IsaWitness.Release.Export.Faults.FaultOrder.eodW
          apply IsaWitness.Release.Export.Faults.FaultOrder.pairSpec
        · exact IsaWitness.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.eodCases
        intro b x
        apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
        · apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps
          apply IsaWitness.Release.Export.Faults.FaultOrder.eodW
          apply IsaWitness.Release.Export.Faults.FaultOrder.pairSpec
        · exact IsaWitness.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.eodCases
        intro b x
        apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
        · apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bumps
          apply IsaWitness.Release.Export.Faults.FaultOrder.eodW
          apply IsaWitness.Release.Export.Faults.FaultOrder.pairSpec
        · exact IsaWitness.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.eodCases
        intro b x
        apply IsaWitness.Release.Export.Faults.FaultOrder.guarded
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
        · apply IsaWitness.Release.Export.Faults.FaultOrder.eodW
          apply IsaWitness.Release.Export.Faults.FaultOrder.pairSpec⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
        · apply IsaWitness.Release.Export.Faults.FaultOrder.pairSpec
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
        · apply IsaWitness.Release.Export.Faults.FaultOrder.pairSpec
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail⟩
  · exact ⟨by decide +kernel, by
        apply IsaWitness.Release.Export.Faults.FaultOrder.cases
        intro x
        apply IsaWitness.Release.Export.Faults.FaultOrder.closed.test
        · apply IsaWitness.Release.Export.Faults.FaultOrder.pairSpec
        · exact IsaWitness.Release.Export.Faults.FaultOrder.fail⟩

end IsaWitness.Release.Export.Faults

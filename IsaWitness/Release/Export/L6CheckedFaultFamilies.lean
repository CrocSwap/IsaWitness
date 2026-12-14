/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6CheckedVectorArith
public import IsaWitness.Release.Export.L6CheckedVectorEod
public import IsaWitness.Release.Export.L6CheckedVectorIndexed
public import IsaWitness.Release.Export.L6CheckedVectorLogic
public import IsaWitness.Release.Export.L6CheckedVectorLoops
public import IsaWitness.Release.Export.L6CheckedVectorPairs
public import IsaWitness.Release.Export.L6CheckedVectorShiftCompare
public import IsaWitness.Release.Export.L6CryptoFaultOrder
public import IsaWitness.Release.Export.L6TransferFaultOrder

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.L6Faults
set_option autoImplicit false

def formsFaultFamilies : List Form :=
  formsVectorArith ++ formsVectorEod ++ formsVectorIndexed ++ formsVectorLogic ++ formsVectorLoops
      ++ formsVectorPairs ++ formsVectorShiftCompare ++ formsCryptoFaults ++ formsTransferFaults

theorem checkedFaultFamilies : CheckedFaults formsFaultFamilies :=
  ((((((((checkedVectorArith.append checkedVectorEod).append checkedVectorIndexed).append
      checkedVectorLogic).append checkedVectorLoops).append checkedVectorPairs).append
      checkedVectorShiftCompare).append checkedCryptoFaults).append checkedTransferFaults)

theorem formsFaultFamilies_length : formsFaultFamilies.length = 205 := by rfl

end IsaWitness.Release.Export.L6Faults

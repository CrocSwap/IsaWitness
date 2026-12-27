/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CheckedVectorArith
public import IsaWitness.Release.Export.CheckedVectorEod
public import IsaWitness.Release.Export.CheckedVectorIndexed
public import IsaWitness.Release.Export.CheckedVectorLogic
public import IsaWitness.Release.Export.CheckedVectorLoops
public import IsaWitness.Release.Export.CheckedVectorPairs
public import IsaWitness.Release.Export.CheckedVectorShiftCompare
public import IsaWitness.Release.Export.CryptoFaultOrder
public import IsaWitness.Release.Export.TransferFaultOrder

open IsaWitness.Release.Export.Faults (CheckedFaults)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false

def formsFaultFamilies : List Form :=
  formsVectorArith ++ formsVectorEod ++ formsVectorIndexed ++ formsVectorLogic ++ formsVectorLoops
      ++ formsVectorPairs ++ formsVectorShiftCompare ++ formsCryptoFaults ++ formsTransferFaults

theorem checkedFaultFamilies : CheckedFaults formsFaultFamilies :=
  ((((((((checkedVectorArith.append checkedVectorEod).append checkedVectorIndexed).append
      checkedVectorLogic).append checkedVectorLoops).append checkedVectorPairs).append
      checkedVectorShiftCompare).append checkedCryptoFaults).append checkedTransferFaults)

end IsaWitness.Release.Export.Faults

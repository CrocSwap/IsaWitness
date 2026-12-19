/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormQuiet
public import IsaWitness.Release.FormsStepAll
public import IsaWitness.Release.MissingSysStep
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.ModelIface.Core.Export.MemCallAcc

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false

theorem formsOpen : IsaWitness.Forms.Open @CensusEncQV2 quiet where
  step := IsaWitness.Release.FormsStepAll.formsStep_all
  callArgs_ok := by
    haveI := IsaWitness.ModelIface.Core.Export.memCallAccFacts
    exact IsaWitness.Forms.Export.CallArgs.callArgs_ok
  viewQuiet_ok := IsaWitness.Forms.Export.ViewQuiet.viewQuiet_ok

end IsaWitness.Release.Export.FormInventory

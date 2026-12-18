/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebUserFrameV1
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
set_option linter.unusedSectionVars false
set_option autoImplicit false


/-- The low halves of all Z registers and the extra user state for the v2 ABI. -/
def Saved (s t : State) : Prop :=
  (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    ExtraKept s.regs t.regs


end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj

/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleProof
set_option autoImplicit false

theorem userStep :
    ∀ [IsaWitness.ModelIface.Step.StepFacts], IsaWitness.Std.UserView.UserStep :=
  @_root_.IsaWitness.Std.UserView.userStep

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleProof

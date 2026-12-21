/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleFrameBase
set_option autoImplicit false

theorem cycleDraws_state :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State}
      {req : ArmFull.InterruptReq},
      Eq.{1} (IsaWitness.Std.UserView.StepInt.cycleDraws s) (EStateM.Result.ok.{0} req t) →
        Eq.{1} t s :=
  @_root_.IsaWitness.Std.UserView.cycleDraws_state

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleFrameBase

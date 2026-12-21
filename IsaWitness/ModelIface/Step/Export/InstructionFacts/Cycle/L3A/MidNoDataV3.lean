/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.MidNoDataV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.L3A.MidNoDataV3
set_option autoImplicit false

theorem mid_events :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (enc : ArmFull.__InstrEnc) (w : BitVec (32 : Nat)),
      IsaWitness.Std.Kit.Core.SuccessFrame.Preserves (fun (s : IsaWitness.Std.State) => s.events)
        (IsaWitness.Std.UserView.StepInt.userMid enc w) :=
  @_root_.IsaWitness.ModelIface.Step.Cycle.L3A.mid_events

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.L3A.MidNoDataV3

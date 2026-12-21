/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Agreement.CycleReads
set_option autoImplicit false

theorem stepReady_same_regs :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State},
      Eq.{1} t.regs s.regs →
        IsaWitness.Std.UserView.StepReady s → IsaWitness.Std.UserView.StepReady t :=
  @_root_.IsaWitness.Std.UserView.CycleReads.stepReady_same_regs

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Agreement.CycleReads

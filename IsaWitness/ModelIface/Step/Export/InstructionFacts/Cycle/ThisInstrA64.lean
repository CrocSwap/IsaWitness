/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Step.Cycle.ThisInstrA64Defs
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.ThisInstrA64

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.ThisInstrA64
set_option autoImplicit false

theorem thisInstrA64_iff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {r : ArmFull.Regs},
      Iff (IsaWitness.Std.UserView.StepInt.ThisInstrA64 r)
        (Eq.{1} r.__ThisInstrEnc ArmFull.__InstrEnc.__A64) :=
  @_root_.IsaWitness.Std.UserView.StepInt.thisInstrA64_iff

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.ThisInstrA64

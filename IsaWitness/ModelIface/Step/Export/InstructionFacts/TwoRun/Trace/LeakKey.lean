/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.LeakKey

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.LeakKey
set_option autoImplicit false

theorem userContentOf_self :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (r : ArmFull.Regs),
      Eq.{1} (IsaWitness.Std.Leak.userContentOf r r) r :=
  @_root_.IsaWitness.Std.Leak.userContentOf_self

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.LeakKey

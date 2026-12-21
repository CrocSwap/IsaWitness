/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddress

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddress
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem answers_write :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {α τ : Type}
      {R : Sail.ConcurrencyInterfaceV1.RegisterRef ArmFull.Regs τ} {p : ArmFull.SailM α} {a : α},
      @IsaWitness.Std.Kit.Closure.WKeep.WKeep τ R α p →
        ∀ (s : IsaWitness.Std.State) (v : τ),
          @IsaWitness.Std.Debug.Answers α p s a →
            @IsaWitness.Std.Debug.Answers α p (@IsaWitness.Std.Kit.Closure.WKeep.W τ R v s) a :=
  @_root_.IsaWitness.Std.UserView.CycleAddress.answers_write

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddress

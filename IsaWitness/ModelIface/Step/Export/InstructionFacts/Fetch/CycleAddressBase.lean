/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddressBase

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddressBase
set_option autoImplicit false

theorem runVal_write :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {α τ : Type}
      {r : Sail.ConcurrencyInterfaceV1.RegisterRef ArmFull.Regs τ} {f : ArmFull.SailM α},
      IsaWitness.Std.Kit.Closure.WKeep.WKeep r f →
        ∀ (v : τ) (s : IsaWitness.Std.State),
          Eq.{1} (IsaWitness.Std.Translate.runVal f (IsaWitness.Std.Kit.Closure.WKeep.W r v s))
            (IsaWitness.Std.Translate.runVal f s) :=
  @_root_.IsaWitness.Std.UserView.CycleAddress.runVal_write

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.CycleAddressBase

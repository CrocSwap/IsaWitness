/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Cycle.ThisInstrA64Defs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEncoding

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEncoding
set_option autoImplicit false

theorem userMid_a64_of_ok :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (word : BitVec (32 : Nat))
      {s t : IsaWitness.Std.State},
      Eq.{1} (IsaWitness.Std.UserView.StepInt.userMid ArmFull.__InstrEnc.__A64 word s)
          (EStateM.Result.ok.{0} Unit.unit t) →
        IsaWitness.Std.UserView.StepInt.ThisInstrA64 t.regs :=
  @_root_.IsaWitness.Std.UserView.userMid_a64_of_ok

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEncoding

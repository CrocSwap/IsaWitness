/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.SpecializationV1
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleSErrorDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleSError
set_option autoImplicit false

theorem avoidsSErrorCatchAt :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {α : Type}
      {action : ArmFull.SailM α} {handler : ArmFull.exception → ArmFull.SailM α}
      {s : IsaWitness.Std.State},
      (∀ (ex : ArmFull.exception)
          (t :
            Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource),
          Eq.{1} (action s) (EStateM.Result.error.{0} (Sail.Error.User ex) t) →
            IsaWitness.Std.UserView.AvoidsSErrorAt (handler ex) t) →
        IsaWitness.Std.UserView.AvoidsSErrorAt (ArmFull.sailTryCatch action handler) s :=
  @_root_.IsaWitness.Std.UserView.avoidsSErrorCatchAt

theorem avoidsSErrorPureAt :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {α : Type} (value : α)
      (s : IsaWitness.Std.State), IsaWitness.Std.UserView.AvoidsSErrorAt (Pure.pure.{0, 0} value) s :=
  @_root_.IsaWitness.Std.UserView.avoidsSErrorPureAt

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleSError

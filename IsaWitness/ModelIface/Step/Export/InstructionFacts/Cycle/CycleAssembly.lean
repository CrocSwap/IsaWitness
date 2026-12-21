/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0016
public import ArmFull.Fn.M0181
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleEpilogueDefs
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleAssembly
set_option autoImplicit false

theorem exec_to_end [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {s : IsaWitness.Std.State}
    (entry : IsaWitness.Std.UserView.CycleExecReady s) :
    IsaWitness.Std.UserView.StepInt.CycleEpilogueReady s :=
  IsaWitness.Std.UserView.exec_to_end entry

theorem entry_epilogue_of_exec :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {s t : IsaWitness.Std.State}
      {el : BitVec (2 : Nat)} {rec : ArmFull.ExceptionRecord} {ret : BitVec (64 : Nat)}
      {off : Int},
      IsaWitness.Std.UserView.CycleExecReady s →
        IsaWitness.Std.Exception.Iesb.Receipt IsaWitness.Std.Exception.Iesb.entrySub el rec ret off
            s t →
          Or (Eq.{1} el ArmFull.Functions.EL1) (Eq.{1} el ArmFull.Functions.EL2) →
            (Eq.{1} el ArmFull.Functions.EL2 →
                Exists.{1}
                  fun
                    (u :
                      Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
                  Eq.{1} (ArmFull.Functions.EL2Enabled Unit.unit s)
                    (EStateM.Result.ok.{0} Bool.true u)) →
              IsaWitness.Std.UserView.StepInt.CycleEpilogueReady t :=
  @_root_.IsaWitness.Std.UserView.entry_epilogue_of_exec

theorem entry_epilogue_of_exec_at :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {s t : IsaWitness.Std.State}
      {el : BitVec (2 : Nat)} {rec : ArmFull.ExceptionRecord} {ret : BitVec (64 : Nat)}
      {off : Int},
      IsaWitness.Std.UserView.CycleExecReady s →
        IsaWitness.Std.Exception.Iesb.Receipt IsaWitness.Std.Exception.Iesb.entrySub el rec ret off
            s t →
          Or (Eq.{1} el ArmFull.Functions.EL1)
              (Or (Eq.{1} el ArmFull.Functions.EL2) (Eq.{1} el ArmFull.Functions.EL3)) →
            (Eq.{1} el ArmFull.Functions.EL2 →
                Exists.{1}
                  fun
                    (u :
                      Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
                  Eq.{1} (ArmFull.Functions.EL2Enabled Unit.unit s)
                    (EStateM.Result.ok.{0} Bool.true u)) →
              IsaWitness.Std.UserView.StepInt.CycleEpilogueReady t :=
  @_root_.IsaWitness.Std.UserView.entry_epilogue_of_exec_at

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleAssembly

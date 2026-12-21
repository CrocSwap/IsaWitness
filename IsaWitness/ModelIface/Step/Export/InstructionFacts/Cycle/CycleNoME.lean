/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.SpecializationV1
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleNoMEDefs
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleNoME
set_option autoImplicit false

theorem cycleDraws_ok :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.Off s →
        Exists.{1} fun (v : ArmFull.InterruptReq) =>
          Exists.{1}
            fun
              (t :
                Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
            Eq.{1} (IsaWitness.Std.UserView.StepInt.cycleDraws s) (EStateM.Result.ok.{0} v t) :=
  @_root_.IsaWitness.Std.UserView.cycleDraws_ok

theorem noME_iff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {α : Type} {x : ArmFull.SailM α}
      {t : IsaWitness.Std.State},
      Iff (IsaWitness.Std.UserView.NoME x t)
        (∀ (e : Sail.Error ArmFull.exception)
          (u :
            Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource),
          Eq.{1} (x t) (EStateM.Result.error.{0} e u) →
            Exists.{1} fun (v : ArmFull.exception) => Eq.{1} e (Sail.Error.User v)) :=
  @_root_.IsaWitness.Std.UserView.noME_iff

theorem noME_tryCatch :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {α : Type} {x : ArmFull.SailM α}
      {h : ArmFull.exception → ArmFull.SailM α} {s : IsaWitness.Std.State},
      IsaWitness.Std.UserView.NoME x s →
        (∀ (u : ArmFull.exception)
            (t :
              Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource),
            Eq.{1} (x s) (EStateM.Result.error.{0} (Sail.Error.User u) t) →
              IsaWitness.Std.UserView.NoME (h u) t) →
          IsaWitness.Std.UserView.NoME (ArmFull.sailTryCatch x h) s :=
  @_root_.IsaWitness.Std.UserView.noME_tryCatch

theorem topHandler_noME :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (u : ArmFull.exception) (t : IsaWitness.Std.State),
      (∀ (b : Bool), Ne.{1} u (ArmFull.exception.Error_SError b)) →
        IsaWitness.Std.UserView.NoME (IsaWitness.Std.UserView.StepInt.topHandler u) t :=
  @_root_.IsaWitness.Std.UserView.topHandler_noME

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleNoME

/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBind

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TraceBind
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem bind_ok_elim :
    ∀ {α β : Type} {x : ArmFull.SailM α} {k : α → ArmFull.SailM β} {s t : IsaWitness.Std.State}
      {b : β},
      @Eq.{1}
          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            β)
          (@Bind.bind.{0, 0} ArmFull.SailM
            (@Monad.toBind.{0, 0} ArmFull.SailM
              (@EStateM.instMonad.{0} (Sail.Error ArmFull.exception)
                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)))
            α β x k s)
          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            β b t) →
        @Exists.{1} α fun (a : α) =>
          @Exists.{1}
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            fun
              (u :
                @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull) =>
            And
              (@Eq.{1}
                (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  α)
                (x s)
                (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  α a u))
              (@Eq.{1}
                (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  β)
                (k a u)
                (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  β b t)) :=
  @_root_.IsaWitness.Std.Leak.bind_ok_elim

theorem pure_ok_elim :
    ∀ {α : Type} {a v : α} {s t : IsaWitness.Std.State},
      @Eq.{1}
          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            α)
          (@Pure.pure.{0, 0} ArmFull.SailM
            (@Applicative.toPure.{0, 0} ArmFull.SailM
              (@Monad.toApplicative.{0, 0} ArmFull.SailM
                (@EStateM.instMonad.{0} (Sail.Error ArmFull.exception)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull))))
            α a s)
          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            α v t) →
        And (@Eq.{1} α v a) (@Eq.{1} IsaWitness.Std.State t s) :=
  @_root_.IsaWitness.Std.Leak.pure_ok_elim

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TraceBind

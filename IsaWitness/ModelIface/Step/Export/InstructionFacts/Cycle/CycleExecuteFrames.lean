/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0225
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleExecuteFrames.Bookkeeping
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleExecuteFrames
set_option autoImplicit false

theorem cycleConfig_eq :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (r : ArmFull.Regs),
      Eq.{1} (IsaWitness.Std.UserView.CycleExecuteFrames.cycleConfig r)
        (Prod.mk.{0, 0} r.FeatureImpl (ArmFull.Register.SCR_EL3.get r)) :=
  @_root_.IsaWitness.Std.UserView.CycleExecuteFrames.cycleConfig_eq

theorem pmu_ready :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      IsaWitness.Std.UserView.StepReady s →
        ∀ (ev : BitVec (16 : Nat)),
          Exists.{1}
            fun
              (t :
                Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
            And (Eq.{1} (ArmFull.Functions.PMUEvent ev s) (EStateM.Result.ok.{0} Unit.unit t))
              (IsaWitness.Std.UserView.StepReady t) :=
  @_root_.IsaWitness.Std.UserView.CycleExecuteFrames.pmu_ready

theorem pmu_ready_config :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      IsaWitness.Std.UserView.StepReady s →
        ∀ (ev : BitVec (16 : Nat)),
          Exists.{1}
            fun
              (t :
                Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
            And (Eq.{1} (ArmFull.Functions.PMUEvent ev s) (EStateM.Result.ok.{0} Unit.unit t))
              (And (IsaWitness.Std.UserView.StepReady t)
                (Eq.{1} (IsaWitness.Std.UserView.CycleExecuteFrames.cycleConfig t.regs)
                  (IsaWitness.Std.UserView.CycleExecuteFrames.cycleConfig s.regs))) :=
  @_root_.IsaWitness.Std.UserView.CycleExecuteFrames.pmu_ready_config

theorem stepReady_of_quiet :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State},
      IsaWitness.Std.UserView.StepReady s →
        Eq.{1} t.mem s.mem →
          Eq.{1} t.tags s.tags →
            Eq.{1} t.events s.events →
              Eq.{1} (IsaWitness.Std.Footprint.restore IsaWitness.Std.CycleAmbient s.regs t.regs)
                  s.regs →
                Eq.{1} (IsaWitness.Std.UserView.CycleExecuteFrames.readinessDebug t)
                    (IsaWitness.Std.UserView.CycleExecuteFrames.readinessDebug s) →
                  IsaWitness.Std.UserView.StepReady t :=
  @_root_.IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleExecuteFrames

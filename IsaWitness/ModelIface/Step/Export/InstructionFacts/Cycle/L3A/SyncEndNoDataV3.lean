/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0016
public import ArmFull.Fn.M0225
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleEpilogueDefs
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.NoDataV3.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.SyncEndNoDataV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.L3A.SyncEndNoDataV3
set_option autoImplicit false

theorem retire_noDataV3 :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s m t : IsaWitness.Std.State},
      IsaWitness.Std.UserView.StepReady s →
        Eq.{1} (ArmFull.Functions.PMUEvent ArmFull.Functions.PMU_EVENT_INST_RETIRED s)
            (EStateM.Result.ok.{0} Unit.unit m) →
          Eq.{1} (IsaWitness.Std.UserView.StepInt.userEnd m) (EStateM.Result.ok.{0} Unit.unit t) →
            And (IsaWitness.ModelIface.Step.Leak.L3A.EventsPrefix s t)
              (And (IsaWitness.ModelIface.Step.Leak.L3A.NoSveData s t)
                (Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
                  List.nil.{0})) :=
  @_root_.IsaWitness.ModelIface.Step.Cycle.L3A.retire_noDataV3

theorem syncEnd_noDataV3 :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State},
      IsaWitness.Std.Cycle.SyncEnd s t →
        IsaWitness.Std.UserView.StepInt.CycleEpilogueReady s →
          And (IsaWitness.ModelIface.Step.Leak.L3A.EventsPrefix s t)
            (And (IsaWitness.ModelIface.Step.Leak.L3A.NoSveData s t)
              (Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
                List.nil.{0})) :=
  @_root_.IsaWitness.ModelIface.Step.Cycle.L3A.syncEnd_noDataV3

theorem userEnd_events :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State},
      Eq.{1} (ArmFull.Register.SPESampleInFlight.get s.regs) Bool.false →
        Eq.{1} (IsaWitness.Std.UserView.StepInt.userEnd s) (EStateM.Result.ok.{0} Unit.unit t) →
          Eq.{1} t.events s.events :=
  @_root_.IsaWitness.ModelIface.Step.Cycle.L3A.userEnd_events

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.L3A.SyncEndNoDataV3

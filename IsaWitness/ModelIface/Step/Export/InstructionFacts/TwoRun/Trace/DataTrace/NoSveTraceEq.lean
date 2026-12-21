/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CycleExplicitV2.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.SveDataEvent
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.NoSveTraceEq
set_option autoImplicit false

theorem dataVATraceV3_length :
    ∀ (es : List.{0} Sail.ConcurrencyInterfaceV1.Event),
      Eq.{1} (List.length.{0} (IsaWitness.Std.Leak.dataVATraceV3 es))
        (HAdd.hAdd.{0, 0, 0} (List.length.{0} (IsaWitness.Std.Leak.dataVATraceV2 es))
          (List.length.{0} (List.filter.{0} IsaWitness.Std.Leak.sveDataEvent es))) :=
  @_root_.IsaWitness.Std.Leak.dataVATraceV3_length

theorem noSveData_iff_traceEq :
    ∀ {s t : IsaWitness.Std.State},
      Iff (IsaWitness.Std.Leak.NoSveData s t)
        (Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
          (IsaWitness.Std.Leak.dataVATraceV2 (IsaWitness.Std.Leak.eventDelta s t))) :=
  @_root_.IsaWitness.Std.Leak.noSveData_iff_traceEq

theorem noSveData_of_traceEq :
    ∀ {s t : IsaWitness.Std.State},
      Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
          (IsaWitness.Std.Leak.dataVATraceV2 (IsaWitness.Std.Leak.eventDelta s t)) →
        IsaWitness.Std.Leak.NoSveData s t :=
  @_root_.IsaWitness.Std.Leak.noSveData_of_traceEq

theorem runBytesV3_eq_iff_of_traceEq :
    ∀ {s t : IsaWitness.Std.State},
      Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
          (IsaWitness.Std.Leak.dataVATraceV2 (IsaWitness.Std.Leak.eventDelta s t)) →
        And (IsaWitness.Std.Leak.NoSveData s t)
          (Eq.{1} (IsaWitness.Std.Leak.runBytesV3 s t) (IsaWitness.Std.Leak.runBytes s t)) :=
  @_root_.IsaWitness.Std.Leak.runBytesV3_eq_iff_of_traceEq

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.NoSveTraceEq

/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CycleExplicitV2.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.NonDataReadBytesV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.SveDataEvent
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CycleExplicitV3Compat
set_option autoImplicit false

theorem dataVATraceV3_append :
    ∀ (l1 l2 : List.{0} Sail.ConcurrencyInterfaceV1.Event),
      Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (HAppend.hAppend.{0, 0, 0} l1 l2))
        (HAppend.hAppend.{0, 0, 0} (IsaWitness.Std.Leak.dataVATraceV3 l1)
          (IsaWitness.Std.Leak.dataVATraceV3 l2)) :=
  @_root_.IsaWitness.Std.Leak.dataVATraceV3_append

theorem projectionsV3_eq_V2 :
    ∀ {es : List.{0} Sail.ConcurrencyInterfaceV1.Event},
      (∀ (e : Sail.ConcurrencyInterfaceV1.Event),
          Membership.mem.{0, 0} es e → Eq.{1} (IsaWitness.Std.Leak.sveDataEvent e) Bool.false) →
        And (Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 es) (IsaWitness.Std.Leak.dataVATraceV2 es))
          (Eq.{1} (IsaWitness.Std.Leak.nonDataReadBytesV3 es)
            (IsaWitness.Std.Leak.nonDataReadBytesV2 es)) :=
  @_root_.IsaWitness.Std.Leak.projectionsV3_eq_V2

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CycleExplicitV3Compat

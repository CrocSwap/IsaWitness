/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0882
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CycleExplicitV2.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.WalkEventV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.WalkV3.Scope.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.WalkQuietBoth

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.WalkQuietBoth
set_option autoImplicit false

theorem quietV2_of_quietV3 :
    ∀ {es : List.{0} Sail.ConcurrencyInterfaceV1.Event},
      Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 es) List.nil.{0} →
        Eq.{1} (IsaWitness.Std.Leak.dataVATraceV2 es) List.nil.{0} :=
  @_root_.IsaWitness.Std.Leak.quietV2_of_quietV3

theorem walkEventsOfRegs :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s u m : IsaWitness.Std.State},
      IsaWitness.Std.Leak.V3Scope.TScope s →
        Eq.{1} u.regs s.regs →
          ∀ {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor} {aligned : Bool} {size : Int}
            {ad : ArmFull.AddressDescriptor},
            Eq.{1} acc.el ArmFull.Functions.EL0 →
              Eq.{1} (ArmFull.Functions.AArch64_TranslateAddress va acc aligned size u)
                  (EStateM.Result.ok.{0} ad m) →
                And (IsaWitness.Std.Leak.EventsPrefix u m)
                  (∀ (e : Sail.ConcurrencyInterfaceV1.Event),
                    Membership.mem.{0, 0} (IsaWitness.Std.Leak.eventDelta u m) e →
                      IsaWitness.Std.Leak.WalkEventV3 e) :=
  @_root_.IsaWitness.Std.Leak.walkEventsOfRegs

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.WalkQuietBoth

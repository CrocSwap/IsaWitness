/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.Fn.M0049
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.WalkEventV3
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.S3TypedWalkTraceV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.S3TypedWalkTraceV3
set_option autoImplicit false

theorem quiet :
    ∀ {es : List.{0} Sail.ConcurrencyInterfaceV1.Event},
      (∀ (e : Sail.ConcurrencyInterfaceV1.Event),
          Membership.mem.{0, 0} es e → IsaWitness.Std.Leak.WalkEventV3 e) →
        (∀ (e : Sail.ConcurrencyInterfaceV1.Event),
            Membership.mem.{0, 0} es e →
              ∀ (pa n : Nat) (va : Option.{0} Nat)
                (k : Sail.ConcurrencyInterfaceV1.Access_kind ArmFull.instArch_armFull.arch_ak)
                (tag : Bool),
                Eq.{1} e (Sail.ConcurrencyInterfaceV1.Event.memRead pa n va k tag) →
                  Ne.{1} (HShiftRight.hShiftRight.{0, 0, 0} pa (16 : Nat))
                    ArmFull.Functions.GIC_BASE.toNat) →
          Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 es) List.nil.{0} :=
  @_root_.IsaWitness.Std.Leak.Sve.quiet

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.S3TypedWalkTraceV3

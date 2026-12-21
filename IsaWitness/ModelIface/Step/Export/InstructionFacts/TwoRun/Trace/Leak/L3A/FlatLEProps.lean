/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.Flat.FlatLE.Defs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.FlatLEProps

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FlatLEProps
set_option autoImplicit false

theorem leVal_congr :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {f g : Nat → BitVec (8 : Nat)} {va n : Nat},
      (∀ (i : Nat),
          LT.lt.{0} i n → Eq.{1} (f (HAdd.hAdd.{0, 0, 0} va i)) (g (HAdd.hAdd.{0, 0, 0} va i))) →
        Eq.{1} (IsaWitness.Std.Leak.FlatLE.leVal f va n) (IsaWitness.Std.Leak.FlatLE.leVal g va n) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.leVal_congr

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FlatLEProps

/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.Flat.FlatLE.Defs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Flat.FlatLE

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.Flat.FlatLE
set_option autoImplicit false

theorem toNat_eq_leVal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {n : Nat}
      (v : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat))) (f : Nat → BitVec (8 : Nat)) (va : Nat),
      (∀ (i : Nat),
          LT.lt.{0} i n →
            Eq.{1} (BitVec.extractLsb' (HMul.hMul.{0, 0, 0} (8 : Nat) i) (8 : Nat) v)
              (f (HAdd.hAdd.{0, 0, 0} va i))) →
        Eq.{1} v.toNat (IsaWitness.Std.Leak.FlatLE.leVal f va n) :=
  @_root_.IsaWitness.Std.Leak.FlatLE.toNat_eq_leVal

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.Flat.FlatLE

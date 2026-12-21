/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Fn.M0152
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairQuantity

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.PairQuantity
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem pairAlign :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat},
      Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
          (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) →
        @Eq.{1} Bool
          (@ArmFull.Functions.IsAligned__1
            (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
            (@Nat.cast.{0} Int instNatCastInt
              (Sail.Int.toNatChecked
                ((@Nat.cast.{0} Int instNatCastInt n).ediv
                  (@OfNat.ofNat.{0} Int (nat_lit 2) (@instOfNat (nat_lit 2)))))))
          (IsaWitness.Std.Mem.Store.isAligned va
            (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) n
              (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) :=
  @_root_.IsaWitness.Std.Translate.Proof.pairAlign

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.PairQuantity

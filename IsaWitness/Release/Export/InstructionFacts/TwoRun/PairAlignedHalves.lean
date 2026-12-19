/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.PipePair

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.PairAlignedHalves
open IsaWitness.Release.TwoRun IsaWitness.Std IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun.PairAlignedHalves (pairAligned_of_aligned)

theorem aligned : ∃ (s : State) (va : BitVec 64) (tag : Bool), isAligned va 8 = true ∧
    (inQuantity16 va 16 → AlignedInScopeAtP va 16 tag s) ∧
    (¬ inQuantity16 va 16 → AlignedInScopeAtP va 8 tag s ∧
      AlignedInScopeAtP (Sail.BitVec.addInt va ((16 / 2 : Nat) : Int)) 8 tag s) :=
  ⟨piped, 0, true, alignedInputs⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.PairAlignedHalves

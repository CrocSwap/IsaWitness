/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.AtomicStoreByte
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
namespace IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic
open IsaWitness.ModelIface
set_option autoImplicit false

theorem byteStore :
    ∃ _ : ModelFacts.ForArch,
      Arch.ArchFacts.Memory.Internal.StorePair.Facts ∧
      ∃ (n : Nat) (_ : Std.ExtHashMap Nat (BitVec 8)) (_ : Nat) (_ : BitVec (8 * n)) (i : Nat),
        i < n := by
  exact ⟨inferInstance, inferInstance, 1, ∅, 0, 1#8, 0, Nat.zero_lt_one⟩

export _root_.IsaWitness.Release.Instruction.Atomic (storeBytes_get_inside)
end IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic

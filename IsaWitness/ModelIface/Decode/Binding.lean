/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.Interface.Binding.Defs
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.ModelIface.Decode
open IsaWitness.Std


-- CORE: equality of a bit slice forces equality at each bit within its bounds.
theorem rejectSlice (word : BitVec 32) {lo hi bit : Nat}
    (tag : BitVec (hi - lo + 1)) (low : lo ≤ bit) (high : bit ≤ hi)
    (mismatch : word.getLsbD bit ≠ tag.getLsbD (bit - lo)) :
    (word.extractLsb hi lo == tag) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepts
  have same := congrArg (fun x : BitVec (hi - lo + 1) => x.getLsbD (bit -
      lo)) (beq_iff_eq.mp accepts)
  have covered : bit - lo ≤ hi - lo := Nat.sub_le_sub_right high _
  apply mismatch
  simpa [BitVec.getLsbD_extractLsb, covered, Nat.add_sub_of_le low] using same

-- CORE: a differing bit refutes equality of packed instruction words.
theorem rejectWord (word tag : BitVec 32) (index : Nat)
    (mismatch : word.getLsbD index ≠ tag.getLsbD index) : (word == tag) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepts
  exact mismatch (congrArg (fun x : BitVec 32 => x.getLsbD index) (beq_iff_eq.mp accepts))

-- CORE: a singleton bit list preserves the selected bit.
theorem singletonAccess (word : BitVec w) (index : Nat) (inside : index < w) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access word index]) =
      BitVec.ofBool (word.getLsbD index) := by
  rw [Sail.BitVec.access, getElem!_pos word index inside, ← BitVec.getLsbD_eq_getElem inside]
  cases word.getLsbD index <;> rfl

end IsaWitness.ModelIface.Decode

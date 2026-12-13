/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.Binding

@[expose] public section

namespace IsaWitness.ModelIface.Decode
open IsaWitness.Std

-- CORE: a mask determines every slice whose mask bits are all set.
theorem sliceOfMask {word mask value : BitVec 32} {lo len : Nat}
    (matched : word &&& mask = value)
    (fixed : mask.extractLsb' lo len = BitVec.allOnes len) :
    word.extractLsb' lo len = value.extractLsb' lo len := by
  have same := congrArg (fun w => BitVec.extractLsb' lo len w) matched
  simpa only [BitVec.extractLsb'_and, fixed, BitVec.and_allOnes] using same

-- CORE: a masked equality fixes each individual bit selected by that mask.
theorem bitOfMask {word mask value : BitVec 32} {bit : Nat}
    (matched : word &&& mask = value) (fixed : mask.getLsbD bit = true) :
    word.getLsbD bit = value.getLsbD bit := by
  have same := congrArg (fun w => BitVec.getLsbD w bit) matched
  simpa only [BitVec.getLsbD_and, fixed, Bool.and_true] using same

-- CORE: one fixed but differing bit excludes the entire earlier decode branch.
theorem rejectMaskedSlice {word mask value : BitVec 32} {lo hi bit : Nat}
    (tag : BitVec (hi - lo + 1)) (low : lo ≤ bit) (high : bit ≤ hi)
    (matched : word &&& mask = value) (fixed : mask.getLsbD bit = true)
    (mismatch : value.getLsbD bit ≠ tag.getLsbD (bit - lo)) :
    (word.extractLsb' lo (hi - lo + 1) == tag) = false := by
  exact rejectSlice word tag low high (by rw [bitOfMask matched fixed]; exact mismatch)

end IsaWitness.ModelIface.Decode

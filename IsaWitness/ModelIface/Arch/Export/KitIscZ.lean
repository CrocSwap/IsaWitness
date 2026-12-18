/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model

/-!
# `ModelIface.Arch.Export.KitIscZ`: the model's Z bit `IsZeroBit` at 64 bits (D2496 Ph1)

For the `tst` (`ANDS` immediate) word of `Release.Function.IsCanonical`, whose flags are
`Forms.LogicalImm.flags` over the result (C9: a Release module cannot unfold `IsZeroBit`):

* `isZeroBit64`: `IsZeroBit r` is `r == 0` at 64 bits.
-/

@[expose] public section
namespace IsaWitness.ModelIface.KitIscZ
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- **The model's Z bit at 64 bits** is `r == 0`. -/
theorem isZeroBit64 (r : BitVec 64) : ArmFull.Functions.IsZeroBit r = BitVec.ofBool (r == 0) := by
  have h0 : BitVec.castWidth (BitVec.zero (BitVec.length r)) = (0 : BitVec 64) := rfl
  simp only [ArmFull.Functions.IsZeroBit, ArmFull.Functions.IsZero, h0]
  by_cases h : r = 0
  · subst h; rfl
  · rw [beq_false_of_ne h]; rfl

end IsaWitness.ModelIface.KitIscZ

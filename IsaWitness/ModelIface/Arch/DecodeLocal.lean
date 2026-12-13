/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Arch private (D614): the one Decode theorem Arch cites, re-derived locally from v10
`IsaWitness/Std/Base/Decode/Binding.lean:37` (verbatim, a BitVec fact), so Arch takes no
`DecodeFacts`.
Decode's own copy is `IsaWitness.ModelIface.Decode.BindingFacts.singletonAccess`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Decode
set_option autoImplicit true

theorem singletonAccess (word : BitVec w) (index : Nat) (inside : index < w) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access word index]) =
      BitVec.ofBool (word.getLsbD index) := by
  rw [Sail.BitVec.access, getElem!_pos word index inside, ← BitVec.getLsbD_eq_getElem inside]
  cases word.getLsbD index <;> rfl

end IsaWitness.Std.Decode

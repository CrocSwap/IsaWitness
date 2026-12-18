/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model

/-!
# `ModelIface.Arch.Export.KitBitfieldM32`: `ROR` at 32 bits (D2309 C3)

The 32-bit twin of `KitBitfieldM.ror64`, for the 32-bit bitfield words (`lsr wD, wN, #r`, UBFM
`sf = 0`) of `Release.TwoRun.CalleeSummary.DecRef` (C9: a Release module cannot unfold `ROR`):

* `ror32`: `ROR v r` for `0 < r < 32` is `v >>> r ||| v <<< (32 - r)`.
-/

@[expose] public section
namespace IsaWitness.ModelIface.KitBitfieldM
open IsaWitness.ModelIface.Model
set_option autoImplicit false

theorem ror32 (v : BitVec 32) (r : Nat) (h0 : 0 < r) (h : r < 32) :
    ROR v r = v >>> r ||| v <<< (32 - r) := by
  simp only [ROR, ArmFull.Functions.ROR, Sail.BitVec.length, Sail.BitVec.castWidth_eq]
  have h1 : (r == 0) = false := by simp; omega
  have h2 : Nat.mod r 32 = r := Nat.mod_eq_of_lt h
  simp only [h1, h2, Bool.false_eq_true, ite_false]
  have h3 : (((32 : Nat) : Int) - (r : Int)) = ((32 - r : Nat) : Int) := by omega
  rw [h3]
  rfl

end IsaWitness.ModelIface.KitBitfieldM

/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryReadRuns
import IsaWitness.Std.Model.EndOfDecode

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Kit.StepRuntime
namespace IsaWitness.Std.Exception
set_option autoImplicit false
public section

/-- The four saved condition flags. -/
@[expose] def savedFlags (x : BitVec 64) := x.extractLsb' 28 4

theorem savedFlags_update (x : BitVec 64) (i n : Nat) (y : BitVec n)
    (h : i + n ≤ 28 ∨ 32 ≤ i) :
    savedFlags (Sail.BitVec.updateSubrange' x i n y) = savedFlags x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have small : 28 + j < 64 := by omega
  simp only [savedFlags, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small]
  by_cases he : 28 + j < i
  · simp [he]
  · have ho : ¬28 + j - i < n := by omega
    simp [he, ho, BitVec.getLsbD_of_ge y _ (by omega : n ≤ 28 + j - i)]

theorem savedFlags_cond (x : BitVec 64) (i n : Nat) (y : BitVec n) (p : Prop) [Decidable p]
    (h : i + n ≤ 28 ∨ 32 ≤ i) :
    savedFlags (if p then Sail.BitVec.updateSubrange' x i n y else x) = savedFlags x := by
  split
  · exact savedFlags_update x i n y h
  · rfl

theorem savedFlags_set (x : BitVec 64) (y : BitVec 4) :
    savedFlags (Sail.BitVec.updateSubrange' x 28 4 y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have he : ¬28 + j < 28 := by omega
  have small : 28 + j < 64 := by omega
  simp only [savedFlags, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small,
    Nat.add_sub_cancel_left, he]
  simp [hj, show j < 64 by omega]

end
end IsaWitness.Std.Exception

/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model

/-!
# `ModelIface.Arch.Export.KitBitfieldM`: model facts for the bitfield value lemmas (D2034)

Model functions inside `Forms.Bitfield.result`, at 64 bits, for `Release.Export.KitL1BitfieldVal`
(C9: a Release module cannot unfold model declarations):

* `ror64`: `ROR v r` for `0 < r < 64` is `v >>> r ||| v <<< (64 - r)`; `ror64_zero`: `ROR v 0 = v`.
* `signRep64`: the sign replication of `result` (`castWidth (replicateBits (setWidth 1 (join1
  [access v i])) 64)`) for `i < 64` is all ones if bit `i` of `v` is set, else zero.
-/

@[expose] public section
namespace IsaWitness.ModelIface.KitBitfieldM
open IsaWitness.ModelIface.Model
set_option autoImplicit false

theorem ror64 (v : BitVec 64) (r : Nat) (h0 : 0 < r) (h : r < 64) :
    ROR v r = v >>> r ||| v <<< (64 - r) := by
  simp only [ROR, ArmFull.Functions.ROR, Sail.BitVec.length, Sail.BitVec.castWidth_eq]
  have h1 : (r == 0) = false := by simp; omega
  have h2 : Nat.mod r 64 = r := Nat.mod_eq_of_lt h
  simp only [h1, h2, Bool.false_eq_true, ite_false]
  have h3 : (((64 : Nat) : Int) - (r : Int)) = ((64 - r : Nat) : Int) := by omega
  rw [h3]
  rfl

theorem ror64_zero (v : BitVec 64) : ROR v 0 = v := by
  simp only [ROR, ArmFull.Functions.ROR, Sail.BitVec.length, Sail.BitVec.castWidth_eq]
  rfl

theorem signRep64 (v : BitVec 64) (i : Nat) (h : i < 64) :
    Model.BitVec.castWidth
        (Model.BitVec.replicateBits
          (BitVec.setWidth 1 (Model.BitVec.join1 [Model.BitVec.access v i])) 64) =
      if v.getLsbD i then BitVec.allOnes 64 else 0#64 := by
  have ha : Model.BitVec.access v i = BitVec.ofBool (v.getLsbD i) := by
    simp only [Model.BitVec.access]
    congr 1
    rw [getElem!_pos v i h, BitVec.getLsbD_eq_getElem h]
  rw [ha]
  cases v.getLsbD i <;> decide +kernel

end IsaWitness.ModelIface.KitBitfieldM

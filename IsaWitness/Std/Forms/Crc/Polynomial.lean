/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Crc.Polynomial.Defs
import all IsaWitness.Std.Forms.Crc.Polynomial.Defs
public import IsaWitness.Std.Forms.Reversal.Bit
public import IsaWitness.Std.Kit.RangeFoldDown

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Crc

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: reuse the verified bit permutation for the CRC helpers, with the helper's own draw site.
theorem bitReverse_run {w : Nat} (src : BitVec w) (s : State) :
    BitReverse src s = .ok src.reverse (bumpState 779 s) := by
  have reorder (i : Int) : (w : Int) - i - 1 = (w : Int) - 1 - i := by omega
  have loop := Reversal.Bit.bitLoop_run src
  simp only [RangeFold.bounds] at loop
  simp only [BitReverse, Sail.BitVec.length, bind, EStateM.bind, Functor.map, EStateM.map, castSame, PreSail.occLabel,
    modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, reorder]
  erw [loop] <;> rfl

-- CORE: the model's descending polynomial loop runs the explicit recurrence over indices width-1 through 32.
theorem polynomial_run {w : Nat} (data : BitVec w) (poly : BitVec 32) (s : State) (hw : 32 < w) :
    Poly32Mod2 data poly s = .ok (remainder poly data) s := by
  have hi0 : 0 ≤ (w : Int) - 1 := by omega
  have hi : (Sail.Int.toNatChecked ((w : Int) - 1) : Int) = (w : Int) - 1 := by
    simp only [Sail.Int.toNatChecked, ite_eq_left hi0, Int.toNat_of_nonneg hi0]
  have rang : ([Sail.Int.toNatChecked ((w : Int) - 1):32:-1]i : IntRange) = RangeFold.downBounds 32 (w - 32) := by
    unfold RangeFold.downBounds
    congr 1
    omega
  have loop := RangeFold.runDown 32 (w - 32) (fun i v => pure (.yield (polyStep poly i v)))
    (fun i v => polyStep poly (i : Int) v) (fun _ _ _ _ _ => rfl) data s
  have hsize : (w >b 32) = true := decide_eq_true hw
  simp only [Poly32Mod2, Sail.BitVec.length, hsize, ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure,
    EStateM.pure, ↓reduceIte]
  rw [← rang] at loop
  erw [loop]
  simp only [remainder, Sail.BitVec.extractLsb, BitVec.extractLsb] <;> rfl

end IsaWitness.Std.Forms.Crc

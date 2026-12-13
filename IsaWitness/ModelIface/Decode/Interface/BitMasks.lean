/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.BitMasks
open IsaWitness.Std

def length (N : BitVec 1) (imms : BitVec 6) : Int :=
  HighestSetBit (N +++ ~~~imms)

def levelMask (len : Int) : BitVec 6 :=
  Sail.BitVec.zeroExtend (Ones (n := Sail.Int.toNatChecked len)) 6

def invalidImmediate (immediate : Bool) (imms : BitVec 6) (levels : BitVec 6) : Bool :=
  immediate && ((imms &&& levels) == levels)

def elementSize (len : Int) : Int := Int.shiftl 1 (Sail.Int.toNatChecked len)

def elementIndex (len difference : Int) : Nat :=
  (integer_subrange difference (len - 1) 0).toNat

def masks (N : BitVec 1) (imms immr : BitVec 6) (immediate : Bool) (width : Nat) :
    Option (BitVec width × BitVec width) :=
  let len := length N imms
  let levels := levelMask len
  if len < 1 then none
  else if invalidImmediate immediate imms levels then none
  else
    let s : Int := (imms &&& levels).toNat
    let r : Int := (immr &&& levels).toNat
    let esize := elementSize len
    let d := elementIndex len (s - r)
    let welem : BitVec (Sail.Int.toNatChecked esize) :=
      Sail.BitVec.zeroExtend (Ones (n := Sail.Int.toNatChecked (s +
          1))) (Sail.Int.toNatChecked esize)
    let telem : BitVec (Sail.Int.toNatChecked esize) :=
      Sail.BitVec.zeroExtend (Ones (n := Sail.Int.toNatChecked ((d :
          Int) + 1))) (Sail.Int.toNatChecked esize)
    let count := Sail.Int.toNatChecked (Int.ediv width (Sail.Int.toNatChecked esize))
    some (Sail.BitVec.castWidth (Sail.BitVec.replicateBits (ROR welem (Sail.Int.toNatChecked
        r)) count),
      Sail.BitVec.castWidth (Sail.BitVec.replicateBits telem count))

-- CORE: highest-set-bit bounds of the seven-bit mask descriptor.
theorem model_length (N : BitVec 1) (imms : BitVec 6) :
    HighestSetBit (N +++ ~~~imms) = length N imms := rfl

theorem model_levelMask (len : Int) :
    Sail.BitVec.zeroExtend (Ones (n := Sail.Int.toNatChecked len)) 6 = levelMask len := rfl

theorem model_elementSize (len : Int) :
    Int.shiftl 1 (Sail.Int.toNatChecked len) = elementSize len := rfl

theorem model_elementIndex (len diff : Int) :
    (integer_subrange diff (len - 1) 0).toNat = elementIndex len diff := rfl

theorem model_invalidImmediate (imm : Bool) (imms levels : BitVec 6) :
    (imm && ((imms &&& levels) == levels)) = invalidImmediate imm imms levels := rfl

end IsaWitness.ModelIface.Decode.BitMasks

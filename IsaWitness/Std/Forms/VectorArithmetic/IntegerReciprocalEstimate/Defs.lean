/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.DotProduct.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate
set_option autoImplicit false

def sqrtArgument (a : Int) : Int :=
  if a < 256 then a * 2 + 1 else (Int.shiftl (Int.shiftr a 1) 1 + 1) * 2

def sqrtContinue (a b : Int) : Bool := decide (a * (b + 1) * (b + 1) < 268435456)

def sqrtWalk (a : Int) : Nat → Int → Int
  | 0, b => b
  | fuel + 1, b => if sqrtContinue a b then sqrtWalk a fuel (b + 1) else b

def sqrtEstimate (a : Int) : Int := (sqrtWalk (sqrtArgument a) 510 512 + 1) / 2

def recipEstimate (a : Int) : Int := (524288 / (a * 2 + 1) + 1) / 2

def estimateArg (operand : BitVec 32) : Int :=
  (Sail.BitVec.extractLsb operand 31 23).toNat

def shortInput (sqrt : Bool) (x : BitVec 32) : Bool :=
  decide (estimateArg x < if sqrt then 128 else 256)

def laneValue (sqrt : Bool) (x : BitVec 32) : BitVec 32 :=
  if shortInput sqrt x then Ones else
    let estimate := if sqrt then sqrtEstimate (estimateArg x) else recipEstimate (estimateArg x)
    integer_subrange estimate 8 0 +++ Zeros (n := 23)

def laneSites (sqrt : Bool) (x : BitVec 32) : List Nat :=
  if sqrt then [818, 819, 820] ++ if shortInput true x then [] else [815, 816]
  else [812, 813, 814] ++ if shortInput false x then [] else [811]

noncomputable def laneModel {real : Type} [SailReal real] (sqrt : Bool) (x : BitVec 32) :
    SailM (BitVec 32) :=
  if sqrt then UnsignedRSqrtEstimate (real := real) x else UnsignedRecipEstimate (real := real) x

end IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate

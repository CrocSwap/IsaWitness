/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.VectorLogical.RegisterProgram.Defs

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail
open IsaWitness.Std.Forms.VectorLogical
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorPermute

omit hMF in
/-- Every variant has an even number of lanes. The 64-bit vector with one
64-bit lane is represented by the decoder's undefined branch. -/
inductive Layout : Bool → Type where
  | byte (wide : Bool) : Layout wide
  | half (wide : Bool) : Layout wide
  | word (wide : Bool) : Layout wide
  | doubleword : Layout true

namespace Layout
omit hMF in
def bits {wide : Bool} : Layout wide → Nat
  | .byte _ => 8
  | .half _ => 16
  | .word _ => 32
  | .doubleword => 64

omit hMF in
def pairs {wide : Bool} (l : Layout wide) : Nat := dataSize wide / l.bits / 2
omit hMF in
def lanes {wide : Bool} (l : Layout wide) : Nat := 2 * l.pairs

omit hMF in
def fromEncoding (size : BitVec 2) (wide : Bool) : Option (Layout wide) :=
  match size.toNat with
  | 0 => some (.byte wide)
  | 1 => some (.half wide)
  | 2 => some (.word wide)
  | _ => match wide with
         | false => none
         | true => some .doubleword

end Layout

omit hMF in
def joined {n : Nat} (a b : BitVec n) : BitVec (n * 2) := Sail.BitVec.castWidth (b +++ a)

omit hMF in
def packed {wide : Bool} (l : Layout wide) (fill : Nat → BitVec l.bits) : BitVec (dataSize wide) :=
  (List.range' 0 l.lanes).foldl (fun r j => VectorLanes.insert r j l.bits (fill j)) 0

end IsaWitness.Std.Forms.VectorPermute

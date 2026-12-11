/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.VectorPermute.Layout.Defs

@[expose] public section

open Sail IsaWitness.Std.VectorLanes IsaWitness.Std.Forms.VectorLogical
open IsaWitness.Std.Forms.VectorPermute
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorArithmetic

inductive Shape : Nat → Type where
  | scalar : Shape 64
  | vector {wide : Bool} (layout : Layout wide) : Shape (dataSize wide)

def width (scalar wide : Bool) : Nat := if scalar then 64 else dataSize wide

def shape (scalar wide : Bool) (size : BitVec 2) : Option (Shape (width scalar wide)) :=
  match scalar with
  | true => if size == 3#2 then some .scalar else none
  | false => (Layout.fromEncoding size wide).map Shape.vector

namespace Shape

def bits {w : Nat} : Shape w → Nat
  | .scalar => 64
  | .vector l => l.bits

def lanes {w : Nat} : Shape w → Nat
  | .scalar => 1
  | .vector l => l.lanes

def packed {w : Nat} (g : Shape w) (laneValue : Nat → BitVec g.bits) : BitVec w :=
  (List.range' 0 g.lanes).foldl (fun result j => insert result j g.bits (laneValue j)) 0

end Shape

end IsaWitness.Std.Forms.VectorArithmetic

/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.Geometry.Defs

@[expose] public section

open Sail IsaWitness.Std.VectorLanes IsaWitness.Std.Forms.VectorLogical
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorArithmetic

inductive RevKind where
  | half | word | double

inductive RevLayout : RevKind → Bool → Type where
  | halfByte (wide : Bool) : RevLayout .half wide
  | wordByte (wide : Bool) : RevLayout .word wide
  | wordHalf (wide : Bool) : RevLayout .word wide
  | doubleByte (wide : Bool) : RevLayout .double wide
  | doubleHalf (wide : Bool) : RevLayout .double wide
  | doubleWord (wide : Bool) : RevLayout .double wide

namespace RevLayout

def bits {kind : RevKind} {wide : Bool} : RevLayout kind wide → Nat
  | .halfByte _ | .wordByte _ | .doubleByte _ => 8
  | .wordHalf _ | .doubleHalf _ => 16
  | .doubleWord _ => 32

def group {kind : RevKind} {wide : Bool} : RevLayout kind wide → Nat
  | .halfByte _ | .wordHalf _ | .doubleWord _ => 2
  | .wordByte _ | .doubleHalf _ => 4
  | .doubleByte _ => 8

def containers {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : Nat :=
  dataSize wide / (g.group * g.bits)

def lanes {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : Nat :=
  g.containers * g.group

def fromEncoding (kind : RevKind) (wide : Bool) (size : BitVec 2) : Option (RevLayout kind wide) :=
  match kind with
  | .half =>
    match size.toNat with
    | 0 => some (.halfByte wide)
    | _ => none
  | .word =>
    match size.toNat with
    | 0 => some (.wordByte wide)
    | 1 => some (.wordHalf wide)
    | _ => none
  | .double =>
    match size.toNat with
    | 0 => some (.doubleByte wide)
    | 1 => some (.doubleHalf wide)
    | 2 => some (.doubleWord wide)
    | _ => none

def source {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (p : Nat × Nat) : Nat :=
  p.1 * g.group + p.2

def destination {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (p : Nat × Nat) : Nat :=
  p.1 * g.group + (g.group - 1 - p.2)

def schedule {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : List (Nat × Nat) :=
  (List.range' 0 g.containers).flatMap fun c => (List.range' 0 g.group).map fun k => (c, k)

def put {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (operand result : BitVec (dataSize wide))
    (p : Nat × Nat) : BitVec (dataSize wide) :=
  insert result (g.destination p) g.bits (element operand (g.source p) g.bits)

def compute {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (operand : BitVec (dataSize wide)) :
    BitVec (dataSize wide) :=
  g.schedule.foldl (g.put operand) 0

end RevLayout
end IsaWitness.Std.Forms.VectorArithmetic

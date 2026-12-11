/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.DotProduct.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct
set_option autoImplicit false
set_option maxRecDepth 1024

inductive Source where
  | uniform
  | indexed (unsignedA : Bool) (group : Fin 4)

abbrev Source.width (src : Source) (wide : Bool) : Nat :=
  match src with
  | .uniform => dataSize wide
  | .indexed _ _ => 128

def Source.group (src : Source) (e : Nat) : Nat :=
  match src with
  | .uniform => e
  | .indexed _ group => group.val

def Source.unsignedA (src : Source) : Bool :=
  match src with
  | .uniform => true
  | .indexed unsignedA _ => unsignedA

def Source.site (src : Source) : Nat :=
  match src with
  | .uniform => 5028
  | .indexed _ _ => 5012

def lane {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v) (e : Nat)
    (acc : BitVec 32) : BitVec 32 :=
  (List.range' 0 4).foldl
    (fun sum k => BitVec.addInt sum
      (extendedLane src.unsignedA (element a (4 * e + k) 8) *
        extendedLane (!src.unsignedA) (element b (4 * src.group e + k) 8))) acc

def laneValue (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide)) (e : Nat) : BitVec 32 :=
  lane src a b e (element c e 32)

def result (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide)) : BitVec (dataSize wide) :=
  (List.range' 0 (DotProduct.lanes wide)).foldl
    (fun out e => insert out e 32 (laneValue src wide a c b e)) 0

def value (src : Source) (wide : Bool) (d n m : Fin 32) (r : Regs) : BitVec (dataSize wide) :=
  result src wide (readV n (dataSize wide) r) (readV d (dataSize wide) r)
    (readV m (src.width wide) r)

noncomputable def model (src : Source) (wide : Bool) (d n m : Fin 32) : SailM Unit :=
  match src with
  | .uniform => execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot
      d.val (dataSize wide) (DotProduct.lanes wide) m.val n.val
  | .indexed unsignedA group => execute_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
      d.val (dataSize wide) (DotProduct.lanes wide) group.val m.val n.val unsignedA (!unsignedA)

end IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct

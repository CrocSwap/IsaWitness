/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector
set_option autoImplicit false
set_option maxRecDepth 1024

def accumulate {width : Nat} (sub : Bool) (acc product : BitVec width) : BitVec width :=
  if sub then acc - product else acc + product

def lane (l : Layout false) (sub unsigned : Bool) (a b : BitVec 64)
    (acc : BitVec 128) (i : Nat) : BitVec (2 * l.bits) :=
  accumulate sub (element acc i (2 * l.bits)) (MultiplyLongVector.laneValue l unsigned a b i)

def result (l : Layout false) (sub unsigned : Bool) (a b : BitVec 64)
    (c : BitVec 128) : BitVec 128 :=
  (List.range' 0 l.lanes).foldl (fun out i => insert out i (2 * l.bits) (lane l sub unsigned a b c i)) 0

def value (l : Layout false) (sub unsigned high : Bool) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  result l sub unsigned (Parts.read high n r) (Parts.read high m r) (readV d 128 r)

noncomputable def model (l : Layout false) (sub unsigned high : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
    d.val 64 l.lanes l.bits m.val n.val high.toNat sub unsigned

end IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector

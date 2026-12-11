/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.LongReduce.Defs
public import IsaWitness.Std.Forms.VectorArithmetic.Parts.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector
set_option autoImplicit false

def operand (layout : Layout false) (unsigned : Bool) (v : BitVec 64) (i : Nat) : Int :=
  extendedLane unsigned (element v i layout.bits)

def laneValue (layout : Layout false) (unsigned : Bool) (a b : BitVec 64) (i : Nat) :
    BitVec (2 * layout.bits) :=
  lowBits (2 * layout.bits) (operand layout unsigned a i * operand layout unsigned b i)

def result (layout : Layout false) (unsigned : Bool) (a b : BitVec 64) : BitVec 128 :=
  (List.range' 0 layout.lanes).foldl (fun result i =>
    insert result i (2 * layout.bits) (laneValue layout unsigned a b i)) 0

def value (layout : Layout false) (unsigned high : Bool) (n m : Fin 32) (r : Regs) : BitVec 128 :=
  result layout unsigned (Parts.read high n r) (Parts.read high m r)

noncomputable def model (layout : Layout false) (unsigned high : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product
    d.val 64 layout.lanes layout.bits m.val n.val high.toNat unsigned

end IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector
end

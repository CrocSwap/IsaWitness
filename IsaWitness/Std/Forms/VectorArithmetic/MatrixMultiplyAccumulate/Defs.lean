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

namespace IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate
set_option autoImplicit false
set_option maxRecDepth 1024

def byteProduct (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col k : Nat) : Int :=
  extendedLane unsignedA (element a (8 * row + k) 8) *
    extendedLane unsignedB (element b (8 * col + k) 8)

def dot (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (initial : BitVec 32) : BitVec 32 :=
  (List.range' 0 8).foldl
    (fun sum k => BitVec.addInt sum (byteProduct unsignedA unsignedB a b row col k)) initial

def cell (unsignedA unsignedB : Bool) (a b c : BitVec 128) (i : Nat) : BitVec 32 :=
  dot unsignedA unsignedB a b (i / 2) (i % 2) (element c i 32)

def result (unsignedA unsignedB : Bool) (a b c : BitVec 128) : BitVec 128 :=
  (List.range' 0 4).foldl (fun out i => insert out i 32 (cell unsignedA unsignedB a b c i)) 0

/-- The seed, initial sum and initial product sites in MatMulAdd. -/
def sites : List Nat := [837, 838, 839]

def value (unsignedA unsignedB : Bool) (d m n : Fin 32) (r : Regs) : BitVec 128 :=
  result unsignedA unsignedB (readV n 128 r) (readV m 128 r) (readV d 128 r)

noncomputable def model (unsignedA unsignedB : Bool) (d m n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    d.val m.val n.val unsignedA unsignedB

end IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate

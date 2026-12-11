/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyAccumulate.Defs
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector.Defs
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyLong
set_option autoImplicit false
set_option maxRecDepth 1024

abbrev Source (l : Layout false) := IndexedMultiplyAccumulate.Source (Shape.vector l)

def product (l : Layout false) (unsigned : Bool) (arg : BitVec 64) (scalar : Int) (i : Nat) :
    BitVec (2 * l.bits) :=
  lowBits (2 * l.bits) (MultiplyLongVector.operand l unsigned arg i * scalar)

def lane (l : Layout false) (mode : Option Bool) (unsigned : Bool) (arg : BitVec 64)
    (scalar : Int) (acc : BitVec 128) (i : Nat) : BitVec (2 * l.bits) :=
  let p := product l unsigned arg scalar i
  match mode with
  | none => p
  | some sub => MultiplyLongAccumulateVector.accumulate sub (element acc i (2 * l.bits)) p

def result (l : Layout false) (mode : Option Bool) (unsigned : Bool) (a : BitVec 64)
    (b : Int) (c : BitVec 128) : BitVec 128 :=
  (List.range' 0 l.lanes).foldl (fun out i => insert out i (2 * l.bits) (lane l mode unsigned a b c i)) 0

def sites (mode : Option Bool) : Nat × Nat × Nat :=
  match mode with
  | none => (4855, 4856, 4857)
  | some _ => (4835, 4836, 4837)

def value (l : Layout false) (source : Source l) (mode : Option Bool) (unsigned high : Bool)
    (d n : Fin 32) (r : Regs) : BitVec 128 :=
  let scalar := extendedLane unsigned (element (readV source.register (dataSize source.wide) r)
    source.index l.bits)
  let c := match mode with | none => 0 | some _ => readV d 128 r
  result l mode unsigned (Parts.read high n r) scalar c

noncomputable def model (l : Layout false) (source : Source l) (mode : Option Bool)
    (unsigned high : Bool) (d n : Fin 32) : SailM Unit :=
  match mode with
  | none =>
    execute_aarch64_instrs_vector_arithmetic_binary_element_mul_long d.val 64 l.lanes l.bits
      (dataSize source.wide) source.index source.register.val n.val high.toNat unsigned
  | some sub =>
    execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long d.val 64 l.lanes l.bits
      (dataSize source.wide) source.index source.register.val n.val high.toNat sub unsigned

end IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyLong

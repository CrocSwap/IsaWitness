/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree readsList readsList_bti writeX64 set_back set_after)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Multiply

inductive Operation
  | uniform (wide subtract : Bool)
  | widening (unsigned : Bool)
  | high (unsigned : Bool)

structure Operands where
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5
  Ra : BitVec 5

def signedOrUnsigned {w : Nat} (unsigned : Bool) (value : BitVec w) : Int :=
  if unsigned then value.toNat else value.toInt

def multiplyAccumulate (subtract : Bool) (addend left right : Int) : Int :=
  if subtract then addend - left * right else addend + left * right

def low32 (value : Int) : BitVec 64 :=
  Sail.BitVec.zeroExtend (integer_subrange value 31 0) 64

def low64 (value : Int) : BitVec 64 := integer_subrange value 63 0

def result (op : Operation) (x : Operands) (r : Regs) : BitVec 64 :=
  match op with
  | .uniform true subtract =>
    low64 (multiplyAccumulate subtract (rd64 x.Ra r).toNat (rd64 x.Rn r).toNat (rd64 x.Rm r).toNat)
  | .uniform false subtract =>
    low32 (multiplyAccumulate subtract (rd32 x.Ra r).toNat (rd32 x.Rn r).toNat (rd32 x.Rm r).toNat)
  | .widening unsigned =>
    low64 (multiplyAccumulate false (signedOrUnsigned unsigned (rd64 x.Ra r))
      (signedOrUnsigned unsigned (rd32 x.Rn r)) (signedOrUnsigned unsigned (rd32 x.Rm r)))
  | .high unsigned =>
    integer_subrange (signedOrUnsigned unsigned (rd64 x.Rn r) * signedOrUnsigned unsigned (rd64 x.Rm r)) 127 64

def writeResult (op : Operation) (x : Operands) (r : Regs) : Regs := writeX64 x.Rd (result op x r) r

def drawSites : Operation → List Nat
  | .uniform _ _ => [4646]
  | .widening _ => [4820]
  | .high _ => []

noncomputable def body (op : Operation) (x : Operands) : SailM Unit :=
  match op with
  | .uniform true subtract =>
    execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub x.Ra.toNat x.Rd.toNat 64 64
      x.Rm.toNat x.Rn.toNat subtract
  | .uniform false subtract =>
    execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub x.Ra.toNat x.Rd.toNat 32 32
      x.Rm.toNat x.Rn.toNat subtract
  | .widening unsigned =>
    execute_aarch64_instrs_integer_arithmetic_mul_widening_32_64 x.Ra.toNat x.Rd.toNat 32 64
      x.Rm.toNat x.Rn.toNat false unsigned
  | .high unsigned =>
    execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi x.Rd.toNat 64 x.Rm.toNat x.Rn.toNat unsigned

def footprint (x : Operands) : Footprint :=
  if h : x.Rd.toNat < 31 then [.gpr ⟨x.Rd.toNat, h⟩] else []

end IsaWitness.Std.Forms.Multiply

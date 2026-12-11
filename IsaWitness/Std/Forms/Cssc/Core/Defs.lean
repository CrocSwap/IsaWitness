/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Crc.Polynomial.Defs
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Forms.Multiply.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd32 rd64 writeX64)
open IsaWitness.Std.Forms.Multiply (low32 low64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Cssc

inductive Operation
  | abs | cnt | ctz | smax | smin | umax | umin

structure Operands where
  wide : Bool
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5

def intResult {w : Nat} (op : Operation) (left right : BitVec w) : Int :=
  match op with
  | .abs => left.toInt.natAbs
  | .cnt => BitCount left
  | .ctz => CountLeadingZeroBits left.reverse
  | .smax => max left.toInt right.toInt
  | .smin => min left.toInt right.toInt
  | .umax => max left.toNat right.toNat
  | .umin => min left.toNat right.toNat

def result (op : Operation) (x : Operands) (r : Regs) : BitVec 64 :=
  if x.wide then low64 (intResult op (rd64 x.Rn r) (rd64 x.Rm r))
  else low32 (intResult op (rd32 x.Rn r) (rd32 x.Rm r))

noncomputable def rawBody (op : Operation) (x : Operands) : SailM Unit :=
  let w := if x.wide then 64 else 32
  match op with
  | .abs => execute_aarch64_instrs_integer_arithmetic_unary_abs x.Rd.toNat w x.Rn.toNat
  | .cnt => execute_aarch64_instrs_integer_arithmetic_unary_cnt x.Rd.toNat w x.Rn.toNat
  | .ctz => execute_aarch64_instrs_integer_arithmetic_unary_ctz x.Rd.toNat w x.Rn.toNat
  | .smax => execute_aarch64_instrs_integer_arithmetic_max_min_smax_reg x.Rd.toNat w x.Rm.toNat x.Rn.toNat
  | .smin => execute_aarch64_instrs_integer_arithmetic_max_min_smin_reg x.Rd.toNat w x.Rm.toNat x.Rn.toNat
  | .umax => execute_aarch64_instrs_integer_arithmetic_max_min_umax_reg x.Rd.toNat w x.Rm.toNat x.Rn.toNat
  | .umin => execute_aarch64_instrs_integer_arithmetic_max_min_umin_reg x.Rd.toNat w x.Rm.toNat x.Rn.toNat

def sites : Operation → List Nat
  | .ctz => [779]
  | _ => []

noncomputable def body (op : Operation) : Operands → SailM Unit := FeatureProgram.body .FEAT_CSSC (rawBody op)

end IsaWitness.Std.Forms.Cssc

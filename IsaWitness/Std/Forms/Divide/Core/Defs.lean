/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Kit.RealBtiStep
public import IsaWitness.Std.Forms.Multiply.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd32 rd64 writeX64)
open IsaWitness.Std.Forms.Multiply (signedOrUnsigned)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Divide

structure Operands where
  wide : Bool
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5

def quotient (real : Type) [SailReal real] {w : Nat}
    (unsigned : Bool) (left right : BitVec w) : Int :=
  if IsZero right then 0
  else
    let numerator := to_real (R := real) (signedOrUnsigned unsigned left)
    let denominator := to_real (R := real) (signedOrUnsigned unsigned right)
    RoundTowardsZero (div_real numerator denominator)

def result (real : Type) [SailReal real] (unsigned : Bool) (x : Operands) (r : Regs) : BitVec 64 :=
  if x.wide then integer_subrange (quotient real unsigned (rd64 x.Rn r) (rd64 x.Rm r)) 63 0
  else Sail.BitVec.zeroExtend (integer_subrange (quotient real unsigned (rd32 x.Rn r) (rd32 x.Rm r)) 31 0) 64

noncomputable def body (real : Type) [SailReal real] (unsigned : Bool) (x : Operands) : SailM Unit :=
  execute_aarch64_instrs_integer_arithmetic_div (real := real) x.Rd.toNat (if x.wide then 64 else 32)
    x.Rm.toNat x.Rn.toNat unsigned

def sites : List Nat := [4762]

end IsaWitness.Std.Forms.Divide

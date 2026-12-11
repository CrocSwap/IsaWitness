/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Forms.Multiply.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd32 rd64 writeX64)
open IsaWitness.Std.Forms.Multiply (Operands signedOrUnsigned multiplyAccumulate low64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.MultiplySubLong

def result (unsigned : Bool) (x : Operands) (r : Regs) : BitVec 64 :=
  low64 (multiplyAccumulate true (signedOrUnsigned unsigned (rd64 x.Ra r))
    (signedOrUnsigned unsigned (rd32 x.Rn r)) (signedOrUnsigned unsigned (rd32 x.Rm r)))

noncomputable def body (unsigned : Bool) (x : Operands) : SailM Unit :=
  execute_aarch64_instrs_integer_arithmetic_mul_widening_32_64 x.Ra.toNat x.Rd.toNat 32 64
    x.Rm.toNat x.Rn.toNat true unsigned

def sites : List Nat := [4820]

end IsaWitness.Std.Forms.MultiplySubLong

/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.LeadingCount

structure Operands where
  wide : Bool
  Rd : BitVec 5
  Rn : BitVec 5

def count {w : Nat} (sign : Bool) (v : BitVec w) : Int :=
  if sign then CountLeadingSignBits v else CountLeadingZeroBits v

def result (sign : Bool) (x : Operands) (r : Regs) : BitVec 64 :=
  if x.wide then integer_subrange (count sign (rd64 x.Rn r)) 63 0
  else Sail.BitVec.zeroExtend (integer_subrange (count sign (rd32 x.Rn r)) 31 0) 64

noncomputable def body (sign : Bool) (x : Operands) : SailM Unit :=
  execute_aarch64_instrs_integer_arithmetic_cnt x.Rd.toNat (if x.wide then 64 else 32)
    x.Rn.toNat (if sign then .CountOp_CLS else .CountOp_CLZ)

def sites : List Nat := [4031]

end IsaWitness.Std.Forms.LeadingCount

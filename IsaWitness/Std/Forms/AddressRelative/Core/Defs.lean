/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (writeX64)
set_option autoImplicit false

namespace IsaWitness.Std.Forms.AddressRelative

structure Operands where
  Rd : BitVec 5
  hi : BitVec 19
  lo : BitVec 2

def displacement (page : Bool) (x : Operands) : BitVec 64 :=
  if page then sign_extend ((x.hi +++ x.lo) +++ 0#12) 64
  else sign_extend (x.hi +++ x.lo) 64

def value (page : Bool) (x : Operands) (r : Regs) : BitVec 64 :=
  let base := if page then Sail.BitVec.updateSubrange r._PC 11 0 0#12 else r._PC
  base + displacement page x

noncomputable def body (page : Bool) (x : Operands) : SailM Unit :=
  execute_aarch64_instrs_integer_arithmetic_address_pc_rel x.Rd.toNat (displacement page x) page

-- CORE: ADRP aligns the old architectural PC before adding the sign-extended shifted displacement.

end IsaWitness.Std.Forms.AddressRelative

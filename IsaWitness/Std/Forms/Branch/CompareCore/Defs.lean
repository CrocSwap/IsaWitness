/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Branch.ConditionalCore.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.Branch.Compare

set_option autoImplicit false
set_option maxRecDepth 2048

def gprValue (n : Nat) (r : Regs) : BitVec 64 :=
  if hn : n < 31 then r.gpr[n] else 0#64

def size (sf : BitVec 1) : Nat := if sf == 1#1 then 64 else 32

def operand (sf : BitVec 1) (n : Nat) (r : Regs) : BitVec (size sf) :=
  (gprValue n r).setWidth (size sf)

-- CORE: XZR/WZR reads return zero. Real GPRs are truncated to the instruction width.

protected def target (imm : BitVec 19) (r : Regs) : BitVec 64 :=
  r._PC + sign_extend (imm +++ 0#2) 64

open IsaWitness.Std.Forms.Branch.Compare (target)

def program (iszero : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) : Prog :=
  testRegs (fun r => IsZero (operand sf rt.toNat r) == iszero)
    (.peek (target imm) fun addr => branchProg addr .BranchType_DIR true)
    Cond.notTaken

def reads : List Loc := Cond.reads ++ (List.finRange 31).map Loc.gpr

end IsaWitness.Std.Forms.Branch.Compare

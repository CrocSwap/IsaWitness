/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.AddSubShift.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (opnd2 setNZCV)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.AddSubCarry

structure Operands where
  wide : Bool
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5

def result (sub : Bool) (x : Operands) (r : Regs) : BitVec 64 × BitVec 4 :=
  if x.wide then
    AddWithCarry (rd64 x.Rn r) (opnd2 sub (rd64 x.Rm r)) r.PSTATE.C
  else
    let rr := AddWithCarry (rd32 x.Rn r) (opnd2 sub (rd32 x.Rm r)) r.PSTATE.C
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

def writeResult (flags sub : Bool) (x : Operands) (r : Regs) : Regs :=
  let rr := result sub x r
  writeX64 x.Rd rr.1 (if flags then setNZCV rr.2 r else r)

noncomputable def body (flags sub : Bool) (x : Operands) : SailM Unit :=
  execute_aarch64_instrs_integer_arithmetic_add_sub_carry x.Rd.toNat (if x.wide then 64 else 32)
    x.Rm.toNat x.Rn.toNat flags sub

def drawSites : List Nat := [3913, 3914]

def footprint (flags : Bool) (x : Operands) : Footprint :=
  (if flags then [.nzcv] else []) ++ (if h : x.Rd.toNat < 31 then [.gpr ⟨x.Rd.toNat, h⟩] else [])

/-- The carry-in is read before the destination and flags are written. -/
def readsList : List Loc := .nzcv :: AddSubShift.readsList

end IsaWitness.Std.Forms.AddSubCarry

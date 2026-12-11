/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.AddSubExtend.Extend.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (op64 op32 opnd2 cin setNZCV writeDst dstFootprint readsList)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.AddSubExtend

structure Operands where
  wide : Bool
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5
  option : BitVec 3
  shift : BitVec 3

def result (sub : Bool) (x : Operands) (r : Regs) : BitVec 64 × BitVec 4 :=
  if x.wide then
    let right := regValue (kind x.option) x.shift.toNat (rd64 x.Rm r)
    AddWithCarry (op64 x.Rn r) (opnd2 sub right) (cin sub)
  else
    let right := regValue (kind x.option) x.shift.toNat (rd32 x.Rm r)
    let rr := AddWithCarry (op32 x.Rn r) (opnd2 sub right) (cin sub)
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

def writeResult (flags sub : Bool) (x : Operands) (r : Regs) : Regs :=
  let rr := result sub x r
  writeDst flags x.Rd rr.1 (if flags then setNZCV rr.2 r else r)

def sites : List Nat := [3928, 2457, 2458, 3929, 3930]

def bad (x : Operands) : Bool := (x.shift.toNat : Int) >b 4

noncomputable def body (flags sub : Bool) (x : Operands) : SailM Unit :=
  if bad x then sailThrow (.Error_Undefined ())
  else execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg x.Rd.toNat (if x.wide then 64 else 32)
    (kind x.option) x.Rm.toNat x.Rn.toNat flags x.shift.toNat sub

def footprint (flags : Bool) (x : Operands) : Footprint :=
  (if flags then [.nzcv] else []) ++ dstFootprint flags x.Rd

end IsaWitness.Std.Forms.AddSubExtend

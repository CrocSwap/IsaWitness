/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.VariableShift.Core.Defs
public import IsaWitness.Std.Forms.LogicalImm.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (opnd2 setNZCV)
open IsaWitness.Std.Forms.AddSubShift (decShift rd32 rd64 writeX64)
open IsaWitness.Std.Forms.LogicalImm (applyOp)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.LogicalShift

structure Operands where
  sf : BitVec 1
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5
  shift : BitVec 2
  imm6 : BitVec 6

def bad (x : Operands) : Bool := (x.sf == 0#1) && x.imm6.getLsbD 5

def value {w : Nat} (op : LogicalOp) (invert : Bool) (left right : BitVec w)
    (shift : ShiftType) (amount : Nat) : BitVec w :=
  applyOp op left (opnd2 invert (VariableShift.shift shift right amount))

def result (op : LogicalOp) (invert : Bool) (x : Operands) (r : Regs) : BitVec 64 × BitVec 4 :=
  if x.sf == 1#1 then
    let v := value op invert (rd64 x.Rn r) (rd64 x.Rm r) (decShift x.shift) x.imm6.toNat
    (v, LogicalImm.flags v)
  else
    let v := value op invert (rd32 x.Rn r) (rd32 x.Rm r) (decShift x.shift) x.imm6.toNat
    (Sail.BitVec.zeroExtend v 64, LogicalImm.flags v)

def writeResult (op : LogicalOp) (invert flags : Bool) (x : Operands) (r : Regs) : Regs :=
  let rr := result op invert x r
  writeX64 x.Rd rr.1 (if flags then setNZCV rr.2 r else r)

noncomputable def body (op : LogicalOp) (invert flags : Bool) (x : Operands) : SailM Unit :=
  if bad x then sailThrow (.Error_Undefined ())
  else execute_aarch64_instrs_integer_logical_shiftedreg x.Rd.toNat (if x.sf == 1#1 then 64 else 32)
    invert x.Rm.toNat x.Rn.toNat op flags x.imm6.toNat (decShift x.shift)

def sites : List Nat := [3957]

def footprint (flags : Bool) (x : Operands) : Footprint :=
  (if flags then [.nzcv] else []) ++ GprResult.footprint x.Rd

end IsaWitness.Std.Forms.LogicalShift

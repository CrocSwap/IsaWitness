/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.AddSubShift.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.MoveWide

structure Fields where
  sf : BitVec 1
  hw : BitVec 2
  imm : BitVec 16
  Rd : BitVec 5

def position (hw : BitVec 2) : Nat := (hw +++ 0#4).toNat

def bad (x : Fields) : Bool := (x.sf == 0#1) && x.hw.getLsbD 1

def moveResult {n : Nat} (op : MoveWideOp) (hw : BitVec 2) (imm : BitVec 16)
    (old : BitVec n) : BitVec n :=
  let dest := if op == .MoveWideOp_K then old else 0
  let moved := Sail.BitVec.updateSubrange dest (position hw + 15) (position hw) (Sail.BitVec.castWidth imm)
  if op == .MoveWideOp_N then ~~~moved else moved

def result (op : MoveWideOp) (x : Fields) (r : Regs) : BitVec 64 :=
  if x.sf = 1#1 then moveResult op x.hw x.imm (rd64 x.Rd r)
  else Sail.BitVec.zeroExtend (moveResult op x.hw x.imm (rd32 x.Rd r)) 64

def footprint (x : Fields) : Footprint :=
  if h : x.Rd.toNat < 31 then [.gpr ⟨x.Rd.toNat, h⟩] else []

def writeResult (op : MoveWideOp) (x : Fields) (r : Regs) : Regs :=
  writeX64 x.Rd (result op x r) r

-- CORE: a move-wide update changes only the selected destination register.

noncomputable def execBody (op : MoveWideOp) (x : Fields) : SailM Unit :=
  if bad x then sailThrow (.Error_Undefined ())
  else if x.sf = 1#1 then
    execute_aarch64_instrs_integer_ins_ext_insert_movewide x.Rd.toNat 64 x.imm op (position x.hw)
  else execute_aarch64_instrs_integer_ins_ext_insert_movewide x.Rd.toNat 32 x.imm op (position x.hw)

end IsaWitness.Std.Forms.MoveWide

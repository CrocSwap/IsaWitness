/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Conditional.Common.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (opnd2 cin setNZCV)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Conditional

inductive Operation
  | select (increment invert : Bool)
  | compareReg (subtract : Bool)
  | compareImm (subtract : Bool)

structure Operands where
  wide : Bool
  condition : BitVec 4
  Rn : BitVec 5
  rhs : BitVec 5
  Rd : BitVec 5
  fallback : BitVec 4

def alter {n : Nat} (increment invert : Bool) (rhs : BitVec n) : BitVec n :=
  let value := opnd2 invert rhs
  if increment then Sail.BitVec.addInt value 1 else value

def selectValue (increment invert taken : Bool) (x : Operands) (r : Regs) : BitVec 64 :=
  if x.wide then
    if taken then rd64 x.Rn r else alter increment invert (rd64 x.rhs r)
  else
    Sail.BitVec.zeroExtend (if taken then rd32 x.Rn r else alter increment invert (rd32 x.rhs r)) 64

def compareValue (immediate subtract taken : Bool) (x : Operands) (r : Regs) : BitVec 4 :=
  if taken then
    if x.wide then
      let rhs : BitVec 64 := if immediate then Sail.BitVec.zeroExtend x.rhs 64 else rd64 x.rhs r
      (AddWithCarry (rd64 x.Rn r) (opnd2 subtract rhs) (cin subtract)).2
    else
      let rhs : BitVec 32 := if immediate then Sail.BitVec.zeroExtend x.rhs 32 else rd32 x.rhs r
      (AddWithCarry (rd32 x.Rn r) (opnd2 subtract rhs) (cin subtract)).2
  else x.fallback

def update (op : Operation) (taken : Bool) (x : Operands) (r : Regs) : Regs :=
  match op with
  | .select increment invert => writeX64 x.Rd (selectValue increment invert taken x r) r
  | .compareReg subtract => setNZCV (compareValue false subtract taken x r) r
  | .compareImm subtract => setNZCV (compareValue true subtract taken x r) r

def footprint (op : Operation) (x : Operands) : Footprint :=
  match op with
  | .select _ _ => if h : x.Rd.toNat < 31 then [.gpr ⟨x.Rd.toNat, h⟩] else []
  | .compareReg _ | .compareImm _ => [.nzcv]

def drawSites : Operation → List Nat
  | .select _ _ => [4095, 669]
  | .compareReg _ | .compareImm _ => [669]

noncomputable def body (op : Operation) (x : Operands) : SailM Unit :=
  match op with
  | .select inc inv =>
    execute_aarch64_instrs_integer_conditional_select x.condition x.Rd.toNat (if x.wide then 64 else 32)
      inc inv x.rhs.toNat x.Rn.toNat
  | .compareReg sub =>
    execute_aarch64_instrs_integer_conditional_compare_register x.condition (if x.wide then 64 else 32)
      x.fallback x.rhs.toNat x.Rn.toNat sub
  | .compareImm sub =>
    if x.wide then execute_aarch64_instrs_integer_conditional_compare_immediate x.condition 64 x.fallback
      (Sail.BitVec.zeroExtend x.rhs 64) x.Rn.toNat sub
    else execute_aarch64_instrs_integer_conditional_compare_immediate x.condition 32 x.fallback
      (Sail.BitVec.zeroExtend x.rhs 32) x.Rn.toNat sub

end IsaWitness.Std.Forms.Conditional

/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Base.Decode.BitMasks
public import IsaWitness.Std.Forms.MaskImmediate.Encoding
public import IsaWitness.Std.Kit.GuardedBtiStep
public import IsaWitness.Std.Forms.AddSubShift.Core

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (bit1_cases setNZCV writeDst dstFootprint setIf_eq)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree readsList readsList_bti)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.LogicalImm

open IsaWitness.Std.Forms.MaskImmediate (Fields)

def width (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

def wrongWidth (x : Fields) : Bool := (x.sf == 0#1) && (x.N != 0#1)

def masks (x : Fields) : Option (BitVec (width x) × BitVec (width x)) :=
  BitMasks.masks x.N x.imms x.immr true (width x)

def rejectsBeforeBti (x : Fields) : Bool := !wrongWidth x && (masks x).isNone

def applyOp {n : Nat} (op : LogicalOp) (left right : BitVec n) : BitVec n :=
  match op with
  | .LogicalOp_AND => left &&& right
  | .LogicalOp_ORR => left ||| right
  | .LogicalOp_EOR => left ^^^ right

def flags {n : Nat} (value : BitVec n) : BitVec 4 :=
  (BitVec.setWidth 1 (Sail.BitVec.join1
    [Sail.BitVec.access value (Sail.Int.toNatChecked ((n : Int) - 1))]) +++ IsZeroBit value) +++ 0#2

def operand (n : Nat) (src : BitVec 5) (r : Regs) : BitVec n :=
  if n = 64 then Sail.BitVec.castWidth (rd64 src r) else Sail.BitVec.castWidth (rd32 src r)

def resultRegs {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5)
    (mask : BitVec n) (r : Regs) : Regs :=
  let result := applyOp op (operand n src r) mask
  writeDst setFlags dst (Sail.BitVec.zeroExtend result 64)
    (if setFlags then setNZCV (flags result) r else r)

def resultFootprint (setFlags : Bool) (dst : BitVec 5) : Footprint :=
  (if setFlags then [.nzcv] else []) ++ dstFootprint setFlags dst

noncomputable def execBody (op : LogicalOp) (setFlags : Bool) (x : Fields) : SailM Unit :=
  if wrongWidth x then sailThrow (.Error_Undefined ())
  else match masks x with
    | none => sailThrow (.Error_Undefined ())
    | some (wmask, _) =>
        execute_aarch64_instrs_integer_logical_immediate x.Rd.toNat (width x) wmask x.Rn.toNat op setFlags

end IsaWitness.Std.Forms.LogicalImm

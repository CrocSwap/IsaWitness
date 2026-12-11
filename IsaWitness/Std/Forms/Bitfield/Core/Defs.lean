/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.LogicalImm.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.MaskImmediate (Fields)
open IsaWitness.Std.Forms.LogicalImm (width operand)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 writeX64 readsList)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Bitfield

def wrongFields (x : Fields) : Bool :=
  if x.sf = 1#1 then x.N != 1#1
  else (x.N != 0#1) || x.immr.getLsbD 5 || x.imms.getLsbD 5

def masks (x : Fields) : Option (BitVec (width x) × BitVec (width x)) :=
  BitMasks.masks x.N x.imms x.immr false (width x)

def rejectsBeforeBti (x : Fields) : Bool := !wrongFields x && (masks x).isNone

def result {n : Nat} (extend inzero : Bool) (dst src : BitVec n)
    (rotation signIndex : Nat) (wmask tmask : BitVec n) : BitVec n :=
  let d := if inzero then 0 else dst
  let bot := (d &&& ~~~wmask) ||| (ROR src rotation &&& wmask)
  let top := if extend then
    Sail.BitVec.castWidth
      (Sail.BitVec.replicateBits (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access src signIndex])) n)
    else d
  (top &&& ~~~tmask) ||| (bot &&& tmask)

def writeResult {n : Nat} (extend inzero : Bool) (x : Fields)
    (wmask tmask : BitVec n) (r : Regs) : Regs :=
  writeX64 x.Rd (Sail.BitVec.zeroExtend
    (result extend inzero (operand n x.Rd r) (operand n x.Rn r) x.immr.toNat x.imms.toNat wmask tmask) 64) r

def footprint (x : Fields) : Footprint :=
  if h : x.Rd.toNat < 31 then [.gpr ⟨x.Rd.toNat, h⟩] else []

noncomputable def execBody (extend inzero : Bool) (x : Fields) : SailM Unit :=
  if wrongFields x then sailThrow (.Error_Undefined ())
  else match masks x with
    | none => sailThrow (.Error_Undefined ())
    | some (wmask, tmask) => execute_aarch64_instrs_integer_bitfield x.Rd.toNat (width x)
        extend inzero x.Rn.toNat x.immr.toNat x.imms.toNat tmask wmask

end IsaWitness.Std.Forms.Bitfield

/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Reversal.ByteLoops

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Reversal.Byte

structure Operands where
  shape : Option Shape
  Rd : BitVec 5
  Rn : BitVec 5

def value (shape : Shape) (Rn : BitVec 5) (r : Regs) : BitVec 64 :=
  match shape with
  | .W16 => (swap .W16 (rd32 Rn r)).setWidth 64
  | .W32 => (swap .W32 (rd32 Rn r)).setWidth 64
  | .X16 => swap .X16 (rd64 Rn r)
  | .X32 => swap .X32 (rd64 Rn r)
  | .X64 => swap .X64 (rd64 Rn r)

def sites : List Nat := [4735, 4736]

noncomputable def body (x : Operands) : SailM Unit :=
  match x.shape with
  | none => sailThrow (.Error_Undefined ())
  | some shape => execute_aarch64_instrs_integer_arithmetic_rev (8 * shape.bytes)
      x.Rd.toNat shape.width x.Rn.toNat

def execProg (x : Operands) : Prog :=
  match x.shape with
  | none => .raise (fun _ => .Error_Undefined ())
  | some shape => GprResult.prog sites x.Rd (value shape x.Rn)

end IsaWitness.Std.Forms.Reversal.Byte

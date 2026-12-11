/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.RangeFold
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Base.Decode.Binding

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Reversal.Bit

structure Operands where
  wide : Bool
  Rd : BitVec 5
  Rn : BitVec 5

def step {w : Nat} (src : BitVec w) (i : Nat) (v : BitVec w) : BitVec w :=
  Sail.BitVec.update v (w - 1 - i) (BitVec.ofBool (src.getLsbD i))

def result (x : Operands) (r : Regs) : BitVec 64 :=
  if x.wide then (rd64 x.Rn r).reverse else (rd32 x.Rn r).reverse.setWidth 64

noncomputable def body (x : Operands) : SailM Unit :=
  execute_aarch64_instrs_integer_arithmetic_rbit x.Rd.toNat (if x.wide then 64 else 32) x.Rn.toNat

def sites : List Nat := [4686]

def execSpec {F : Type} (operands : F → Operands) : BtiStep.ExecSpec F :=
  GprResult.execSpec (fun _ => sites) (fun x => (operands x).Rd) (fun x => result (operands x))
    (by intro x _ _ h; simp only [result, rd64_agree _ h, rd32_agree _ h])

end IsaWitness.Std.Forms.Reversal.Bit

/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Base.Decode.Binding

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Extract

structure Operands where
  sf : BitVec 1
  N : BitVec 1
  lsb : BitVec 6
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5

def wide (x : Operands) : Bool := x.sf == 1#1

def bad (x : Operands) : Bool := (x.N != x.sf) || ((x.sf == 0#1) && x.lsb.getLsbD 5)

def result (x : Operands) (r : Regs) : BitVec 64 :=
  if wide x then (rd64 x.Rn r +++ rd64 x.Rm r).extractLsb' x.lsb.toNat 64
  else ((rd32 x.Rn r +++ rd32 x.Rm r).extractLsb' x.lsb.toNat 32).setWidth 64

noncomputable def body (x : Operands) : SailM Unit :=
  if bad x then sailThrow (.Error_Undefined ())
  else execute_aarch64_instrs_integer_ins_ext_extract_immediate x.Rd.toNat (if wide x then 64 else 32)
    x.lsb.toNat x.Rm.toNat x.Rn.toNat

def execProg (x : Operands) : Prog :=
  if bad x then .raise (fun _ => .Error_Undefined ())
  else GprResult.prog [] x.Rd (result x)

def execSpec {F : Type} (operands : F → Operands) : BtiStep.ExecSpec F where
  prog x := execProg (operands x)
  reads := AddSubShift.readsList
  prog_reads x := by
    unfold execProg
    split
    · exact .raise (fun _ _ _ => rfl)
    · exact (GprResult.execSpec (fun _ => []) (fun x : Operands => x.Rd) result
        (by intro x r r' h; simp only [result, rd64_agree _ h, rd32_agree _ h])).prog_reads (operands x)
  bti_reads := AddSubShift.readsList_bti

end IsaWitness.Std.Forms.Extract

/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64 readsList)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VariableShift

structure Operands where
  wide : Bool
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5

def shift {width : Nat} (kind : ShiftType) (v : BitVec width) (amount : Nat) : BitVec width :=
  match kind with
  | .ShiftType_LSL => v <<< (amount : Int)
  | .ShiftType_LSR => v >>> (amount : Int)
  | .ShiftType_ASR => v.sshiftRight amount
  | .ShiftType_ROR => ROR v amount

def result (kind : ShiftType) (x : Operands) (r : Regs) : BitVec 64 :=
  if x.wide then shift kind (rd64 x.Rn r) ((rd64 x.Rm r).toNat % 64)
  else Sail.BitVec.zeroExtend (shift kind (rd32 x.Rn r) ((rd32 x.Rm r).toNat % 32)) 64

noncomputable def body (kind : ShiftType) (x : Operands) : SailM Unit :=
  execute_aarch64_instrs_integer_shift_variable x.Rd.toNat (if x.wide then 64 else 32)
    x.Rm.toNat x.Rn.toNat kind

def execSpec {F : Type} (kind : ShiftType) (operands : F → Operands) : BtiStep.ExecSpec F :=
  GprResult.execSpec (fun _ => []) (fun x => (operands x).Rd) (fun x => result kind (operands x))
    (by intro x _ _ h; simp only [result, rd64_agree _ h, rd32_agree _ h])

end IsaWitness.Std.Forms.VariableShift

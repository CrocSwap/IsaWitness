/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Forms.AddressRelative.Core.Defs
import all IsaWitness.Std.Forms.AddressRelative.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (writeX64)
set_option autoImplicit false

namespace IsaWitness.Std.Forms.AddressRelative

theorem body_run (page : Bool) (x : Operands) (s : State) :
    body page x s = .ok () { s with regs := writeX64 x.Rd (value page x s.regs) s.regs } := by
  cases page <;>
    simp only [body, execute_aarch64_instrs_integer_arithmetic_address_pc_rel, bind, EStateM.bind, PC_read,
      PreSail.readReg_apply, Register._PC_get, Bool.false_eq_true, ↓reduceIte,
      x_write64_total_spec _ _ _ x.Rd.isLt, writeX64, value]
  all_goals by_cases hd : x.Rd.toNat = 31 <;> simp only [hd, ↓reduceIte] <;> rfl

def execSpec {F : Type} (page : Bool) (operands : F → Operands) : BtiStep.ExecSpec F :=
  GprResult.execSpec (fun _ => []) (fun x => (operands x).Rd) (fun x => value page (operands x))
    (by
      intro x r r' h
      have pc := agree_PC h (by simp [AddSubShift.readsList, BtiStep.btiReads])
      simp only [value, pc])

theorem exec_eq {F : Type} (page : Bool) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body page (operands x)) (execSpec page operands) := by
  intro x s _
  simp only [execSpec, GprResult.execSpec, GprResult.run, BtiStep.bumpsState, List.foldl, body_run]

end IsaWitness.Std.Forms.AddressRelative

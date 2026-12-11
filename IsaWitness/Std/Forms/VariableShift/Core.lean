/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.VariableShift.Core.Defs
import all IsaWitness.Std.Forms.VariableShift.Core.Defs
public import IsaWitness.Std.Kit.GprResult

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64 readsList)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VariableShift

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

private theorem shift_run64 (kind : ShiftType) (rn : BitVec 5) (amount : Nat) (s : State) :
    ShiftReg rn.toNat kind amount 64 s = .ok (shift kind (rd64 rn s.regs) amount) s := by
  cases kind <;>
    simp (config := {decide := true}) only [ShiftReg, shift, bind, EStateM.bind, Functor.map, EStateM.map,
      pure, EStateM.pure, x_read64_total_spec _ _ rn.isLt, castSame, ArmFull.assert,
      Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Int.reduceGT,
      Bool.true_and, ↓reduceIte] <;> rfl

private theorem shift_run32 (kind : ShiftType) (rn : BitVec 5) (amount : Nat) (s : State) :
    ShiftReg rn.toNat kind amount 32 s = .ok (shift kind (rd32 rn s.regs) amount) s := by
  cases kind <;>
    simp (config := {decide := true}) only [ShiftReg, shift, bind, EStateM.bind, Functor.map, EStateM.map,
      pure, EStateM.pure, x_read32_total_spec _ _ rn.isLt, castSame, ArmFull.assert,
      Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Int.reduceGT,
      Bool.true_and, ↓reduceIte] <;> rfl

-- CORE: the register shift masks the amount by the operand width before performing any shift.
theorem body_run (kind : ShiftType) (x : Operands) (s : State) :
    body kind x s = .ok () { s with regs := writeX64 x.Rd (result kind x s.regs) s.regs } := by
  rcases x with ⟨wide, Rd, Rn, Rm⟩
  unfold body
  cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    simp only [execute_aarch64_instrs_integer_shift_variable, bind, EStateM.bind, Functor.map, EStateM.map,
      castSame, x_read64_total_spec _ _ Rm.isLt, x_read32_total_spec _ _ Rm.isLt, shift_run64, shift_run32,
      x_write32_total_spec _ _ _ Rd.isLt, x_write64_total_spec _ _ _ Rd.isLt, result, Bool.false_eq_true,
      ↓reduceIte, rd64, rd32, writeX64]
    split <;> rfl

theorem exec_eq {F : Type} (kind : ShiftType) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body kind (operands x)) (execSpec kind operands) := by
  intro x s _
  simp only [execSpec, GprResult.execSpec, GprResult.run, BtiStep.bumpsState, List.foldl, body_run]

end IsaWitness.Std.Forms.VariableShift

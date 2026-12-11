/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Kit.RealBtiStep
public import IsaWitness.Std.Forms.Multiply.Core
public import IsaWitness.Std.Forms.Divide.Core.Defs
import all IsaWitness.Std.Forms.Divide.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd32 rd64 rd32_agree rd64_agree writeX64)
open IsaWitness.Std.Forms.Multiply (signedOrUnsigned aslInt_eq)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Divide

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: the zero-divisor result and rounded quotient use the same carrier as the model.
theorem body_run (real : Type) [SailReal real] (unsigned : Bool) (x : Operands) (s : State) :
    body real unsigned x s =
      .ok () { BtiStep.bumpsState sites s with regs := writeX64 x.Rd (result real unsigned x s.regs) s.regs } := by
  rcases x with ⟨wide, Rd, Rn, Rm⟩
  unfold body
  cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte]
  case' false => cases hz : IsZero (rd32 Rm s.regs)
  case' true => cases hz : IsZero (rd64 Rm s.regs)
  all_goals
    simp only [execute_aarch64_instrs_integer_arithmetic_div, bind, EStateM.bind, Functor.map, EStateM.map, castSame,
      PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, PreSail.undefined_int_at, PreSail.chooseAt,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      x_read64_total_spec _ _ Rn.isLt, x_read64_total_spec _ _ Rm.isLt,
      x_read32_total_spec _ _ Rn.isLt, x_read32_total_spec _ _ Rm.isLt,
      sites, BtiStep.bumpsState, List.foldl, bumpState, result, quotient, writeX64, hz,
      Bool.false_eq_true, ↓reduceIte]
    simp only [rd32, rd64] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte, EStateM.pure, EStateM.bind,
      aslInt_eq _ _ (by decide : 0 < 32), aslInt_eq _ _ (by decide : 0 < 64), castSame]
  case' false.false | false.true => erw [x_write32_total_spec _ _ _ Rd.isLt]
  case' true.false | true.true => erw [x_write64_total_spec _ _ _ Rd.isLt]
  all_goals
    by_cases hd : Rd.toNat = 31 <;> simp only [hd, ↓reduceIte, rd32, rd64, hz] <;> rfl

def execSpec {F : Type} (unsigned : Bool) (operands : F → Operands) : RealBtiStep.ExecSpec F where
  prog real _ x := GprResult.prog sites (operands x).Rd (result real unsigned (operands x))
  reads := AddSubShift.readsList
  prog_reads real _ x :=
    (GprResult.execSpec (fun _ => sites) (fun y : Operands => y.Rd) (result real unsigned)
      (by intro y _ _ h; simp only [result, rd64_agree _ h, rd32_agree _ h])).prog_reads (operands x)
  bti_reads := AddSubShift.readsList_bti

theorem exec_eq {F : Type} (unsigned : Bool) (operands : F → Operands) :
    RealBtiStep.ExecEq (fun real _ x => body real unsigned (operands x)) (execSpec unsigned operands) := by
  intro real _ x s _
  simp only [execSpec, RealBtiStep.ExecSpec.forCarrier, GprResult.run, body_run]

end IsaWitness.Std.Forms.Divide

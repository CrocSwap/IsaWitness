/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Forms.Multiply.Core
public import IsaWitness.Std.Forms.MultiplySubLong.Core.Defs
import all IsaWitness.Std.Forms.MultiplySubLong.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd32 rd64 rd32_agree rd64_agree writeX64)
open IsaWitness.Std.Forms.Multiply (Operands signedOrUnsigned multiplyAccumulate low64 aslInt_eq)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.MultiplySubLong

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: the long forms widen both multiplicands before subtracting their product from the accumulator.
theorem body_run (unsigned : Bool) (x : Operands) (s : State) :
    body unsigned x s = .ok ()
      { BtiStep.bumpsState sites s with regs := writeX64 x.Rd (result unsigned x s.regs) s.regs } := by
  by_cases hd : x.Rd.toNat = 31 <;>
    simp (config := {decide := true}) only [body, execute_aarch64_instrs_integer_arithmetic_mul_widening_32_64,
      castSame, bind, EStateM.bind, EStateM.map, Functor.map, pure, EStateM.pure, get, getThe, MonadStateOf.get,
      EStateM.get, PreSail.undefined_int_at, PreSail.chooseAt, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, x_read64_total_spec _ _ x.Ra.isLt, x_read32_total_spec _ _ x.Rn.isLt,
      x_read32_total_spec _ _ x.Rm.isLt, x_write64_total_spec _ _ _ x.Rd.isLt,
      aslInt_eq _ _ (by decide : 0 < 32), aslInt_eq _ _ (by decide : 0 < 64),
      sites, BtiStep.bumpsState, List.foldl, bumpState, writeX64, result, multiplyAccumulate, rd64, rd32, low64,
      hd, Bool.false_eq_true, ↓reduceIte] <;>
    first | rfl | (erw [x_write64_total_spec _ _ _ x.Rd.isLt]; simp [hd])

def execSpec {F : Type} (unsigned : Bool) (operands : F → Operands) : BtiStep.ExecSpec F :=
  GprResult.execSpec (fun _ => sites) (fun x => (operands x).Rd) (fun x => result unsigned (operands x))
    (by intro x _ _ h; simp only [result, rd64_agree _ h, rd32_agree _ h])

theorem exec_eq {F : Type} (unsigned : Bool) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body unsigned (operands x)) (execSpec unsigned operands) := by
  intro x s _
  simp only [execSpec, GprResult.execSpec, GprResult.run, body_run]

end IsaWitness.Std.Forms.MultiplySubLong

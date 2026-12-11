/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Forms.LeadingCount.Core.Defs
import all IsaWitness.Std.Forms.LeadingCount.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.LeadingCount

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: the sign or zero count is independent of the frozen model's initial undefined integer.
theorem body_run (sign : Bool) (x : Operands) (s : State) :
    body sign x s = .ok () { BtiStep.bumpsState sites s with regs := writeX64 x.Rd (result sign x s.regs) s.regs } := by
  rcases x with ⟨wide, Rd, Rn⟩
  unfold body
  cases wide <;> cases sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    simp (config := {decide := true}) only [execute_aarch64_instrs_integer_arithmetic_cnt, bind, EStateM.bind,
      Functor.map, EStateM.map, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      PreSail.undefined_int_at, PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      castSame, x_read64_total_spec _ _ Rn.isLt, x_read32_total_spec _ _ Rn.isLt,
      x_write64_total_spec _ _ _ Rd.isLt, x_write32_total_spec _ _ _ Rd.isLt,
      sites, BtiStep.bumpsState, List.foldl, bumpState, result, count, rd64, rd32, writeX64,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hd : Rd.toNat = 31 <;> simp only [hd, ↓reduceIte] <;> rfl

def execSpec {F : Type} (sign : Bool) (operands : F → Operands) : BtiStep.ExecSpec F :=
  GprResult.execSpec (fun _ => sites) (fun x => (operands x).Rd) (fun x => result sign (operands x))
    (by intro x _ _ h; simp only [result, rd64_agree _ h, rd32_agree _ h])

theorem exec_eq {F : Type} (sign : Bool) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body sign (operands x)) (execSpec sign operands) := by
  intro x s _
  simp only [execSpec, GprResult.execSpec, GprResult.run, body_run]

end IsaWitness.Std.Forms.LeadingCount

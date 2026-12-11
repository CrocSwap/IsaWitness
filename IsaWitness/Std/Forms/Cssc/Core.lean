/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Crc.Polynomial
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Forms.Multiply.Core
public import IsaWitness.Std.Forms.Cssc.Core.Defs
import all IsaWitness.Std.Forms.Cssc.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd32 rd64 rd32_agree rd64_agree writeX64)
open IsaWitness.Std.Forms.Multiply (low32 low64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Cssc

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: CSSC uses signed or unsigned comparison before truncation. CTZ retains its bit-reversal draw.
theorem body_run (op : Operation) (x : Operands) (s : State) :
    rawBody op x s = .ok () { BtiStep.bumpsState (sites op) s with regs := writeX64 x.Rd (result op x s.regs) s.regs } := by
  rcases x with ⟨wide, Rd, Rn, Rm⟩
  unfold rawBody
  cases op <;> cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    simp (config := {decide := true}) only [Bool.false_eq_true, ↓reduceIte,
      execute_aarch64_instrs_integer_arithmetic_unary_abs, execute_aarch64_instrs_integer_arithmetic_unary_cnt,
      execute_aarch64_instrs_integer_arithmetic_unary_ctz, execute_aarch64_instrs_integer_arithmetic_max_min_smax_reg,
      execute_aarch64_instrs_integer_arithmetic_max_min_smin_reg, execute_aarch64_instrs_integer_arithmetic_max_min_umax_reg,
      execute_aarch64_instrs_integer_arithmetic_max_min_umin_reg, bind, EStateM.bind, Functor.map, EStateM.map, castSame,
      x_read64_total_spec _ _ Rn.isLt, x_read64_total_spec _ _ Rm.isLt,
      x_read32_total_spec _ _ Rn.isLt, x_read32_total_spec _ _ Rm.isLt, Crc.bitReverse_run,
      x_write64_total_spec _ _ _ Rd.isLt, x_write32_total_spec _ _ _ Rd.isLt,
      sites, BtiStep.bumpsState, List.foldl, writeX64, result, intResult, low32, low64, rd64, rd32]
  all_goals by_cases hd : Rd.toNat = 31 <;> simp only [hd, ↓reduceIte] <;> rfl

def baseSpec {F : Type} (op : Operation) (operands : F → Operands) : BtiStep.ExecSpec F :=
  GprResult.execSpec (fun _ => sites op) (fun x => (operands x).Rd) (fun x => result op (operands x))
    (by intro x _ _ h; simp only [result, rd64_agree _ h, rd32_agree _ h])

def execSpec {F : Type} (op : Operation) (operands : F → Operands) : BtiStep.ExecSpec F :=
  FeatureProgram.wrap .FEAT_CSSC (baseSpec op operands)

theorem exec_eq {F : Type} (op : Operation) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body op (operands x)) (execSpec op operands) :=
  FeatureProgram.exec_eq .FEAT_CSSC (fun x s _ => by
    simp only [baseSpec, GprResult.execSpec, GprResult.run, body_run])

end IsaWitness.Std.Forms.Cssc

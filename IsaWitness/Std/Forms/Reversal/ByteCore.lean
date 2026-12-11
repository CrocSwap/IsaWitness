/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Reversal.ByteLoops
public import IsaWitness.Std.Forms.Reversal.ByteCore.Defs
import all IsaWitness.Std.Forms.Reversal.ByteCore.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Reversal.Byte

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: both undefined draws precede the verified full byte permutation.
theorem execute_run (shape : Shape) (Rd Rn : BitVec 5) (s : State) :
    execute_aarch64_instrs_integer_arithmetic_rev (8 * shape.bytes) Rd.toNat shape.width Rn.toNat s =
      .ok () { BtiStep.bumpsState sites s with regs := writeX64 Rd (value shape Rn s.regs) s.regs } := by
  cases shape <;> simp only [Shape.bytes, Shape.width, Nat.reduceMul]
  all_goals
    simp (config := {decide := true}) only [execute_aarch64_instrs_integer_arithmetic_rev,
      bind, EStateM.bind, Functor.map, EStateM.map, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, castSame,
      x_read64_total_spec _ _ Rn.isLt, x_read32_total_spec _ _ Rn.isLt]
    first
    | have loop := modelLoop_W16
      simp only [bind, EStateM.bind, pure, EStateM.pure] at loop
      erw [loop]
    | have loop := modelLoop_W32
      simp only [bind, EStateM.bind, pure, EStateM.pure] at loop
      erw [loop]
    | have loop := modelLoop_X16
      simp only [bind, EStateM.bind, pure, EStateM.pure] at loop
      erw [loop]
    | have loop := modelLoop_X32
      simp only [bind, EStateM.bind, pure, EStateM.pure] at loop
      erw [loop]
    | have loop := modelLoop_X64
      simp only [bind, EStateM.bind, pure, EStateM.pure] at loop
      erw [loop]
    simp only [sites, BtiStep.bumpsState, List.foldl, bumpState, value, rd64, rd32, writeX64]
  case' W16 | W32 => erw [x_write32_total_spec _ _ _ Rd.isLt]
  case' X16 | X32 | X64 => erw [x_write64_total_spec _ _ _ Rd.isLt]
  all_goals
    simp only [foldSwap_init]
    by_cases hd : Rd.toNat = 31 <;> simp only [hd, ↓reduceIte] <;> rfl

def execSpec {F : Type} (operands : F → Operands) : BtiStep.ExecSpec F where
  prog x := execProg (operands x)
  reads := AddSubShift.readsList
  prog_reads x := by
    unfold execProg
    split
    · exact .raise (fun _ _ _ => rfl)
    · rename_i shape _
      let R := GprResult.execSpec (fun _ => sites) (fun y : Operands => y.Rd) (fun y => value shape y.Rn)
        (by intro y _ _ h; cases shape <;> simp only [value, rd64_agree _ h, rd32_agree _ h] <;> rfl)
      exact R.prog_reads (operands x)
  bti_reads := AddSubShift.readsList_bti

theorem exec_eq {F : Type} (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body (operands x)) (execSpec operands) := by
  intro x s _
  cases hs : (operands x).shape <;>
    simp only [execSpec, body, execProg, hs, GprResult.run, execute_run, Prog.run_raise] <;> rfl

end IsaWitness.Std.Forms.Reversal.Byte

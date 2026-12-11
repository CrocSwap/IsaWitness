/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Multiply.Core.Defs
import all IsaWitness.Std.Forms.Multiply.Core.Defs
public import IsaWitness.Std.Forms.AddSubShift.Core

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree readsList readsList_bti writeX64 set_back set_after)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Multiply

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: pure integer interpretation of each fixed nonzero-width operand.
theorem aslInt_eq {n : Nat} (v : BitVec n) (unsigned : Bool) (hn : 0 < n) (s : State) :
    asl_Int v unsigned s = .ok (signedOrUnsigned unsigned v) s := by
  have h : (n >b 0) = true := decide_eq_true hn
  cases unsigned <;> simp (config := {decide := true}) only [asl_Int, h, signedOrUnsigned,
    ArmFull.assert, PreSail.assert, Sail.BitVec.length, bind, EStateM.bind, pure, EStateM.pure,
    Bool.false_eq_true, ↓reduceIte]

-- CORE: exact state equality for the three multiply shapes, retaining the discarded draws.
theorem body_run (op : Operation) (x : Operands) (s : State) :
    body op x s = .ok () (let next := BtiStep.bumpsState (drawSites op) s
                          { next with regs := writeResult op x s.regs }) := by
  cases op with
  | uniform wide subtract =>
    cases wide <;> cases subtract <;> by_cases hd : x.Rd.toNat = 31 <;>
      simp (config := {decide := true}) only [body,
        execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, castSame, bind, EStateM.bind,
        EStateM.map, Functor.map, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
        PreSail.undefined_int_at, PreSail.chooseAt, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, x_read64_total_spec _ _ x.Rn.isLt, x_read64_total_spec _ _ x.Rm.isLt,
        x_read64_total_spec _ _ x.Ra.isLt, x_read32_total_spec _ _ x.Rn.isLt, x_read32_total_spec _ _ x.Rm.isLt,
        x_read32_total_spec _ _ x.Ra.isLt, x_write64_total_spec _ _ _ x.Rd.isLt,
        x_write32_total_spec _ _ _ x.Rd.isLt, drawSites, BtiStep.bumpsState, List.foldl, bumpState,
        writeResult, writeX64, result, multiplyAccumulate, rd64, rd32, low32, low64,
        hd, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | widening unsigned =>
    by_cases hd : x.Rd.toNat = 31 <;>
      simp (config := {decide := true}) only [body,
        execute_aarch64_instrs_integer_arithmetic_mul_widening_32_64, castSame, bind, EStateM.bind,
        EStateM.map, Functor.map, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
        PreSail.undefined_int_at, PreSail.chooseAt, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, x_read64_total_spec _ _ x.Ra.isLt, x_read32_total_spec _ _ x.Rn.isLt,
        x_read32_total_spec _ _ x.Rm.isLt, x_write64_total_spec _ _ _ x.Rd.isLt,
        aslInt_eq _ _ (by decide : 0 < 32), aslInt_eq _ _ (by decide : 0 < 64),
        drawSites, BtiStep.bumpsState, List.foldl, bumpState, writeResult, writeX64, result,
        multiplyAccumulate, rd64, rd32, low64, hd, Bool.false_eq_true, ↓reduceIte] <;>
      first | rfl | (erw [x_write64_total_spec _ _ _ x.Rd.isLt]; simp [hd])
  | high unsigned =>
    by_cases hd : x.Rd.toNat = 31 <;>
      simp (config := {decide := true}) only [body,
        execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, castSame, bind, EStateM.bind,
        EStateM.map, Functor.map, pure, EStateM.pure, x_read64_total_spec _ _ x.Rn.isLt,
        x_read64_total_spec _ _ x.Rm.isLt, x_write64_total_spec _ _ _ x.Rd.isLt,
        aslInt_eq _ _ (by decide : 0 < 64), drawSites, BtiStep.bumpsState, List.foldl,
        writeResult, writeX64, result, rd64, hd, ↓reduceIte] <;>
      first | rfl | (erw [x_write64_total_spec _ _ _ x.Rd.isLt]; simp [hd])

theorem resultFrames (op : Operation) (x : Operands) : (footprint x).Frames (writeResult op x) := by
  intro r
  unfold footprint writeResult writeX64 Footprint.restore
  by_cases h : x.Rd.toNat < 31
  · have hne : x.Rd.toNat ≠ 31 := by omega
    simp [h, hne, Loc.copy, set_back]
  · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
    simp [he, Loc.copy]

theorem resultAgree (op : Operation) (x : Operands) {r r' : Regs} (h : Agree readsList r r') :
    Agree (footprint x) (writeResult op x r) (writeResult op x r') := by
  intro l hl
  unfold footprint at hl
  split at hl
  · have hne : x.Rd.toNat ≠ 31 := by omega
    simp only [List.mem_singleton] at hl
    subst hl
    have same : result op x r = result op x r' := by
      cases op
      · rename_i wide subtract
        cases wide <;> simp [result, rd64_agree _ h, rd32_agree _ h]
      · simp [result, rd64_agree _ h, rd32_agree _ h]
      · simp only [result, rd64_agree _ h] <;> rfl
    simp [writeResult, writeX64, hne, Loc.copy, same, set_after]
  · simp at hl

def execProg (op : Operation) (x : Operands) : Prog :=
  BtiStep.bumps (drawSites op) <|
    .setRegs (fun _ => writeResult op x) (footprint x) (fun _ => resultFrames op x) .done

def execSpec {F : Type} (op : F → Operation) (operands : F → Operands) : BtiStep.ExecSpec F where
  prog x := execProg (op x) (operands x)
  reads := readsList
  prog_reads x := BtiStep.bumps_reads _ _ <|
    .setRegs (fun _ _ _ _ _ h => resultAgree (op x) (operands x) h) .done
  bti_reads := readsList_bti

theorem exec_eq {F : Type} (op : F → Operation) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body (op x) (operands x)) (execSpec op operands) := by
  intro x s _
  simp only [body_run, execSpec, execProg, BtiStep.run_bumps, Prog.run_setRegs, Prog.run_done,
    BtiStep.bumpsState_regs]

end IsaWitness.Std.Forms.Multiply

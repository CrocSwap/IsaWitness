/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.AddSubCarry.Core.Defs
import all IsaWitness.Std.Forms.AddSubCarry.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (opnd2 setNZCV)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 writeX64 set_back set_after)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.AddSubCarry

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: relate the Sail arithmetic, carry-in and ordered flag writes to the effect program.
theorem body_run (flags sub : Bool) (x : Operands) (s : State) :
    body flags sub x s = .ok () { BtiStep.bumpsState drawSites s with regs := writeResult flags sub x s.regs } := by
  rcases x with ⟨wide, Rd, Rn, Rm⟩
  unfold body
  cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    cases flags <;> cases sub <;> by_cases hd : Rd.toNat = 31 <;>
      simp (config := {decide := true}) only [body, execute_aarch64_instrs_integer_arithmetic_add_sub_carry,
        Bool.false_eq_true, ↓reduceIte, castSame, bind, EStateM.bind, Functor.map, EStateM.map,
        PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
        Sail.Int.toNatChecked, Int.toNatChecked, PreSail.readReg_apply, PreSail.writeReg_apply,
        Register.PSTATE_get, Register.PSTATE_set, x_read64_total_spec _ _ Rn.isLt,
        x_read64_total_spec _ _ Rm.isLt, x_read32_total_spec _ _ Rn.isLt, x_read32_total_spec _ _ Rm.isLt,
        x_write64_total_spec _ _ _ Rd.isLt, x_write32_total_spec _ _ _ Rd.isLt,
        drawSites, BtiStep.bumpsState, List.foldl, bumpState, writeResult, result, rd64, rd32,
        opnd2, setNZCV, writeX64] <;>
      simp only [hd, ↓reduceIte] <;> rfl

theorem resultFrames (flags sub : Bool) (x : Operands) : (footprint flags x).Frames (writeResult flags sub x) := by
  intro r
  unfold footprint writeResult writeX64 Footprint.restore
  by_cases h : x.Rd.toNat < 31
  · have hne : x.Rd.toNat ≠ 31 := by omega
    cases flags <;> simp [h, hne, Loc.copy, setNZCV, set_back]
  · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
    cases flags <;> simp [he, Loc.copy, setNZCV]

theorem resultAgree (sub : Bool) (x : Operands) {r r' : Regs} (h : Agree readsList r r') :
    result sub x r = result sub x r' := by
  have gprs : Agree AddSubShift.readsList r r' := fun l hl => h l (List.mem_cons_of_mem _ hl)
  have same := congrArg (fun p : Regs => p.PSTATE.C) (h .nzcv (by simp [readsList]))
  have carry : r.PSTATE.C = r'.PSTATE.C := same
  simp only [result, AddSubShift.rd64_agree _ gprs, AddSubShift.rd32_agree _ gprs, carry]

theorem writeAgree (flags sub : Bool) (x : Operands) {r r' : Regs} (h : Agree readsList r r') :
    Agree (footprint flags x) (writeResult flags sub x r) (writeResult flags sub x r') := by
  intro l hl
  have hr := resultAgree sub x h
  unfold footprint at hl
  unfold writeResult writeX64
  rw [hr]
  by_cases hd : x.Rd.toNat < 31
  · have hne : x.Rd.toNat ≠ 31 := by omega
    cases flags <;> simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl <;>
      (try rcases hl with rfl | rfl) <;> (try subst hl) <;>
      simp [Loc.copy, hne, setNZCV, Vector.getElem_setIfInBounds, set_after]
  · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
    cases flags <;> simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, List.append_nil] at hl <;>
      (try subst hl) <;> simp [Loc.copy, he, setNZCV]

def execProg (flags sub : Bool) (x : Operands) : Prog :=
  BtiStep.bumps drawSites <|
    .setRegs (fun _ => writeResult flags sub x) (footprint flags x) (fun _ => resultFrames flags sub x) .done

def execSpec {F : Type} (flags sub : Bool) (operands : F → Operands) : BtiStep.ExecSpec F where
  prog x := execProg flags sub (operands x)
  reads := readsList
  prog_reads x := BtiStep.bumps_reads _ _ <|
    .setRegs (fun _ _ _ _ _ h => writeAgree flags sub (operands x) h) .done
  bti_reads l hl := List.mem_cons_of_mem _ (AddSubShift.readsList_bti l hl)

theorem exec_eq {F : Type} (flags sub : Bool) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body flags sub (operands x)) (execSpec flags sub operands) := by
  intro x s _
  simp only [body_run, execSpec, execProg, BtiStep.run_bumps, Prog.run_setRegs, Prog.run_done,
    BtiStep.bumpsState_regs]

end IsaWitness.Std.Forms.AddSubCarry

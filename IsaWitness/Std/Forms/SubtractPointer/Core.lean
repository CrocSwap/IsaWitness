/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Kit.GprResult

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (op64 op64_agree setNZCV readsList readsList_bti)
open IsaWitness.Std.Forms.AddSubShift (writeX64 set_back set_after)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.SubtractPointer

structure Operands where
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5

def stripTag (v : BitVec 64) : BitVec 64 := sign_extend (Sail.BitVec.extractLsb v 55 0) 64

def result (x : Operands) (r : Regs) : BitVec 64 × BitVec 4 :=
  AddWithCarry (stripTag (op64 x.Rn r)) (~~~stripTag (op64 x.Rm r)) 1#1

def writeResult (flags : Bool) (x : Operands) (r : Regs) : Regs :=
  let rr := result x r
  writeX64 x.Rd rr.1 (if flags then setNZCV rr.2 r else r)

def sites (flags : Bool) : List Nat := if flags then [5010, 5011] else [5008, 5009]

noncomputable def rawBody (flags : Bool) (x : Operands) : SailM Unit :=
  if flags then
    execute_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags x.Rd.toNat x.Rm.toNat x.Rn.toNat true
  else execute_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress x.Rd.toNat x.Rm.toNat x.Rn.toNat false

private theorem readSource (src : BitVec 5) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    (if src.toNat == 31 then SP_read () else X_read src.toNat 64) s = .ok (op64 src s.regs) s := by
  by_cases h : src.toNat < 31
  · have hb : (src.toNat == 31) = false := by simp; omega
    simp [hb, op64, h, x_read64_spec _ _ h]
  · have hb : (src.toNat == 31) = true := by have := src.isLt; simp; omega
    simp [hb, op64, h, sp_read_el0, el0]

-- CORE: both operands sign-extend bit 55. The destination uses the register-31 discard rule.
theorem body_run (flags : Bool) (x : Operands) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    rawBody flags x s =
      .ok () { BtiStep.bumpsState (sites flags) s with regs := writeResult flags x s.regs } := by
  cases flags <;>
    simp only [rawBody, Bool.false_eq_true, ↓reduceIte,
      execute_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress,
      execute_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags, bind, EStateM.bind,
      readSource _ _ el0, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE_get, Register.PSTATE_set,
      x_write64_total_spec _ _ _ x.Rd.isLt, sites, BtiStep.bumpsState, List.foldl, bumpState, writeResult,
      writeX64, result, stripTag, setNZCV]
  all_goals by_cases hd : x.Rd.toNat = 31 <;> simp only [hd, ↓reduceIte] <;> rfl

def footprint (flags : Bool) (x : Operands) : Footprint :=
  (if flags then [.nzcv] else []) ++ GprResult.footprint x.Rd

theorem frames (flags : Bool) (x : Operands) : (footprint flags x).Frames (writeResult flags x) := by
  intro r
  unfold footprint GprResult.footprint writeResult writeX64 Footprint.restore
  by_cases h : x.Rd.toNat < 31
  · have hne : x.Rd.toNat ≠ 31 := by omega
    cases flags <;> simp [h, hne, Loc.copy, setNZCV, set_back]
  · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
    cases flags <;> simp [he, Loc.copy, setNZCV]

theorem writeAgree (flags : Bool) (x : Operands) {r r' : Regs} (h : Agree readsList r r') :
    Agree (footprint flags x) (writeResult flags x r) (writeResult flags x r') := by
  intro l hl
  have hr : result x r = result x r' := by
    simp only [result, op64_agree _ h]
  unfold footprint GprResult.footprint at hl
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

def baseSpec {F : Type} (flags : Bool) (operands : F → Operands) : BtiStep.ExecSpec F where
  prog x := BtiStep.bumps (sites flags) <| .setRegs (fun _ => writeResult flags (operands x))
    (footprint flags (operands x)) (fun _ => frames flags (operands x)) .done
  reads := readsList
  prog_reads x := BtiStep.bumps_reads _ _ <| .setRegs (fun _ _ _ _ _ h => writeAgree flags (operands x) h) .done
  bti_reads := readsList_bti

noncomputable def body (flags : Bool) : Operands → SailM Unit := FeatureProgram.body .FEAT_MTE (rawBody flags)

def execSpec {F : Type} (flags : Bool) (operands : F → Operands) : BtiStep.ExecSpec F :=
  FeatureProgram.wrap .FEAT_MTE (baseSpec flags operands)

theorem exec_eq {F : Type} (flags : Bool) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body flags (operands x)) (execSpec flags operands) :=
  FeatureProgram.exec_eq .FEAT_MTE (fun x s el0 => by
    simp only [baseSpec, Prog.run_setRegs, Prog.run_done, BtiStep.run_bumps, BtiStep.bumpsState_regs,
      body_run _ _ _ el0])

end IsaWitness.Std.Forms.SubtractPointer

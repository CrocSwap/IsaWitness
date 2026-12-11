/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.LogicalImm.Core.Defs
import all IsaWitness.Std.Forms.LogicalImm.Core.Defs
public import IsaWitness.Std.Base.Decode.BitMasks
public import IsaWitness.Std.Forms.MaskImmediate.Encoding
public import IsaWitness.Std.Kit.GuardedBtiStep
public import IsaWitness.Std.Forms.AddSubShift.Core

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (bit1_cases setNZCV writeDst dstFootprint setIf_eq)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree readsList readsList_bti)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.LogicalImm

open IsaWitness.Std.Forms.MaskImmediate (Fields)

theorem widthCases (x : Fields) : width x = 64 ∨ width x = 32 := by
  unfold width
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem widthOfLegal (x : Fields) (h : wrongWidth x = false) :
    width x = 64 ∨ (width x = 32 ∧ x.N = 0#1) := by
  rcases bit1_cases x.sf with hsf | hsf
  · exact Or.inr ⟨by simp [width, hsf], by simpa [wrongWidth, hsf] using h⟩
  · exact Or.inl (by simp [width, hsf])

private theorem sameCast {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: register effects of logical immediate, including SP for a non-flag destination 31.
theorem execute_eq {n : Nat} (size : n = 64 ∨ n = 32) (op : LogicalOp) (setFlags : Bool)
    (dst src : BitVec 5) (mask : BitVec n) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    execute_aarch64_instrs_integer_logical_immediate dst.toNat n mask src.toNat op setFlags s =
      .ok () (let bumped := bumpState 3943 s
              { bumped with regs := resultRegs op setFlags dst src mask s.regs }) := by
  rcases size with rfl | rfl
  all_goals
    delta execute_aarch64_instrs_integer_logical_immediate
    cases op <;> cases setFlags <;> by_cases hd : dst.toNat < 31
    all_goals
      have h31 : (dst.toNat == 31) = !decide (dst.toNat < 31) := by
        cases h : decide (dst.toNat < 31) <;> simp_all <;> omega
      simp (config := {decide := true}) only [bind, EStateM.bind, Functor.map, EStateM.map, PreSail.occLabel,
        modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.chooseAt,
        pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, Sail.Int.toNatChecked,
        Int.toNatChecked, sameCast, resultRegs, operand, applyOp, flags, hd, h31, decide_true, decide_false,
        Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
        x_read64_total_spec _ _ src.isLt, x_read32_total_spec _ _ src.isLt,
        x_write64_total_spec _ _ _ dst.isLt, x_write32_total_spec _ _ _ dst.isLt,
        PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE_get, Register.PSTATE_set, setNZCV,
        sp_set_el0, el0, writeDst, rd64, rd32, setIf_eq, bumpState] <;>
        first
        | rfl
        | have h : dst.toNat = 31 := by omega
          simp only [h, ↓reduceIte] <;> rfl
        | have h : dst.toNat ≠ 31 := by omega
          simp only [h, ↓reduceIte] <;> rfl

theorem resultFrames {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5) (mask : BitVec n) :
    (resultFootprint setFlags dst).Frames (resultRegs op setFlags dst src mask) := by
  intro r
  unfold resultFootprint dstFootprint resultRegs writeDst Footprint.restore
  cases setFlags <;> by_cases h : dst.toNat < 31 <;> simp [h, Loc.copy, setNZCV]

theorem resultAgree {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5) (mask : BitVec n)
    {r r' : Regs} (h : Agree readsList r r') :
    Agree (resultFootprint setFlags dst) (resultRegs op setFlags dst src mask r)
      (resultRegs op setFlags dst src mask r') := by
  intro l hl
  have operands : operand n src r = operand n src r' := by simp [operand, rd64_agree _ h, rd32_agree _ h]
  unfold resultFootprint dstFootprint at hl
  unfold resultRegs writeDst
  rw [operands]
  cases setFlags <;> by_cases hd : dst.toNat < 31 <;>
    simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at hl <;>
    (try rcases hl with rfl | rfl) <;> (try subst hl) <;> simp [Loc.copy, hd, setNZCV]

def execProg (op : LogicalOp) (setFlags : Bool) (x : Fields) : Prog :=
  if wrongWidth x then .raise (fun _ => .Error_Undefined ())
  else match masks x with
    | none => .raise (fun _ => .Error_Undefined ())
    | some (wmask, _) => .bump 3943 <|
        .setRegs (fun _ => resultRegs op setFlags x.Rd x.Rn wmask) (resultFootprint setFlags x.Rd)
          (fun _ => resultFrames op setFlags x.Rd x.Rn wmask) .done

def execSpec (op : LogicalOp) (setFlags : Bool) : BtiStep.ExecSpec Fields where
  prog := execProg op setFlags
  reads := readsList
  prog_reads := by
    intro x
    unfold execProg
    split
    · exact .raise (fun _ _ _ => rfl)
    split
    · exact .raise (fun _ _ _ => rfl)
    · exact .bump <| .setRegs (fun _ _ _ _ _ h => resultAgree op setFlags _ _ _ h) .done
  bti_reads := readsList_bti

theorem exec_eq (op : LogicalOp) (setFlags : Bool) : BtiStep.ExecEq (execBody op setFlags) (execSpec op setFlags) := by
  intro x s el0
  change execBody op setFlags x s = (execProg op setFlags x).run s
  by_cases bad : wrongWidth x = true
  · simp only [execBody, execProg, bad, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]; rfl
  · cases hm : masks x with
    | none => simp only [execBody, execProg, bad, Bool.false_eq_true, ↓reduceIte, hm, Prog.run_raise]; rfl
    | some pair =>
      obtain ⟨wmask, tmask⟩ := pair
      simp only [execBody, execProg, bad, Bool.false_eq_true, ↓reduceIte, hm, Prog.run_bump, Prog.run_setRegs, Prog.run_done,
        execute_eq (widthCases x) op setFlags _ _ _ s el0]
      rfl

end IsaWitness.Std.Forms.LogicalImm

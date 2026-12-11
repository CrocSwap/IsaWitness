/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Conditional.Common
public import IsaWitness.Std.Forms.Conditional.Core.Defs
import all IsaWitness.Std.Forms.Conditional.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (opnd2 cin setNZCV)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 writeX64 set_back set_after)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Conditional

theorem update_frames (op : Operation) (taken : Bool) (x : Operands) :
    (footprint op x).Frames (update op taken x) := by
  intro r
  cases op
  · by_cases hd : x.Rd.toNat < 31
    · have hne : x.Rd.toNat ≠ 31 := by omega
      simp [footprint, update, Footprint.restore, writeX64, hd, hne, Loc.copy, set_back]
    · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
      simp [footprint, update, Footprint.restore, writeX64, hd, he]
  · simp [footprint, update, Footprint.restore, Loc.copy, setNZCV]
  · simp [footprint, update, Footprint.restore, Loc.copy, setNZCV]

theorem update_agree (op : Operation) (taken : Bool) (x : Operands) {r r' : Regs} (h : Agree readsList r r') :
    Agree (footprint op x) (update op taken x r) (update op taken x r') := by
  intro l hl
  have gprs := gprReads h
  cases op
  · simp only [footprint] at hl
    split at hl
    · rename_i hd
      have hne : x.Rd.toNat ≠ 31 := by omega
      simp only [List.mem_singleton] at hl
      subst l
      simp [update, Loc.copy, writeX64, hne, selectValue, AddSubShift.rd64_agree _ gprs,
        AddSubShift.rd32_agree _ gprs, set_after]
    · simp at hl
  all_goals
    simp only [footprint, List.mem_singleton] at hl
    subst l
    simp [update, Loc.copy, setNZCV, compareValue, AddSubShift.rd64_agree _ gprs,
      AddSubShift.rd32_agree _ gprs]

def branchProg (op : Operation) (taken : Bool) (x : Operands) : Prog :=
  .setRegs (fun _ => update op taken x) (footprint op x) (fun _ => update_frames op taken x) (sampleProg taken)

def execProg (op : Operation) (x : Operands) : Prog :=
  BtiStep.bumps (drawSites op) <|
    .test (fun s => holds x.condition s.regs.PSTATE) (branchProg op true x) (branchProg op false x)

def execSpec {F : Type} (op : Operation) (operands : F → Operands) : BtiStep.ExecSpec F where
  prog x := execProg op (operands x)
  reads := readsList
  prog_reads x := BtiStep.bumps_reads _ _ <| .test (fun _ _ h => holds_agree h _)
    (.setRegs (fun _ _ _ _ _ h => update_agree op true (operands x) h) (sample_reads true))
    (.setRegs (fun _ _ _ _ _ h => update_agree op false (operands x) h) (sample_reads false))
  bti_reads := readsList_bti

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: the two branches preserve both draw order and the model's conditional SPE update.
theorem body_run (op : Operation) (x : Operands) (s : State) : body op x s = (execProg op x).run s := by
  rcases x with ⟨wide, cond, Rn, rhs, Rd, fallback⟩
  cases op
  case select inc inv =>
    unfold body execProg branchProg sampleProg
    cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      simp (config := {decide := true}) only [execute_aarch64_instrs_integer_conditional_select,
        bind, EStateM.bind, Functor.map, EStateM.map, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure,
        get, getThe, MonadStateOf.get, EStateM.get, Sail.Int.toNatChecked, Int.toNatChecked, castSame,
        condition_run, PreSail.readReg_apply, record_run,
        x_read64_total_spec _ _ Rn.isLt, x_read64_total_spec _ _ rhs.isLt,
        x_read32_total_spec _ _ Rn.isLt, x_read32_total_spec _ _ rhs.isLt,
        drawSites, BtiStep.run_bumps, BtiStep.bumpsState, List.foldl, bumpState, Prog.run_test, Prog.run_setRegs,
        Prog.run_done]
      cases hc : holds cond s.regs.PSTATE <;>
        simp (config := {decide := true}) only [hc, Bool.false_eq_true, ↓reduceIte,
          EStateM.bind, EStateM.map, EStateM.pure, castSame,
          x_read64_total_spec _ _ Rn.isLt, x_read64_total_spec _ _ rhs.isLt,
          x_read32_total_spec _ _ Rn.isLt, x_read32_total_spec _ _ rhs.isLt,
          x_write64_total_spec _ _ _ Rd.isLt, x_write32_total_spec _ _ _ Rd.isLt,
          update, selectValue, alter, opnd2, rd64, rd32, writeX64]
      all_goals
        by_cases hd : Rd.toNat = 31 <;>
          cases hp : s.regs.bank_Bool .SPESampleInFlight <;>
          simp only [hd, ↓reduceIte, Register.SPESampleInFlight, Regs.ref_Bool, hp,
            Bool.false_eq_true, record_run, EStateM.pure] <;> rfl
  all_goals
    unfold body execProg branchProg sampleProg
    cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      rename_i sub
      cases sub <;> cases hc : holds cond s.regs.PSTATE <;>
        simp (config := {decide := true}) only [execute_aarch64_instrs_integer_conditional_compare_register,
          execute_aarch64_instrs_integer_conditional_compare_immediate, condition_run, bind, EStateM.bind,
          Functor.map, EStateM.map, pure, EStateM.pure, PreSail.readReg_apply, PreSail.writeReg_apply,
          Register.PSTATE_get, Register.PSTATE_set, castSame,
          x_read64_total_spec _ _ Rn.isLt, x_read64_total_spec _ _ rhs.isLt,
          x_read32_total_spec _ _ Rn.isLt, x_read32_total_spec _ _ rhs.isLt, record_run,
          drawSites, BtiStep.run_bumps, BtiStep.bumpsState, List.foldl, bumpState,
          Prog.run_test, Prog.run_setRegs, Prog.run_done,
          hc, Bool.false_eq_true, ↓reduceIte, update, compareValue, opnd2, cin, rd64, rd32, setNZCV]
      all_goals
        cases hp : s.regs.bank_Bool .SPESampleInFlight <;>
          simp only [Register.SPESampleInFlight, Regs.ref_Bool, hp, Bool.false_eq_true, ↓reduceIte,
            record_run, EStateM.pure] <;> rfl

theorem exec_eq {F : Type} (op : Operation) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body op (operands x)) (execSpec op operands) := fun x s _ => body_run op (operands x) s

end IsaWitness.Std.Forms.Conditional

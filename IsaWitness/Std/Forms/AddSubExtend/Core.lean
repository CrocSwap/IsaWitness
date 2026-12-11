/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.AddSubExtend.Extend
public import IsaWitness.Std.Forms.AddSubExtend.Core.Defs
import all IsaWitness.Std.Forms.AddSubExtend.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (op64 op32 op64_agree opnd2 cin setNZCV writeDst dstFootprint readsList readsList_bti)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.AddSubExtend

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

private theorem lo32 (v : BitVec 64) : Sail.BitVec.extractLsb v 31 0 = v.setWidth 32 := by
  unfold Sail.BitVec.extractLsb BitVec.extractLsb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', hi]

private theorem lo64 (v : BitVec 64) : Sail.BitVec.extractLsb v 63 0 = v := by
  unfold Sail.BitVec.extractLsb BitVec.extractLsb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', hi]

private theorem readOp64 (rn : BitVec 5) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    (if rn.toNat == 31 then (do
      let v ← SP_read ()
      pure (Sail.BitVec.castWidth (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked ((64 : Nat) - 1 : Int)) 0)))
    else Sail.BitVec.castWidth <$> X_read rn.toNat 64 : SailM (BitVec 64)) s = .ok (op64 rn s.regs) s := by
  by_cases hn : rn.toNat < 31
  · have h : (rn.toNat == 31) = false := by simp; omega
    simp [h, op64, hn, x_read64_spec _ _ hn, castSame, EStateM.map, Functor.map]
  · have hu := rn.isLt
    have h : (rn.toNat == 31) = true := by simp; omega
    simp [h, op64, hn, sp_read_el0, el0, lo64, bind, EStateM.bind, pure, EStateM.pure,
      Sail.Int.toNatChecked, Int.toNatChecked, castSame]

private theorem readOp32 (rn : BitVec 5) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    (if rn.toNat == 31 then (do
      let v ← SP_read ()
      pure (Sail.BitVec.castWidth (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked ((32 : Nat) - 1 : Int)) 0)))
    else Sail.BitVec.castWidth <$> X_read rn.toNat 32 : SailM (BitVec 32)) s = .ok (op32 rn s.regs) s := by
  by_cases hn : rn.toNat < 31
  · have h : (rn.toNat == 31) = false := by simp; omega
    simp [h, op32, op64, hn, x_read32_spec _ _ hn, castSame, EStateM.map, Functor.map]
    rfl
  · have hu := rn.isLt
    have h : (rn.toNat == 31) = true := by simp; omega
    simp [h, op32, op64, hn, sp_read_el0, el0, lo32, bind, EStateM.bind, pure, EStateM.pure,
      Sail.Int.toNatChecked, Int.toNatChecked, castSame]

-- CORE: SP is read or written only for register 31 in the model's applicable operand position.
theorem execute_run (flags sub : Bool) (x : Operands) (s : State) (ha : x.shift.toNat ≤ 4)
    (el0 : s.regs.PSTATE.EL = 0#2) :
    execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg x.Rd.toNat (if x.wide then 64 else 32)
        (kind x.option) x.Rm.toNat x.Rn.toNat flags x.shift.toNat sub s =
      .ok () { BtiStep.bumpsState sites s with regs := writeResult flags sub x s.regs } := by
  rcases x with ⟨wide, Rd, Rn, Rm, opt, amt⟩
  have h32 (st : State) := extendReg_run 32 (kind opt) amt.toNat Rm (rd32 Rm st.regs) st
    (by decide) ha (x_read32_total_spec _ _ Rm.isLt)
  have h64 (st : State) := extendReg_run 64 (kind opt) amt.toNat Rm (rd64 Rm st.regs) st
    (by decide) ha (x_read64_total_spec _ _ Rm.isLt)
  cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    simp only [execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, bind, EStateM.bind,
      Functor.map, EStateM.map, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get,
      EStateM.get, castSame]
    first
    | erw [readOp32 Rn (bumpState 3928 s) el0]
    | erw [readOp64 Rn (bumpState 3928 s) el0]
    cases flags <;> cases sub <;> by_cases hd : Rd.toNat < 31
    all_goals
      have hd' : (Rd.toNat == 31) = !decide (Rd.toNat < 31) := by
        have := Rd.isLt
        cases h : decide (Rd.toNat < 31) <;> simp_all <;> omega
      simp only [h32, h64, castSame, hd', hd, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
        EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE_get, Register.PSTATE_set,
        x_write32_total_spec _ _ _ Rd.isLt, x_write64_total_spec _ _ _ Rd.isLt, sp_set_el0, el0,
        writeResult, result, setNZCV, writeDst, opnd2, cin, AddSubImm.ze64,
        extendSites, sites, BtiStep.bumpsState, List.foldl, bumpState, pure, EStateM.pure]
      first
      | rfl
      | have he : Rd.toNat = 31 := by have := Rd.isLt; omega
        simp only [he, ↓reduceIte, ↓reduceDIte] <;> rfl
      | have hn : Rd.toNat ≠ 31 := by omega
        simp only [hn, hd, ↓reduceIte, ↓reduceDIte, AddSubImm.setIf_eq _ _ _ hd] <;> rfl

theorem frames (flags sub : Bool) (x : Operands) : (footprint flags x).Frames (writeResult flags sub x) := by
  intro r
  unfold footprint dstFootprint writeResult writeDst Footprint.restore
  cases flags <;> by_cases h : x.Rd.toNat < 31 <;> simp [h, Loc.copy, setNZCV]

theorem writeAgree (flags sub : Bool) (x : Operands) {r r' : Regs} (h : Agree readsList r r') :
    Agree (footprint flags x) (writeResult flags sub x r) (writeResult flags sub x r') := by
  have regs : Agree AddSubShift.readsList r r' := by
    intro l hl
    apply h
    rcases List.mem_append.mp hl with hg | hb
    · exact List.mem_append_left _ hg
    · simp only [BtiStep.btiReads, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readsList]
  have hr : result sub x r = result sub x r' := by
    simp only [result, op32, op64_agree _ h, AddSubShift.rd64_agree _ regs, AddSubShift.rd32_agree _ regs]
  intro l hl
  unfold footprint dstFootprint at hl
  unfold writeResult writeDst
  rw [hr]
  cases flags <;> by_cases hd : x.Rd.toNat < 31 <;>
    simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    (try rcases hl with rfl | rfl) <;> (try subst hl) <;> simp [Loc.copy, hd, setNZCV]

def execProg (flags sub : Bool) (x : Operands) : Prog :=
  if bad x then .raise (fun _ => .Error_Undefined ())
  else BtiStep.bumps sites <| .setRegs (fun _ => writeResult flags sub x)
    (footprint flags x) (fun _ => frames flags sub x) .done

def execSpec {F : Type} (flags sub : Bool) (operands : F → Operands) : BtiStep.ExecSpec F where
  prog x := execProg flags sub (operands x)
  reads := readsList
  prog_reads x := by
    unfold execProg
    split
    · exact .raise (fun _ _ _ => rfl)
    · exact BtiStep.bumps_reads _ _ <| .setRegs (fun _ _ _ _ _ h => writeAgree flags sub (operands x) h) .done
  bti_reads := readsList_bti

theorem exec_eq {F : Type} (flags sub : Bool) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body flags sub (operands x)) (execSpec flags sub operands) := by
  intro x s el0
  by_cases hb : bad (operands x) = true
  · simp only [execSpec, execProg, body, hb, ↓reduceIte, Prog.run_raise]
    rfl
  · have ha : (operands x).shift.toNat ≤ 4 := by
      unfold bad at hb
      have h : ¬ ((operands x).shift.toNat : Int) > 4 := fun hp => hb (decide_eq_true hp)
      omega
    simp only [execSpec, execProg, body, hb, Bool.false_eq_true, ↓reduceIte, BtiStep.run_bumps, Prog.run_setRegs, Prog.run_done,
      BtiStep.bumpsState_regs, execute_run flags sub (operands x) s ha el0]

end IsaWitness.Std.Forms.AddSubExtend

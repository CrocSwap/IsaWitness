/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
public import IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Base.Regs.GPR
public import IsaWitness.Std.Base.Regs.SP

@[expose] public section

/-!
# ADD, ADDS, SUB, SUBS (immediate): the family core

The four forms share one decode shape and one execute function, `execute_..._add_sub_immediate d datasize imm n
setflags sub_op`. They differ only in `S` (setflags), `op` (sub_op), the decode draw label and the SEE index.
This module proves everything once, for every `S` and `op`:
* `execG64`, `execG32`: the execute function at EL0, for both widths;
* the effect program (`execProg`), its frames and read footprint, packaged as `execSpec S op`.
The step, cases, satisfiability, coverage and read obligations are `Kit/BtiStep`'s. A form module supplies the
encoding, the binding of its words to its decode function, and its decode equation.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
set_option autoImplicit false
namespace IsaWitness.Std.Forms.AddSubImm

theorem setIf_eq (v : Vector (BitVec 64) 31) (i : Nat) (x : BitVec 64) (h : i < 31) :
    v.setIfInBounds i x = v.set i x h := by
  simp [Vector.setIfInBounds, Vector.set, Array.setIfInBounds, h]

theorem execG64 (Rd Rn : BitVec 5) (imm : BitVec 64) (setflags sub : Bool) (s : State)
    (el0 : s.regs.PSTATE.EL = 0#2) :
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd.toNat 64 imm Rn.toNat setflags sub s =
      .ok () (let s3 := bump3 s
              let rr := AddWithCarry (op64 Rn s.regs) (opnd2 sub imm) (cin sub)
              let r1 := if setflags then setNZCV rr.2 s3.regs else s3.regs
              { s3 with regs := writeDst setflags Rd rr.1 r1 }) := by
  delta execute_aarch64_instrs_integer_arithmetic_add_sub_immediate
  simp (config := {decide := true}) only [bind, EStateM.bind, Functor.map, EStateM.map, PreSail.occLabel, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure,
    get, getThe, MonadStateOf.get, EStateM.get, Sail.Int.toNatChecked, Int.toNatChecked, ↓reduceIte, ite_false,
    ite_true]
  have cw : ∀ v : BitVec 64, (BitVec.castWidth v : BitVec 64) = v := by
    intro v; simp only [BitVec.castWidth, ↓reduceDIte, dite_true]
  have ex : ∀ v : BitVec 64,
      (BitVec.castWidth (Sail.BitVec.extractLsb v (if 0 ≤ (↑(64 : Nat) : Int) - 1 then ((↑(64 : Nat) : Int) - 1).toNat
        else panicWithPosWithDecl "Sail.Common" "Sail.Int.toNatChecked" 20 29 "Sail.Int.toNatChecked: negative integer") 0)
        : BitVec 64) = v := by
    intro v
    simp (config := {decide := true}) [BitVec.castWidth, Sail.BitVec.extractLsb]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_extractLsb]
    omega
  have hd32 : Rd.toNat < 32 := Rd.isLt
  by_cases hn : Rn.toNat < 31
  · have hn' : (Rn.toNat == 31) = false := by simp; omega
    simp only [hn', Bool.false_eq_true, ↓reduceIte, EStateM.map, x_read64_spec _ _ hn, cw]
    cases setflags <;> cases sub <;> by_cases hd : Rd.toNat < 31
    all_goals
      have hd' : (Rd.toNat == 31) = !decide (Rd.toNat < 31) := by
        cases h : decide (Rd.toNat < 31) <;> simp_all <;> omega
      simp only [hd', hd, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, EStateM.bind,
        PreSail.readReg_apply, PreSail.writeReg_apply, x_write64_total_spec _ _ _ hd32, sp_set_el0, el0]
      first
      | (have h31 : Rd.toNat = 31 := by omega
         simp only [h31, ↓reduceIte, writeDst, hd, ↓reduceDIte, op64, hn, opnd2, cin, setNZCV, bump3,
           Bool.false_eq_true, dite_false, Register.PSTATE_get, Register.PSTATE_set]
         rfl)
      | (have h31 : Rd.toNat ≠ 31 := by omega
         simp only [h31, ↓reduceIte, writeDst, hd, ↓reduceDIte, op64, hn, opnd2, cin, setNZCV, bump3,
           Bool.false_eq_true, setIf_eq _ _ _ hd, Register.PSTATE_get, Register.PSTATE_set]
         rfl)
  · have hn' : (Rn.toNat == 31) = true := by simp; omega
    simp only [hn', ↓reduceIte, EStateM.bind, sp_read_el0, el0, EStateM.pure, ex, cw]
    cases setflags <;> cases sub <;> by_cases hd : Rd.toNat < 31
    all_goals
      have hd' : (Rd.toNat == 31) = !decide (Rd.toNat < 31) := by
        cases h : decide (Rd.toNat < 31) <;> simp_all <;> omega
      simp only [hd', hd, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, EStateM.bind,
        PreSail.readReg_apply, PreSail.writeReg_apply, x_write64_total_spec _ _ _ hd32, sp_set_el0, el0]
      first
      | (have h31 : Rd.toNat = 31 := by omega
         simp only [h31, ↓reduceIte, writeDst, hd, ↓reduceDIte, op64, hn, opnd2, cin, setNZCV, bump3,
           Bool.false_eq_true, dite_false, Register.PSTATE_get, Register.PSTATE_set]
         rfl)
      | (have h31 : Rd.toNat ≠ 31 := by omega
         simp only [h31, ↓reduceIte, writeDst, hd, ↓reduceDIte, op64, hn, opnd2, cin, setNZCV, bump3,
           Bool.false_eq_true, setIf_eq _ _ _ hd, Register.PSTATE_get, Register.PSTATE_set]
         rfl)


theorem execG32 (Rd Rn : BitVec 5) (imm : BitVec 32) (setflags sub : Bool) (s : State)
    (el0 : s.regs.PSTATE.EL = 0#2) :
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd.toNat 32 imm Rn.toNat setflags sub s =
      .ok () (let s3 := bump3 s
              let rr := AddWithCarry (op32 Rn s.regs) (opnd2 sub imm) (cin sub)
              let r1 := if setflags then setNZCV rr.2 s3.regs else s3.regs
              { s3 with regs := writeDst setflags Rd (Sail.BitVec.zeroExtend rr.1 64) r1 }) := by
  delta execute_aarch64_instrs_integer_arithmetic_add_sub_immediate
  simp (config := {decide := true}) only [bind, EStateM.bind, Functor.map, EStateM.map, PreSail.occLabel, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure,
    get, getThe, MonadStateOf.get, EStateM.get, Sail.Int.toNatChecked, Int.toNatChecked, ↓reduceIte, ite_false,
    ite_true]
  have tr : ∀ v : BitVec 64, BitVec.extractLsb 31 0 v = BitVec.setWidth 32 v := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb, BitVec.getLsbD_setWidth, hi]; try omega
  have cw : ∀ {n : Nat} (v : BitVec n), (BitVec.castWidth v : BitVec n) = v := by
    intro n v; simp only [BitVec.castWidth, ↓reduceDIte, dite_true]
  have hd32 : Rd.toNat < 32 := Rd.isLt
  by_cases hn : Rn.toNat < 31
  · have hn' : (Rn.toNat == 31) = false := by simp; omega
    simp only [hn', Bool.false_eq_true, ↓reduceIte, EStateM.map, x_read32_spec _ _ hn, cw, tr]
    cases setflags <;> cases sub <;> by_cases hd : Rd.toNat < 31
    all_goals
      have hd' : (Rd.toNat == 31) = !decide (Rd.toNat < 31) := by
        cases h : decide (Rd.toNat < 31) <;> simp_all <;> omega
      simp only [hd', hd, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, EStateM.bind,
        PreSail.readReg_apply, PreSail.writeReg_apply, x_write32_total_spec _ _ _ hd32, sp_set_el0, el0]
      first
      | (have h31 : Rd.toNat = 31 := by omega
         simp only [h31, ↓reduceIte, writeDst, hd, ↓reduceDIte, op32, op64, hn, opnd2, cin, setNZCV, bump3,
           Bool.false_eq_true, dite_false, Register.PSTATE_get, Register.PSTATE_set]
         rfl)
      | (have h31 : Rd.toNat ≠ 31 := by omega
         simp only [h31, ↓reduceIte, writeDst, hd, ↓reduceDIte, op32, op64, hn, opnd2, cin, setNZCV, bump3,
           Bool.false_eq_true, setIf_eq _ _ _ hd, Register.PSTATE_get, Register.PSTATE_set]
         rfl)
  · have hn' : (Rn.toNat == 31) = true := by simp; omega
    simp only [hn', ↓reduceIte, EStateM.bind, sp_read_el0, el0, EStateM.pure, cw, tr]
    simp (config := {decide := true}) only [Sail.BitVec.extractLsb, Int.reduceSub, Int.reduceLE, ↓reduceIte,
      Int.reduceToNat, tr, cw]
    cases setflags <;> cases sub <;> by_cases hd : Rd.toNat < 31
    all_goals
      have hd' : (Rd.toNat == 31) = !decide (Rd.toNat < 31) := by
        cases h : decide (Rd.toNat < 31) <;> simp_all <;> omega
      simp only [hd', hd, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, EStateM.bind,
        PreSail.readReg_apply, PreSail.writeReg_apply, x_write32_total_spec _ _ _ hd32, sp_set_el0, el0]
      first
      | (have h31 : Rd.toNat = 31 := by omega
         simp only [h31, ↓reduceIte, writeDst, hd, ↓reduceDIte, op32, op64, hn, opnd2, cin, setNZCV, bump3,
           Bool.false_eq_true, dite_false, Register.PSTATE_get, Register.PSTATE_set]
         rfl)
      | (have h31 : Rd.toNat ≠ 31 := by omega
         simp only [h31, ↓reduceIte, writeDst, hd, ↓reduceDIte, op32, op64, hn, opnd2, cin, setNZCV, bump3,
           Bool.false_eq_true, setIf_eq _ _ _ hd, Register.PSTATE_get, Register.PSTATE_set]
         rfl)


theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  rcases b with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> simp [BitVec.ofNat]

theorem word_split (w : BitVec 32) :
    w = (((((w.extractLsb' 31 1 +++ w.extractLsb' 23 8) +++ w.extractLsb' 22 1) +++ w.extractLsb' 10 12) +++
      w.extractLsb' 5 5) +++ w.extractLsb' 0 5) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem field_Rd (mid : BitVec 8) (x : Fields) : (encodeG mid x).extractLsb' 0 5 = x.Rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega
theorem field_Rn (mid : BitVec 8) (x : Fields) : (encodeG mid x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega
theorem field_imm12 (mid : BitVec 8) (x : Fields) : (encodeG mid x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
  omega
theorem field_sh (mid : BitVec 8) (x : Fields) : (encodeG mid x).extractLsb' 22 1 = x.sh := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega
theorem field_sf (mid : BitVec 8) (x : Fields) : (encodeG mid x).extractLsb' 31 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encodeG_inj (mid : BitVec 8) : Function.Injective (encodeG mid) := by
  intro x y h
  have h0 := field_Rd mid x; have h1 := field_Rn mid x; have h2 := field_imm12 mid x; have h3 := field_sh mid x
  have h4 := field_sf mid x
  rw [h] at h0 h1 h2 h3 h4
  rw [field_Rd] at h0; rw [field_Rn] at h1; rw [field_imm12] at h2; rw [field_sh] at h3; rw [field_sf] at h4
  cases x; cases y; simp_all

theorem encodeG_onto (mid : BitVec 8) (w : BitVec 32) (h : w.extractLsb' 23 8 = mid) : ∃ x, encodeG mid x = w :=
  ⟨⟨w.extractLsb' 31 1, w.extractLsb' 0 5, w.extractLsb' 5 5, w.extractLsb' 10 12, w.extractLsb' 22 1⟩, by
    simp only [encodeG]
    conv => rhs; rw [word_split w]
    rw [h]⟩

theorem result_frames (S op : Bool) (x : Fields) : (resultFootprint S x).Frames (writeResult S op x) := by
  intro r
  unfold resultFootprint dstFootprint writeResult writeDst Footprint.restore
  cases S <;> by_cases h : x.Rd.toNat < 31 <;> simp [h, Loc.copy, setNZCV]

def execProg (S op : Bool) (x : Fields) : Prog :=
  .bump 3921 <| .bump 3922 <| .bump 3923 <|
  .setRegs (fun _ => writeResult S op x) (resultFootprint S x) (fun _ => result_frames S op x) .done

theorem ze64 (v : BitVec 64) : Sail.BitVec.zeroExtend v 64 = v := by
  simp [Sail.BitVec.zeroExtend]

theorem exec_eq (S op : Bool) (x : Fields) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    execBody S op x s = (execProg S op x).run s := by
  simp only [execBody, execProg, Prog.run_bump, Prog.run_setRegs, Prog.run_done]
  rcases bit1_cases x.sf with hs | hs
  · simp only [hs, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, execG32 _ _ _ _ _ _ el0]
    simp only [writeResult, result, hs, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
    rfl
  · simp only [hs, ↓reduceIte, execG64 _ _ _ _ _ _ el0]
    simp only [writeResult, result, hs, ↓reduceIte]
    rfl

theorem mem_gpr (i : Fin 31) : Loc.gpr i ∈ readsList :=
  List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)

theorem op64_agree (Rn : BitVec 5) {r r' : Regs} (h : Agree readsList r r') : op64 Rn r = op64 Rn r' := by
  unfold op64
  by_cases hn : Rn.toNat < 31
  · simp only [hn, ↓reduceDIte]
    exact agree_gpr h ⟨Rn.toNat, hn⟩ (mem_gpr _)
  · simp only [hn, ↓reduceDIte]
    exact agree_SP_EL0 h (by simp [readsList])

theorem result_agree (S op : Bool) (x : Fields) {r r' : Regs} (h : Agree readsList r r') :
    result S op x r = result S op x r' := by
  simp only [result, op32, op64_agree x.Rn h]

theorem write_agree (S op : Bool) (x : Fields) {r r' : Regs} (h : Agree readsList r r') :
    Agree (resultFootprint S x) (writeResult S op x r) (writeResult S op x r') := by
  intro l hl
  have hr := result_agree S op x h
  unfold resultFootprint dstFootprint at hl
  unfold writeResult writeDst
  rw [hr]
  cases S <;> by_cases hd : x.Rd.toNat < 31 <;>
    simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    (try rcases hl with rfl | rfl) <;> (try subst hl) <;> simp [Loc.copy, hd, setNZCV]

theorem execProg_reads (S op : Bool) (x : Fields) : (execProg S op x).Reads readsList :=
  .bump <| .bump <| .bump <| .setRegs (fun _ _ _ _ _ h => write_agree S op x h) .done

theorem readsList_bti : ∀ l ∈ BtiStep.btiReads, l ∈ readsList := by
  intro l hl; simp only [BtiStep.btiReads, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readsList]

/-- ADD/ADDS/SUB/SUBS (immediate) execute, as a program. -/
def execSpec (S op : Bool) : BtiStep.ExecSpec Fields where
  prog := execProg S op
  reads := readsList
  prog_reads := execProg_reads S op
  bti_reads := readsList_bti

theorem execSpec_eq (S op : Bool) : BtiStep.ExecEq (execBody S op) (execSpec S op) := exec_eq S op


end IsaWitness.Std.Forms.AddSubImm

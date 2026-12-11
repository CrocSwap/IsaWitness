/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.VariableShift.Core
public import IsaWitness.Std.Forms.LogicalImm.Core
public import IsaWitness.Std.Forms.LogicalShift.Core.Defs
import all IsaWitness.Std.Forms.LogicalShift.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubImm (opnd2 setNZCV)
open IsaWitness.Std.Forms.AddSubShift (decShift rd32 rd64 rd32_agree rd64_agree writeX64 set_back set_after)
open IsaWitness.Std.Forms.LogicalImm (applyOp)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.LogicalShift

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: the four shift operations agree with the model including rotate, whose assertion checks width and sign.
theorem shift_run {w : Nat} (rm : BitVec 5) (kind : ShiftType) (amount : Nat) (s : State) (v : BitVec w)
    (hw : 0 < w) (read : X_read rm.toNat w s = .ok v s) :
    ShiftReg rm.toNat kind amount w s = .ok (VariableShift.shift kind v amount) s := by
  have wpos : (w >b 0) = true := decide_eq_true hw
  have nonnegative : ((amount : Int) ≥b 0) = true := decide_eq_true (by omega)
  cases kind <;>
    simp only [ShiftReg, VariableShift.shift, bind, EStateM.bind, Functor.map, EStateM.map,
      pure, EStateM.pure, read, castSame, ArmFull.assert, PreSail.assert, wpos, nonnegative,
      Bool.true_and, ↓reduceIte, Sail.Int.toNatChecked, Int.toNatChecked,
      Int.natCast_nonneg, Int.toNat_natCast] <;> rfl

-- CORE: normalize the execute's flag writes and GPR discard independently of decode-site draws.
theorem execute_run (op : LogicalOp) (invert flags : Bool) (x : Operands) (s : State) :
    execute_aarch64_instrs_integer_logical_shiftedreg x.Rd.toNat (if x.sf == 1#1 then 64 else 32)
        invert x.Rm.toNat x.Rn.toNat op flags x.imm6.toNat (decShift x.shift) s =
      .ok () { BtiStep.bumpsState sites s with regs := writeResult op invert flags x s.regs } := by
  have run32 (st : State) := shift_run x.Rm (decShift x.shift) x.imm6.toNat st (rd32 x.Rm st.regs)
    (by decide) (x_read32_total_spec _ _ x.Rm.isLt)
  have run64 (st : State) := shift_run x.Rm (decShift x.shift) x.imm6.toNat st (rd64 x.Rm st.regs)
    (by decide) (x_read64_total_spec _ _ x.Rm.isLt)
  rcases AddSubImm.bit1_cases x.sf with hs | hs <;>
    simp only [hs, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  all_goals
    cases op <;> cases invert <;> cases flags <;>
      simp (config := {decide := true}) only [execute_aarch64_instrs_integer_logical_shiftedreg, bind, EStateM.bind,
        Functor.map, EStateM.map, pure, EStateM.pure, castSame, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.chooseAt, Sail.Int.toNatChecked, Int.toNatChecked,
        get, getThe, MonadStateOf.get, EStateM.get, x_read64_total_spec _ _ x.Rn.isLt,
        x_read32_total_spec _ _ x.Rn.isLt, run32, run64, PreSail.readReg_apply, PreSail.writeReg_apply,
        Register.PSTATE_get, Register.PSTATE_set, Bool.false_eq_true, ↓reduceIte,
        x_write64_total_spec _ _ _ x.Rd.isLt, x_write32_total_spec _ _ _ x.Rd.isLt,
        sites, BtiStep.bumpsState, List.foldl, bumpState, writeResult, writeX64, result, hs, BitVec.reduceBEq,
        value, applyOp, opnd2, rd64, rd32, setNZCV, LogicalImm.flags]
    all_goals by_cases hd : x.Rd.toNat = 31 <;> simp only [hd, ↓reduceIte] <;> rfl

theorem frames (op : LogicalOp) (invert flags : Bool) (x : Operands) :
    (footprint flags x).Frames (writeResult op invert flags x) := by
  intro r
  unfold footprint GprResult.footprint writeResult writeX64 Footprint.restore
  by_cases h : x.Rd.toNat < 31
  · have hne : x.Rd.toNat ≠ 31 := by omega
    cases flags <;> simp [h, hne, Loc.copy, setNZCV, set_back]
  · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
    cases flags <;> simp [he, Loc.copy, setNZCV]

theorem writeAgree (op : LogicalOp) (invert flags : Bool) (x : Operands) {r r' : Regs}
    (h : Agree AddSubShift.readsList r r') :
    Agree (footprint flags x) (writeResult op invert flags x r) (writeResult op invert flags x r') := by
  intro l hl
  have hr : result op invert x r = result op invert x r' := by
    simp only [result, rd64_agree _ h, rd32_agree _ h]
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

def execProg (op : LogicalOp) (invert flags : Bool) (x : Operands) : Prog :=
  if bad x then .raise (fun _ => .Error_Undefined ())
  else BtiStep.bumps sites <| .setRegs (fun _ => writeResult op invert flags x)
    (footprint flags x) (fun _ => frames op invert flags x) .done

def execSpec {F : Type} (op : LogicalOp) (invert flags : Bool) (operands : F → Operands) : BtiStep.ExecSpec F where
  prog x := execProg op invert flags (operands x)
  reads := AddSubShift.readsList
  prog_reads x := by
    unfold execProg
    split
    · exact .raise (fun _ _ _ => rfl)
    · exact BtiStep.bumps_reads _ _ <| .setRegs (fun _ _ _ _ _ h => writeAgree op invert flags (operands x) h) .done
  bti_reads := AddSubShift.readsList_bti

theorem exec_eq {F : Type} (op : LogicalOp) (invert flags : Bool) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body op invert flags (operands x)) (execSpec op invert flags operands) := by
  intro x s _
  cases hb : bad (operands x) <;> simp only [execSpec, execProg, body, hb, Bool.false_eq_true, ↓reduceIte,
    Prog.run_raise, BtiStep.run_bumps, Prog.run_setRegs, Prog.run_done, BtiStep.bumpsState_regs, execute_run] <;> rfl

end IsaWitness.Std.Forms.LogicalShift

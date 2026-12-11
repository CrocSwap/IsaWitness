/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Forms.Extract.Core

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree)
open IsaWitness.Std.Decode (singletonAccess)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.FlagManipulate

inductive Operation
  | rmif (mask : BitVec 4) (amount : BitVec 6)
  | setf (wide : Bool)

def bit {n : Nat} (v : BitVec n) (i : Nat) : BitVec 1 := BitVec.ofBool (v.getLsbD i)

def rotateFlags (mask : BitVec 4) (amount : Nat) (src : BitVec 64) (p : ProcState) : ProcState :=
  let x := (src +++ src).extractLsb' amount 4
  { p with N := if mask.getLsbD 3 then bit x 3 else p.N,
           Z := if mask.getLsbD 2 then bit x 2 else p.Z,
           C := if mask.getLsbD 1 then bit x 1 else p.C,
           V := if mask.getLsbD 0 then bit x 0 else p.V }

def setFlags (msb : Nat) (src : BitVec 32) (p : ProcState) : ProcState :=
  let width := Sail.Int.toNatChecked ((msb : Int) + 1)
  let low : BitVec (msb + 1) := Sail.BitVec.castWidth (Sail.BitVec.extractLsb src msb 0)
  let next := BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access src width])
  { p with N := bit src msb,
           Z := if low == Sail.BitVec.castWidth (Zeros (n := width)) then 1#1 else 0#1,
           V := next ^^^ bit src msb }

def write (op : Operation) (Rn : BitVec 5) (r : Regs) : Regs :=
  match op with
  | .rmif mask amount => { r with PSTATE := rotateFlags mask amount.toNat (rd64 Rn r) r.PSTATE }
  | .setf wide => { r with PSTATE := setFlags (if wide then 15 else 7) (rd32 Rn r) r.PSTATE }

noncomputable def rawBody (op : Operation) (Rn : BitVec 5) : SailM Unit :=
  match op with
  | .rmif mask amount => execute_aarch64_instrs_integer_flags_rmif amount.toNat mask Rn.toNat
  | .setf wide => execute_aarch64_instrs_integer_flags_setf (if wide then 15 else 7) Rn.toNat

private theorem bitEq (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl

private theorem take4 (w : BitVec 128) (lsb : Nat) :
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb w (Sail.Int.toNatChecked ((lsb : Int) + 3)) lsb) :
      BitVec 4) = w.extractLsb' lsb 4 := by
  have h := Extract.takeCheckedSlice (lsb := lsb) w (by decide : 0 < 4)
  rwa [show (lsb : Int) + ((4 : Nat) : Int) - 1 = (lsb : Int) + 3 by omega] at h

-- CORE: masked updates keep each unselected flag from the entry state. SETF preserves C.
theorem body_run (op : Operation) (Rn : BitVec 5) (s : State) :
    rawBody op Rn s = .ok () { s with regs := write op Rn s.regs } := by
  cases op with
  | rmif mask amount =>
    simp only [rawBody, execute_aarch64_instrs_integer_flags_rmif, bind, EStateM.bind,
      x_read64_total_spec _ _ Rn.isLt, take4, singletonAccess (w := 4) _ 0 (by decide),
      singletonAccess (w := 4) _ 1 (by decide), singletonAccess (w := 4) _ 2 (by decide),
      singletonAccess (w := 4) _ 3 (by decide), bitEq, write, rotateFlags, rd64, bit]
    cases b0 : mask.getLsbD 0 <;> cases b1 : mask.getLsbD 1 <;>
      cases b2 : mask.getLsbD 2 <;> cases b3 : mask.getLsbD 3 <;>
      simp only [b0, b1, b2, b3, Bool.false_eq_true, ↓reduceIte, PreSail.readReg_apply,
        PreSail.writeReg_apply, Register.PSTATE_get, Register.PSTATE_set, pure, EStateM.pure, EStateM.bind] <;> rfl
  | setf wide =>
    unfold rawBody
    cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      simp only [execute_aarch64_instrs_integer_flags_setf, bind, EStateM.bind,
        x_read32_total_spec _ _ Rn.isLt, PreSail.readReg_apply, PreSail.writeReg_apply,
        Register.PSTATE_get, Register.PSTATE_set, write, setFlags, rd32, bit, Bool.false_eq_true, ↓reduceIte,
        singletonAccess (w := 32) _ 7 (by decide), singletonAccess (w := 32) _ 15 (by decide)] <;> rfl

def reads : List Loc := .nzcv :: AddSubShift.readsList

theorem frames (op : Operation) (Rn : BitVec 5) : Footprint.Frames [.nzcv] (write op Rn) := by
  intro r
  cases op <;> simp [Footprint.restore, write, Loc.copy, rotateFlags, setFlags]

theorem write_agree (op : Operation) (Rn : BitVec 5) {r r' : Regs} (h : Agree reads r r') :
    Agree [.nzcv] (write op Rn r) (write op Rn r') := by
  have gprs : Agree AddSubShift.readsList r r' := fun l hl => h l (List.mem_cons_of_mem _ hl)
  have he := congrArg (fun p : Regs => p.PSTATE) (h .nzcv (List.Mem.head _))
  have hn := congrArg ProcState.N he
  change r.PSTATE.N = r'.PSTATE.N at hn
  have hz := congrArg ProcState.Z he
  change r.PSTATE.Z = r'.PSTATE.Z at hz
  have hc := congrArg ProcState.C he
  change r.PSTATE.C = r'.PSTATE.C at hc
  have hv := congrArg ProcState.V he
  change r.PSTATE.V = r'.PSTATE.V at hv
  intro l hl
  simp only [List.mem_singleton] at hl
  subst l
  cases op <;> simp [Loc.copy, write, rotateFlags, setFlags, hn, hz, hc, hv,
    rd64_agree Rn gprs, rd32_agree Rn gprs] <;> erw [rd32_agree Rn gprs]

def baseSpec {F : Type} (op : F → Operation) (rn : F → BitVec 5) : BtiStep.ExecSpec F where
  prog x := .setRegs (fun _ => write (op x) (rn x)) [.nzcv] (fun _ => frames (op x) (rn x)) .done
  reads := reads
  prog_reads x := .setRegs (fun _ _ _ _ _ h => write_agree (op x) (rn x) h) .done
  bti_reads l hl := List.mem_cons_of_mem _ (AddSubShift.readsList_bti l hl)

noncomputable def body (op : Operation) (Rn : BitVec 5) : SailM Unit :=
  FeatureProgram.body .FEAT_FlagM (fun _ : Unit => rawBody op Rn) ()

def execSpec {F : Type} (op : F → Operation) (rn : F → BitVec 5) : BtiStep.ExecSpec F :=
  FeatureProgram.wrap .FEAT_FlagM (baseSpec op rn)

theorem exec_eq {F : Type} (op : F → Operation) (rn : F → BitVec 5) :
    BtiStep.ExecEq (fun x => body (op x) (rn x)) (execSpec op rn) :=
  FeatureProgram.exec_eq .FEAT_FlagM (fun x s _ => by
    simp only [baseSpec, Prog.run_setRegs, Prog.run_done, body_run])

end IsaWitness.Std.Forms.FlagManipulate

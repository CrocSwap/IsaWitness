/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.Registers
public import IsaWitness.Std.Arch.Debug.Internal.OffStmt
import all IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.UnallocatedSystemWrite
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Kit.SysTableDispatch
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SysTableCore
import all IsaWitness.Std.Kit.Debug.Internal.SysTablePmu

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.SysTable IsaWitness.Std.Forms.System
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

/-- Unallocated CRn banks in the op0 = 2 system register write space. -/
def msrUnallocatedWriteCrns : List (BitVec 4) := [2, 3, 4, 5, 6, 10, 12, 13]

private theorem fallbackDispatch (el : BitVec 2) (op1 op2 : BitVec 3) (crn crm : BitVec 4) (t : Int)
    (key : crn ∈ msrUnallocatedWriteCrns) :
    AArch64_AutoGen_SysRegWrite el 2#2 op1 crn op2 crm t =
    AArch64_UnallocatedSysRegAccess 2#2 op1 crn op2 crm false t := by
  have facts : ∀ crn : BitVec 4, crn ∈ msrUnallocatedWriteCrns →
      (crn == 0#4) = false ∧ (crn == 1#4) = false ∧ (crn == 7#4) = false ∧
      (crn == 8#4) = false ∧ (crn == 9#4) = false ∧ (crn == 14#4) = false := by decide
  obtain ⟨h0, h1, h7, h8, h9, h14⟩ := facts crn key
  simp only [AArch64_AutoGen_SysRegWrite, AArch64_AutoGen_SysRegWrite__seg0,
    AArch64_AutoGen_SysRegWrite__seg1, AArch64_AutoGen_SysRegWrite__seg2,
    AArch64_AutoGen_SysRegWrite__seg3, AArch64_AutoGen_SysRegWrite__seg4,
    AArch64_AutoGen_SysRegWrite__seg5, AArch64_AutoGen_SysRegWrite__seg6,
    AArch64_AutoGen_SysRegWrite__seg7, h0, h1, h7, h8, h9, h14,
    BitVec.reduceBEq, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc, Dispatch.discardUnit]

private theorem fallbackWrite (op1 op2 : BitVec 3) (crn crm : BitVec 4) (rt : BitVec 5)
    (key : crn ∈ msrUnallocatedWriteCrns) :
    AArch64_SysRegWrite 2 op1.toNat crn.toNat crm.toNat op2.toNat rt.toNat =
      rawWrite rt (fun _ => AArch64_UnallocatedSysRegAccess 2#2 op1 crn op2 crm false rt.toNat) := by
  have facts : ∀ crn : BitVec 4, crn ∈ msrUnallocatedWriteCrns →
      ((crn.toNat : Int) == 0) = false ∧ ((crn.toNat : Int) == 1) = false ∧ ((crn.toNat : Int) == 7) = false := by decide
  obtain ⟨h0, h1, h7⟩ := facts crn key
  have cv3 : ∀ v : BitVec 3, integer_subrange v.toNat 2 0 = v := by
    intro v
    simp [integer_subrange, get_slice_int, Sail.BitVec.castWidth]
    change (BitVec.setWidth 4 v).extractLsb' 0 3 = v
    exact (show ∀ x : BitVec 3, (BitVec.setWidth 4 x).extractLsb' 0 3 = x by decide) v
  have cv4 : ∀ v : BitVec 4, integer_subrange v.toNat 3 0 = v := by
    intro v
    simp [integer_subrange, get_slice_int, Sail.BitVec.castWidth]
    change (BitVec.setWidth 5 v).extractLsb' 0 4 = v
    exact (show ∀ x : BitVec 4, (BitVec.setWidth 5 x).extractLsb' 0 4 = x by decide) v
  simp only [AArch64_SysRegWrite, Int.reduceBEq, Int.reduceEq, h0, h1, h7,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
    Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind, cv3, cv4]
  change rawWrite rt (fun el => AArch64_AutoGen_SysRegWrite el 2#2 op1 crn op2 crm rt.toNat) = _
  simp only [fallbackDispatch _ _ _ _ _ _ key]

/-- At EL0, writes in these banks reach the generated fallback for every op1, CRm,
op2 and Rt. Its choice updates and the wrapper's PMU mask preserve the registers. -/
theorem msrExecute_undefined_of_unallocatedCrn (x : Msr.Fields) (s : State)
    (op0 : x.o0 = 0#1) (key : x.crn ∈ msrUnallocatedWriteCrns) (user : Debug.UserCtx s) :
    ∃ after, Msr.execute x s = .error (.User (.Error_Undefined ())) after ∧ after.regs = s.regs := by
  obtain ⟨mask, hmask⟩ := pmuMask_run (bumpState 2897 s) user.el0 user.aarch64
    user.noAArch32Above user.aa64el0 user.pmuCounters
  have bank : ∀ crn : BitVec 4, crn ∈ msrUnallocatedWriteCrns → crn ≠ 11#4 ∧ crn ≠ 15#4 := by decide
  obtain ⟨outside11, outside15⟩ := bank x.crn key
  simp only [Msr.execute, op0, execute_aarch64_instrs_system_register_system, Bool.false_eq_true, ↓reduceIte]
  change ∃ after, AArch64_SysRegWrite 2 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat s =
    .error (.User (.Error_Undefined ())) after ∧ after.regs = s.regs
  rw [fallbackWrite _ _ _ _ _ key, rawWrite_run x.rt _ s (pmuMaskSites s.regs) mask hmask]
  let mid := skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s
  have same : mid.regs = s.regs := skipState_regs _ _
  exact ⟨_, unallocatedSysRegWrite_el0 _ _ _ _ _ _ mid (userCtx_congr user same) outside11 outside15,
    (BtiStep.bumpsState_regs _ _).trans same⟩

end IsaWitness.Std.UserView.Decode
end


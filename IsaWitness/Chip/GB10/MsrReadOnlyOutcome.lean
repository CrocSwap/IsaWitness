/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrRegisterOutcome
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.UnallocatedSystemWrite
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Kit.SysTableDispatch
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SysTableCore
import all IsaWitness.Std.Kit.Debug.Internal.SysTablePmu
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.SimdSingleOutcome
import all IsaWitness.Chip.GB10.MsrRegisterOutcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.SysTable IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem tpidrroWrite_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 13#4 3#3 0#4 t =
    TPIDRRO_EL0_SysRegWrite_7203698352c87d5e el 3#2 3#3 13#4 3#3 0#4 t := by
  simp only [AArch64_AutoGen_SysRegWrite, AArch64_AutoGen_SysRegWrite__seg0,
    AArch64_AutoGen_SysRegWrite__seg1, AArch64_AutoGen_SysRegWrite__seg2,
    AArch64_AutoGen_SysRegWrite__seg3, AArch64_AutoGen_SysRegWrite__seg4,
    BitVec.reduceBEq, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc, Dispatch.discardUnit]

private theorem tpidrroWrite_eq (t : BitVec 5) :
    AArch64_SysRegWrite 3 3 13 0 3 t.toNat =
      rawWrite t (fun el => TPIDRRO_EL0_SysRegWrite_7203698352c87d5e el 3#2 3#3 13#4 3#3 0#4 t.toNat) := by
  simp only [AArch64_SysRegWrite, Int.reduceBEq, Int.reduceEq, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  change rawWrite t (fun el => AArch64_AutoGen_SysRegWrite el 3#2 3#3 13#4 3#3 0#4 t.toNat) = _
  simp only [tpidrroWrite_dispatch]

private theorem tpidrroWrite_el0 (t : BitVec 5) (s : State) (user : Debug.UserCtx s) :
    AArch64_SysRegWrite 3 3 13 0 3 t.toNat s = .error (.User (.Error_Undefined ()))
      (skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s) := by
  obtain ⟨mask, hmask⟩ := pmuMask_run (bumpState 2897 s) user.el0 user.aarch64
    user.noAArch32Above user.aa64el0 user.pmuCounters
  rw [tpidrroWrite_eq, rawWrite_run t _ s (pmuMaskSites s.regs) mask hmask]
  simp only [TPIDRRO_EL0_SysRegWrite_7203698352c87d5e, bind, EStateM.bind, readReg,
    PreSail.readReg_apply, pure, EStateM.pure, skipState_regs, IsaWitness.Std.pstate_get, user.el0, EL0,
    BitVec.reduceBEq, Bool.true_eq, ite_true]
  rfl

private theorem dczidWrite_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 0#4 7#3 0#4 t =
      AArch64_UnallocatedSysRegAccess 3#2 3#3 0#4 7#3 0#4 false t := by
  simp only [AArch64_AutoGen_SysRegWrite, AArch64_AutoGen_SysRegWrite__seg0,
    AArch64_AutoGen_SysRegWrite__seg1, AArch64_AutoGen_SysRegWrite__seg2,
    AArch64_AutoGen_SysRegWrite__seg3, AArch64_AutoGen_SysRegWrite__seg4,
    AArch64_AutoGen_SysRegWrite__seg5, AArch64_AutoGen_SysRegWrite__seg6, AArch64_AutoGen_SysRegWrite__seg7,
    BitVec.reduceBEq, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc, Dispatch.discardUnit]
  rfl

private theorem dczidWrite_eq (t : BitVec 5) :
    AArch64_SysRegWrite 3 3 0 0 7 t.toNat =
      rawWrite t (fun _ => AArch64_UnallocatedSysRegAccess 3#2 3#3 0#4 7#3 0#4 false t.toNat) := by
  simp only [AArch64_SysRegWrite, Int.reduceBEq, Int.reduceEq, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  change rawWrite t (fun el => AArch64_AutoGen_SysRegWrite el 3#2 3#3 0#4 7#3 0#4 t.toNat) = _
  simp only [dczidWrite_dispatch]

private theorem dczidWrite_el0 (t : BitVec 5) (s : State) (user : Debug.UserCtx s) :
    ∃ after, AArch64_SysRegWrite 3 3 0 0 7 t.toNat s = .error (.User (.Error_Undefined ())) after ∧
      after.regs = s.regs := by
  obtain ⟨mask, hmask⟩ := pmuMask_run (bumpState 2897 s) user.el0 user.aarch64
    user.noAArch32Above user.aa64el0 user.pmuCounters
  rw [dczidWrite_eq, rawWrite_run t _ s (pmuMaskSites s.regs) mask hmask]
  let mid := skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s
  have same : mid.regs = s.regs := skipState_regs _ _
  exact ⟨_, unallocatedSysRegWrite_el0 _ _ _ _ _ _ mid (userCtx_congr user same) (by decide) (by decide),
    (BtiStep.bumpsState_regs _ _).trans same⟩

private theorem readOnlyWrite_undefined (reg : UserSysReg) (t : BitVec 5) (s : State)
    (readonly : reg.writable = false) (user : Debug.UserCtx s) (matched : MatchesChipFull gb10 s.regs) :
    ∃ after, reg.access t false s = .error (.User (.Error_Undefined ())) after ∧ after.regs = s.regs := by
  unfold UserSysReg.access
  rw [Regime.bind_okS (checkSystemAccess_run_noTme _ _ _ _ _ _ _ s (gb10_no_tme matched))]
  cases reg
  all_goals first | contradiction | skip
  · exact ⟨_, tpidrroWrite_el0 t s user, skipState_regs _ _⟩
  · exact dczidWrite_el0 t s user

theorem gb10_msrReadOnly_selected {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (reg : UserSysReg) (selected : Msr.selector x = reg.key) (readonly : reg.writable = false)
    (ready : UserReady Msr.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let act := (__DecodeExecute (real := real) .__A64 (Msr.encode x) : SailM Unit)
    AvoidsSErrorAt act s ∧ CycleOutcomeReady CycleExecReady CycleEpilogueReady (act s) := by
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Msr.encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => reg.access x.rt false) after := by
    rw [Msr.decode_eq real x _ s ready]
    exact congrArg (fun k : SailM Unit => EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => k) after)
      (Msr.keyed_access reg x selected)
  have live := cycleExecReady_see s Msr.form.seeIndex phase
  have user := ((cycleExecReady_iff after).1 live).1.user
  apply simdReleaseBti_outcome_at (body := fun _ => reg.access x.rt false) (sites := [])
    x s ready phase encoding matched dispatch
  obtain ⟨finish, actual, same⟩ := readOnlyWrite_undefined reg x.rt after readonly user matched
  exact cycleDecodeOutcome_of_undefined actual (Decode.cycleExecReady_sameRegs same live)

end IsaWitness.Chip.GB10
end
